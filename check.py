#!/usr/bin/env python3
"""check.py — the single feedback tool for the lambdapi-zf port.

One script, one loop: build → worklist → gates → NEXT action.

  ./check.py                  dashboard: cold build of the whole port, admit
                              worklist, completeness gaps, repo hygiene,
                              anti-cheat gates, NEXT action
  ./check.py Foo.lp [...]     targeted cold type-check of Foo.lp + its deps
  ./check.py --gate           dashboard + exit non-zero iff build red or any
                              gate fails — run this BEFORE every commit
  ./check.py --next           just the next-action line
  ./check.py --json           dashboard, machine-readable
  ./check.py --admits [Mod]   the admit worklist as full statements
  ./check.py --missing [Mod]  completeness vs isabelle-src: every named fact
                              (and anonymous `@<line>` lemma) not yet ported
  ./check.py --table          markdown coverage table (README.md)
  ./check.py --fidelity Mod [--only NAME] [--diff]
                              Isabelle statement vs .lp statement side by side
                              (--diff: only suspicious pairs; --json works too)

Design notes
------------
* Every build is COLD and leaves no .lpo behind: lambdapi only prints the
  `axiom _axNNN: <statement>` lines for `admit`s while actually type-checking
  a file, and it reuses a .lpo even after a dependency changed, so a cache
  would hide admits and breakage (or crash linking). A full cold build is
  ~6s — the loop can afford the truth every step.
* Anti-cheat gates: the bare logical axioms must be exactly the trusted base
  in `trusted-axioms.txt` (Isabelle's ZF axioms + choice, statements pinned);
  versus **git HEAD**, no proved symbol may revert to `admit` and no ported
  Isabelle fact may disappear (symbols may move between modules). No
  forbidden type-checker flags anywhere. Gate BEFORE committing and a
  regression can never be committed silently.
* Scratch/experimental .lp files listed in .check-exclude are not part of the
  port: they are neither built nor gated, so a broken experiment can never
  mask the port's state. (The gates read HEAD's .check-exclude, so *newly*
  excluding a file does not silently drop its protections.)
* The lambdapi binary here is a moving dev target; this script relies only on
  stable CLI surface (`check`, `--too-long`, `--no-colors`).
"""
import argparse
import json
import re
import subprocess
import sys
import time
from pathlib import Path

REPO = Path(__file__).resolve().parent
ISA = REPO / "isabelle-src"
ANSI = re.compile(r"\x1b\[[0-9;]*m")

# lp module -> Isabelle theory name (default: identical). A module with no
# matching .thy (local glue like OrdLeast) is simply skipped for completeness.
LP_TO_THY = {"Bool_ZF": "Bool", "Nat_ZF": "Nat"}

# Theories represented by Stdlib+ZF_Base: an un-ported theory importing only
# these (plus ported modules) is ready to port.
GIVEN_THYS = {"ZF", "FOL", "IFOL", "Main", "Pure"}

# Isabelle automation plumbing with no object-level statement to port
# (meta-level `≡` rewrites that Lambdapi's π cannot state).
SKIP_RE = re.compile(r"(^atomize_)|(^setup)")

NAME = r"[A-Za-z][A-Za-z0-9_']*"
SYM_NAME = re.compile(
    r"^\s*(?:private |protected |opaque |sequential |injective |constant |"
    r"associative |commutative )*symbol\s+(\S+)")
LOC_RE = re.compile(r"^\[(?P<path>[^\]]*?\.lp):(?P<line>\d+):[\d:-]+\]\s*(?P<msg>.*)$")
AX_RE = re.compile(r"^axiom (_ax\d+):\s*(.*)$")
STRUCT_RE = re.compile(r"^(Start|End) checking ")


# ---------------------------------------------------------------------------
# repo plumbing
# ---------------------------------------------------------------------------

def git(*args):
    r = subprocess.run(["git", "-C", str(REPO), *args],
                       capture_output=True, text=True)
    return r.returncode, r.stdout


def parse_exclude(text):
    out = set()
    for ln in (text or "").splitlines():
        ln = ln.strip()
        if ln and not ln.startswith("#"):
            out.add(ln)
    return out


def port_modules():
    """Root *.lp basenames constituting the port (scratch files excluded)."""
    f = REPO / ".check-exclude"
    excl = parse_exclude(f.read_text() if f.exists() else "")
    files = sorted(p.name for p in REPO.glob("*.lp") if p.name not in excl)
    return files, sorted(excl)


def head_text(name):
    """Contents of `name` at git HEAD, or None if absent/no HEAD."""
    rc, out = git("show", f"HEAD:{name}")
    return out if rc == 0 else None


def head_lp_files():
    rc, out = git("ls-tree", "--name-only", "HEAD")
    if rc != 0:
        return []
    return [n for n in out.splitlines() if n.endswith(".lp")]


# ---------------------------------------------------------------------------
# building
# ---------------------------------------------------------------------------

def run_cold_build():
    """Cold-build the port; return (ok, axioms, errors, warnings, seconds).

    Cold because lambdapi silently loads a cached .lpo — a warm build reports
    zero admits and can show a stale green."""
    files, _ = port_modules()
    clear_lpo()
    t0 = time.monotonic()
    try:  # -c shares compiled deps within this run; nothing survives it
        r = subprocess.run(["lambdapi", "check", "-c", "--no-colors",
                            "--too-long=10", *files],
                           cwd=REPO, capture_output=True, text=True)
    finally:
        clear_lpo()
    dt = time.monotonic() - t0
    lines = [ANSI.sub("", ln).rstrip()
             for ln in (r.stdout + "\n" + r.stderr).splitlines()]
    axioms, errors, warnings, last_loc, cur = [], [], [], None, None

    def close(block):
        if block and block["msg"].strip():
            if block["msg"].lower().startswith("warning"):
                warnings.append(block)
            else:
                errors.append(block)

    for ln in lines:
        if STRUCT_RE.match(ln):
            close(cur)
            cur = None
            continue
        m = LOC_RE.match(ln)
        if m:
            close(cur)
            last_loc = (Path(m["path"]).name, int(m["line"]))
            cur = {"file": last_loc[0], "line": last_loc[1],
                   "msg": m["msg"].strip()}
            continue
        a = AX_RE.match(ln)
        if a:
            close(cur)
            cur = None
            if last_loc:
                axioms.append({"file": last_loc[0], "line": last_loc[1],
                               "name": a.group(1), "stmt": a.group(2)})
            continue
        if cur is not None and ln.strip():
            cur["msg"] = (cur["msg"] + " " + ln.strip()).strip()
    close(cur)
    return r.returncode == 0, axioms, errors, len(warnings), dt


def clear_lpo():
    """Remove every cached .lpo. lambdapi reuses a .lpo that is newer than its
    own source even when a DEPENDENCY changed, which yields false greens or
    `sign.ml` link assertion crashes. check.py builds with -c (compiled deps
    are shared within one run — ~10x faster) but clears .lpo before AND
    after, so no cache ever outlives the run that made it."""
    for lpo in REPO.glob("*.lpo"):
        lpo.unlink()


def check_files(files):
    """Targeted cold `lambdapi check` on specific files (and their deps),
    streaming output; writes no cache."""
    clear_lpo()
    try:
        r = subprocess.run(["lambdapi", "check", "-c", "--too-long=10", *files],
                           cwd=REPO)
    finally:
        clear_lpo()
    if r.returncode == 0:
        print("OK: type-checked successfully.")
    return r.returncode


# ---------------------------------------------------------------------------
# .lp analysis (works on TEXT so the same code audits HEAD and working tree)
# ---------------------------------------------------------------------------

def lp_symbols(text):
    syms = set()
    for ln in text.splitlines():
        m = SYM_NAME.match(ln)
        if m:
            syms.add(m.group(1))
    return syms


def proved_symbols(text):
    """Names carrying a real (non-admitted) proof — work that must never
    silently revert. A symbol is proved iff it opens `begin … end` whose body
    has no `admit` tactic (skeleton stubs are thus excluded on purpose)."""
    lines = text.splitlines()
    out, i, n = set(), 0, len(lines)
    while i < n:
        sm = SYM_NAME.match(lines[i])
        if not sm:
            i += 1
            continue
        name, j, opened = sm.group(1), i, False
        while j < n:  # does `begin` open before the command ends (`;`)?
            b, s = lines[j].find("begin"), lines[j].find(";")
            if b != -1 and (s == -1 or b < s):
                opened = True
                break
            if s != -1:
                break
            j += 1
        if not opened:
            i = j + 1
            continue
        body, k = [], j
        while k < n:
            body.append(lines[k])
            if re.search(r"\bend\s*;", lines[k]):
                break
            k += 1
        # comments stripped first, so an `admit` anywhere in real proof text
        # counts (a line-anchored match would miss `begin admit end;`)
        text = re.sub(r"//[^\n]*", "", "\n".join(body))
        text = re.sub(r"/\*.*?\*/", "", text, flags=re.S)
        if not re.search(r"\badmit\b", text):
            out.add(name)
        i = k + 1
    return out


def _is_defining_axiom(name, decl):
    """True iff `decl` is a conservative definitional extension: an axiom
    named X_def whose statement is `π (X p₁ … pₙ = RHS)` where p₁…pₙ are
    exactly its Π-bound parameters, in order. Implicit `[p … : T]` groups are
    allowed (needed for Set-polymorphic definitions like qsplit); the LHS must
    then be either `X` applied to exactly the explicit params or `@X` applied
    to ALL params. Such an axiom only fixes the meaning of the fresh constant
    X — it cannot assert anything else."""
    base = name[: -len("_def")]
    rest = re.sub(r"^.*?symbol\s+\S+\s*", "", decl, count=1, flags=re.S)
    params, explicit = [], []
    while True:  # consume flat (p … : T) / [p … : T] groups; nested → not ours
        pm = re.match(r"(\(([^()\[\]]*)\)|\[([^()\[\]]*)\])\s*", rest)
        if not pm:
            break
        grp = pm.group(2) if pm.group(2) is not None else pm.group(3)
        if ":" not in grp:
            return False
        names = grp.split(":", 1)[0].split()
        params.extend(names)
        if pm.group(2) is not None:
            explicit.extend(names)
        rest = rest[pm.end():]
    if not rest.startswith(":"):
        return False
    lhs = re.match(r"\s*π\s*\(\s*(@?)" + re.escape(base) + r"((?:\s+[\w']+)*)\s*=",
                   rest[1:])
    if not lhs:
        return False
    return lhs.group(2).split() == (params if lhs.group(1) else explicit)


def _scan_axioms(text):
    """(genuine, defax): bare `symbol f : π …;` axiom names, split into
    genuine LOGICAL axioms (the cheat vector) and shape-checked `X_def`
    defining axioms (Isabelle `definition` twins — conservative extensions)."""
    genuine, defax = [], []
    lines = text.splitlines()
    i, n = 0, len(lines)
    while i < n:
        sm = SYM_NAME.match(lines[i])
        if not sm:
            i += 1
            continue
        name, j, verdict = sm.group(1), i, "axiom"
        while j < n:
            seg = lines[j]
            if "≔" in seg or "begin" in seg:
                verdict = "def"
                break
            if ";" in seg:
                break
            j += 1
        if verdict == "axiom":
            decl = " ".join(lines[i:j + 1])
            if "π" in decl:
                if name.endswith("_def") and _is_defining_axiom(name, decl):
                    defax.append(name)
                else:
                    genuine.append(name)
        i = j + 1
    return genuine, defax


def bare_axioms(text):
    return _scan_axioms(text)[0]


# ---------------------------------------------------------------------------
# Isabelle-side analysis (completeness + fidelity)
# ---------------------------------------------------------------------------

def strip_comments(text):
    """Remove Isabelle (* … *) comments. They NEST (IntDiv.thy wraps a whole
    legacy block, itself containing comments, in one (* … *)), so a regex
    would leak the tail of the outer comment back in as 'code'. Newlines
    inside comments are kept so line structure survives."""
    out, depth, i, n = [], 0, 0, len(text)
    while i < n:
        if text.startswith("(*", i):
            depth += 1
            i += 2
        elif depth and text.startswith("*)", i):
            depth -= 1
            i += 2
        else:
            if not depth or text[i] == "\n":
                out.append(text[i])
            i += 1
    return "".join(out)


def _first_name(rest):
    """Leading (possibly quoted) Isabelle identifier, else None."""
    rest = rest.lstrip()
    mq = re.match(r'"(' + NAME + r')"', rest)
    if mq:
        return mq.group(1)
    if rest.startswith('"'):
        return None  # anonymous statement
    mi = re.match(r"(" + NAME + r")", rest)
    return mi.group(1) if mi else None


# Outer-syntax commands that introduce facts/constants, and the lines that end
# a command's statement span (proof commands or the next top-level command).
FACT_CMD = re.compile(
    r"^(lemma|lemmas|theorem|corollary|proposition|schematic_goal|definition|"
    r"abbreviation|inductive_cases|axiomatization|consts|primrec|datatype|"
    r"codatatype|inductive|coinductive|fun|function)\b(.*)")
SPAN_END = re.compile(
    r"^(\s*(apply|by|done|proof|qed|using|unfolding|supply|next|oops|sorry)\b"
    r"|\s*\.\.?\s*$|(lemma|lemmas|theorem|corollary|proposition|"
    r"schematic_goal|definition|"
    r"abbreviation|section|subsection|subsubsection|text|declare|end|context|"
    r"consts|primrec|syntax|syntax_consts|translations|notation|ML|setup|"
    r"simproc_setup|method_setup|inductive|coinductive|inductive_cases|"
    r"datatype|codatatype|axiomatization|fun|function|type_synonym|typedecl|"
    r"instance|hide_const|theory)\b)")


def _mask_quotes(s):
    """Blank out "…" and cartouche text so only outer syntax is scanned."""
    s = re.sub(r'"(?:[^"\\]|\\.)*"', lambda m: " " * len(m.group(0)), s,
               flags=re.S)
    return re.sub(r"\\<open>.*?\\<close>", lambda m: " " * len(m.group(0)),
                  s, flags=re.S)


def _strip_ml(text):
    """Blank out `ML ‹…›` / `ML \\<open>…\\<close>` blocks (cartouches nest),
    keeping newlines so line numbers survive."""
    out, i, n = [], 0, len(text)
    while i < n:
        m = re.compile(r"^(ML|ML_file|ML_val|ML_prf|simproc_setup[^\n]*?)\s*(\\<open>|‹)",
                       re.M).search(text, i)
        if not m:
            out.append(text[i:])
            break
        out.append(text[i:m.start()])
        j, depth = m.end(), 1
        while j < n and depth:
            if text.startswith("\\<open>", j) or text.startswith("‹", j):
                depth += 1
                j += 7 if text.startswith("\\<open>", j) else 1
            elif text.startswith("\\<close>", j) or text.startswith("›", j):
                depth -= 1
                j += 8 if text.startswith("\\<close>", j) else 1
            else:
                j += 1
        out.append("".join(c if c == "\n" else " " for c in text[m.start():j]))
        i = j
    return "".join(out)


def thy_facts(path):
    """Every fact/constant a .thy introduces, as (name, kind, line).

    Catches what a first-name scan misses: `lemma a: "…" and b: "…"`
    (every `and`-conjoined name after `shows`, but NOT `assumes` labels),
    `inductive_cases`, `axiomatization where n: …`, `consts`, `primrec`/`fun`
    constants, and datatype/inductive sets with their named rules. A lemma
    with no name at all is reported as `@<line>` (port it under any name and
    tag it `// isa: @<line>`). `lemmas` bags of ≥2 facts get kind 'bundle'."""
    text = strip_comments(path.read_text(errors="replace"))
    # ML ‹…› blocks are code, not facts (their `fun`s are ML functions)
    text = _strip_ml(text)
    lines = text.splitlines()
    out, i, n = [], 0, len(lines)
    while i < n:
        m = FACT_CMD.match(lines[i])
        if not m:
            i += 1
            continue
        kw, j = m.group(1), i + 1
        while j < n and not SPAN_END.match(lines[j]):
            j += 1
        # proof text up to the next command: a goal abandoned with `oops`
        # (Isabelle's unfinished examples, often false) is not a fact.
        k = j
        while k < n and not FACT_CMD.match(lines[k]) and not re.match(
                r"^(section|subsection|subsubsection|text|end)\b", lines[k]):
            k += 1
        if kw in ("lemma", "theorem", "corollary", "proposition",
                  "schematic_goal") and re.search(
                r"\boops\b", _mask_quotes("\n".join(lines[i:k]))):
            i = max(j, i + 1)
            continue
        span = " ".join([m.group(2)] + lines[i + 1:j])
        outer = _strip_brackets(_mask_quotes(span))
        ln = i + 1
        if kw in ("lemma", "theorem", "corollary", "proposition",
                  "schematic_goal", "inductive_cases"):
            sec, found = "shows", []
            for t in re.finditer(r"\b(assumes|fixes|shows|obtains|and|for|"
                                 r"defines|includes)\b|(" + NAME +
                                 r")\s*:(?!:)", outer):
                if t.group(1):
                    if t.group(1) == "shows":
                        sec = "shows"
                    elif t.group(1) != "and":
                        sec = "local"
                elif sec == "shows":
                    found.append(t.group(2))
            if not found and kw != "inductive_cases":
                found = [f"@{ln}"]
            out += [(nm, kw, ln) for nm in found]
        elif kw == "lemmas":
            parts = outer.split("=", 1)
            nm = _first_name(parts[0])
            if nm:
                rhs = re.split(r"\bfor\b", parts[1])[0] if len(parts) == 2 else ""
                bag = len(re.findall(NAME, rhs)) >= 2
                out.append((nm, "bundle" if bag else "lemmas", ln))
        elif kw in ("definition", "abbreviation"):
            # old-style `definition "c(x) ≡ …"`: the constant is the first
            # identifier inside the quotes
            q = re.match(r'\s*(?:\([^)]*\)\s*)?"\s*(' + NAME + r')', span)
            nm = q.group(1) if q else _first_name(span)
            if not nm:
                for k in range(i + 1, min(i + 4, n)):
                    if lines[k].strip():
                        nm = _first_name(lines[k].strip())
                        break
            if nm:
                out.append((nm, kw, ln))
        elif kw == "axiomatization":
            out += [(t.group(1), "axiom", ln) for t in
                    re.finditer(r"(?:where|and)\s+(" + NAME + r")\s*:", outer)]
        elif kw == "consts":
            out += [(t.group(1), "const", ln) for t in
                    re.finditer(r"(" + NAME + r")\s*::", outer)]
        elif kw in ("primrec", "fun", "function"):
            t = re.match(r"\s*(" + NAME + r")", outer)
            if t and t.group(1) != "where":
                out.append((t.group(1), kw, ln))
            out += [(r.group(1), kw + "-eqn", ln) for r in
                    re.finditer(r"(" + NAME + r")\s*:(?!:)", outer)]
        else:  # datatype / codatatype / inductive / coinductive
            q = re.match(r'\s*(?:domains\s*)?"\s*(' + NAME + r')', span)
            t = re.match(r"\s*(" + NAME + r")", outer)
            if q:
                out.append((q.group(1), kw, ln))
            elif t and t.group(1) != "domains":
                out.append((t.group(1), kw, ln))
            out += [(r.group(1), kw + "-rule", ln) for r in
                    re.finditer(r"(" + NAME + r")\s*:(?!:)", outer)]
        i = max(j, i + 1)
    seen, uniq = set(), []
    for f in out:
        if f[0] not in seen:
            seen.add(f[0])
            uniq.append(f)
    return uniq


def thy_names(path):
    """Declared fact/constant names in a .thy (bundles and anonymous
    lemmas excluded)."""
    return {nm for nm, kind, _ in thy_facts(path)
            if kind != "bundle" and not nm.startswith("@")}


ISA_TAG = re.compile(r"//\s*isa:\s*(.+)")


def lp_ported_names(text):
    """PUBLIC symbols of a .lp (a `private` helper is invisible downstream,
    so it does not count as a port) plus every Isabelle name claimed via a
    `// isa: name1, name2` tag (renames forced by Lambdapi — e.g. `apply` is
    a tactic keyword, so Isabelle's `apply` is ported as `fapply` — and
    anonymous `@<line>` lemmas)."""
    names = {m.group(1) for m in (SYM_NAME.match(ln)
                                   for ln in text.splitlines())
             if m and not re.match(r"\s*private\b", m.group(0))}
    for m in ISA_TAG.finditer(text):
        names |= {x for x in re.split(r"[,\s]+", m.group(1).strip()) if x}
    return names


def _strip_brackets(s):
    """Drop Isabelle attribute brackets [ … ] (they nest: [THEN x [THEN y]])."""
    out, depth = [], 0
    for ch in s:
        if ch == "[":
            depth += 1
        elif ch == "]":
            if depth:
                depth -= 1
        elif not depth:
            out.append(ch)
    return "".join(out)


def thy_bundles(path):
    """Names of `lemmas` declarations whose RHS lists ≥2 facts — pure
    hint-list bundles (simp/intro bags like div_rls, int_typechecks) with no
    single statement to port; each member fact is audited on its own. A
    single-fact `lemmas foo = bar [THEN baz]` is NOT a bundle — it is a
    genuine derived statement and stays on the worklist."""
    lines = strip_comments(path.read_text(errors="replace")).splitlines()
    out, i, n = set(), 0, len(lines)
    kw = re.compile(r"^\s*lemmas\b(.*)")
    while i < n:
        m = kw.match(lines[i])
        if not m:
            i += 1
            continue
        span, j = [m.group(1)], i + 1
        while j < n and not TOP_KW.match(lines[j]) \
                and not PROOF_KW.match(lines[j]):
            span.append(lines[j])
            j += 1
        parts = _strip_brackets(" ".join(span)).split("=", 1)
        if len(parts) == 2:
            name = _first_name(parts[0])
            if name and len(re.findall(NAME, parts[1])) >= 2:
                out.add(name)
        i = max(j, i + 1)
    return out


def rename_hint(missing, targets):
    """Best candidate .lp symbol `missing` might have been renamed to.
    A target must contain (or be contained in) the missing name with ≥50%
    length overlap — and must not itself be a source statement name, else
    every `foo_*` lemma 'renames' to the `foo` definition."""
    best, best_ratio = None, 0.0
    for s in targets:
        if missing != s and (missing in s or s in missing):
            ratio = min(len(missing), len(s)) / max(len(missing), len(s))
            if ratio >= 0.5 and ratio > best_ratio:
                best, best_ratio = s, ratio
    return best


def ported_modules():
    """Port modules that have a matching Isabelle theory to audit against."""
    files, _ = port_modules()
    out = []
    for f in files:
        mod = f[:-3]
        if (ISA / f"{LP_TO_THY.get(mod, mod)}.thy").exists():
            out.append(mod)
    return out


_PORTED_CACHE = {}
_TAG_CACHE = {}


def all_tagged_names():
    """{module: Isabelle names claimed by `// isa:` tags only}."""
    if not _TAG_CACHE:
        files, _ = port_modules()
        for f in files:
            t = (REPO / f).read_text(errors="replace")
            _TAG_CACHE[f[:-3]] = {x for m in ISA_TAG.finditer(t)
                                  for x in re.split(r"[,\s]+", m.group(1).strip())
                                  if x}
    return _TAG_CACHE


_CONST_NAMES = set()


def isabelle_constant_names():
    """Names of Isabelle constants (definitions, consts, primrec/datatype/
    inductive sets) across all theories."""
    if not _CONST_NAMES:
        kinds = {"definition", "abbreviation", "const", "primrec", "fun",
                 "function", "datatype", "codatatype", "inductive",
                 "coinductive", "axiom"}
        for thy in ISA.glob("*.thy"):
            _CONST_NAMES.update(nm for nm, kind, _ in thy_facts(thy)
                                if kind in kinds)
    return _CONST_NAMES


def all_ported_names():
    """{module: names it ports} over the whole port (cached per run)."""
    if not _PORTED_CACHE:
        files, _ = port_modules()
        for f in files:
            _PORTED_CACHE[f[:-3]] = lp_ported_names(
                (REPO / f).read_text(errors="replace"))
    return _PORTED_CACHE


def audit_module(mod):
    """Completeness of one module against its home .thy.

    A fact counts as ported if its name (or an `// isa:` tag) appears in ANY
    port module — Isabelle's ZF_Base content, for instance, is spread over
    ZF_Base/upair/pair/func here. Facts found outside their home module are
    listed as `elsewhere` (an organisation note, not a gap)."""
    thy = ISA / f"{LP_TO_THY.get(mod, mod)}.thy"
    lp = REPO / f"{mod}.lp"
    if not thy.exists() or not lp.exists():
        return None
    ported = all_ported_names()
    here = ported.get(mod, set())
    # `@<line>` tags name a line of ONE .thy: only the home module's count
    anywhere = {n for names in ported.values() for n in names
                if not n.startswith("@")} | here
    facts = thy_facts(thy)
    src = {nm for nm, _, _ in facts}
    targets = here - src  # a symbol that IS a source name can't be a rename
    present, elsewhere, genuine, skip, renamed = [], [], [], [], []
    consts = isabelle_constant_names()
    tags = all_tagged_names()
    tagged_here = tags.get(mod, set())
    tagged_anywhere = set().union(*tags.values())
    lemma_kinds = {"lemma", "theorem", "corollary", "proposition",
                   "schematic_goal", "lemmas", "inductive_cases"}
    for nm, kind, line in facts:
        if kind in lemma_kinds and nm in consts:
            # a LEMMA named like a constant (Epsilon's `transrec`, …): the
            # constant's symbol does not port it — only an `// isa:` tag does
            if nm in tagged_here:
                present.append(nm)
            elif nm in tagged_anywhere:
                elsewhere.append(nm)
            else:
                genuine.append((nm, None))
        elif kind == "bundle" or SKIP_RE.search(nm):
            skip.append(nm)
        elif nm in here:
            present.append(nm)
        elif nm in anywhere:
            elsewhere.append(nm)
        else:
            hint = None if nm.startswith("@") else rename_hint(nm, targets)
            (renamed if hint else genuine).append((nm, hint))
    total = len(present) + len(elsewhere) + len(genuine) + len(renamed)
    return {"module": mod, "thy": thy.stem, "total": total,
            "present": present, "elsewhere": elsewhere, "genuine": genuine,
            "skip": skip, "renamed": renamed}


def completeness():
    return [r for r in (audit_module(m) for m in ported_modules()) if r]


def ready_to_port():
    """Un-ported theories whose imports are all ported or foundational."""
    ported_thys = {LP_TO_THY.get(m, m) for m in ported_modules()}
    available = ported_thys | GIVEN_THYS
    out = []
    for thy in sorted(ISA.glob("*.thy")):
        if thy.stem in ported_thys:
            continue
        m = re.search(r"\bimports\b(.+?)\bbegin\b",
                      strip_comments(thy.read_text(errors="replace")), re.S)
        if not m:
            continue
        imps = re.findall(NAME, m.group(1))
        if all(x in available for x in imps):
            out.append(thy.stem)
    return out


# --- fidelity ---------------------------------------------------------------

GLYPH = {
    r"\<in>": "∈", r"\<notin>": "∉", r"\<subseteq>": "⊆", r"\<subset>": "⊂",
    r"\<Longrightarrow>": "⟹", r"\<Rightarrow>": "⇒", r"\<longrightarrow>": "⟶",
    r"\<forall>": "∀", r"\<exists>": "∃", r"\<and>": "∧", r"\<or>": "∨",
    r"\<not>": "¬", r"\<le>": "≤", r"\<ge>": "≥", r"\<noteq>": "≠",
    r"\<equiv>": "≡", r"\<longleftrightarrow>": "⟷", r"\<lbrakk>": "⟦",
    r"\<rbrakk>": "⟧", r"\<union>": "∪", r"\<inter>": "∩", r"\<times>": "×",
    r"\<langle>": "⟨", r"\<rangle>": "⟩", r"\<Union>": "⋃", r"\<Inter>": "⋂",
    r"\<circ>": "∘", r"\<mapsto>": "↦", r"\<lambda>": "λ", r"\<emptyset>": "∅",
    r"\<open>": "", r"\<close>": "", r"\<comment>": "#",
}
PROOF_KW = re.compile(r"^\s*(apply|by |by\(|done|proof|unfolding|using|supply|"
                      r"declare|sorry|oops|\.\.|\.$)")
TOP_KW = re.compile(r"^\s*(lemma|lemmas|theorem|corollary|definition|"
                    r"abbreviation|section|subsection|subsubsection|text|"
                    r"context|instance|end|begin)\b")


def deglyph(s):
    for k, v in GLYPH.items():
        s = s.replace(k, v)
    return re.sub(r"\s+", " ", s).strip()


def thy_statements(path):
    """{name: isabelle-statement-text} for definitions/lemmas/theorems."""
    lines = strip_comments(path.read_text(errors="replace")).splitlines()
    kw = re.compile(r"^\s*(definition|abbreviation|lemma|theorem|corollary)"
                    r"\b(.*)")
    out, i, n = {}, 0, len(lines)
    while i < n:
        m = kw.match(lines[i])
        if not m:
            i += 1
            continue
        name = _first_name(m.group(2).lstrip())
        j = i + 1
        if not name:  # name may sit on a following line
            while j < n and not lines[j].strip():
                j += 1
            if j < n:
                name = _first_name(lines[j].strip())
        span, k = [m.group(2)], j
        while k < n and not PROOF_KW.match(lines[k]) \
                and not (k > i and TOP_KW.match(lines[k])):
            span.append(lines[k])
            k += 1
        quoted = re.findall(r'"((?:[^"\\]|\\.)*)"', "\n".join(span), re.S)
        stmt = deglyph(" ⟶ ".join(quoted) if len(quoted) > 1
                       else (quoted[0] if quoted else ""))
        if name and name not in out:
            out[name] = stmt
        i = max(k, i + 1)
    return out


def lp_statements(text):
    """{name: 'params : type'} — the head of each symbol up to ≔ / ; ."""
    out = {}
    sym = re.compile(
        r"^(?:private |protected |opaque |sequential |injective |constant |"
        r"associative |commutative )*symbol\s+(\S+)(.*?)(?:≔|;)",
        re.S | re.M)
    for m in sym.finditer(text):
        name, head = m.group(1), re.sub(r"\s+", " ", m.group(2)).strip()
        if name not in out:
            out[name] = head
    return out


def fidelity_pairs(module):
    thy = ISA / f"{LP_TO_THY.get(module, module)}.thy"
    lp = REPO / f"{module}.lp"
    tst = thy_statements(thy) if thy.exists() else {}
    lst = lp_statements(lp.read_text(errors="replace")) if lp.exists() else {}
    return {name: {"isabelle": tst.get(name), "lp": lst.get(name)}
            for name in sorted(set(tst) | set(lst))}


def suspicious(r):
    """Heuristic: one side missing, or an Ord/premise asymmetry worth a look."""
    if r["isabelle"] is None or r["lp"] is None:
        return True
    i, l = r["isabelle"], r["lp"]
    if "Ord" in l and "Ord" not in i:
        return True
    ihyp = i.count("⟹") + ((i.count(";") + 1) if i.count("⟦") else 0)
    lhyp = l.count("→")
    return bool(ihyp and lhyp and abs(ihyp - lhyp) >= 2)


# ---------------------------------------------------------------------------
# gates & hygiene
# ---------------------------------------------------------------------------

FORBIDDEN = re.compile(r"no-sr-check")


TRUSTED = REPO / "trusted-axioms.txt"


def bare_axiom_decls(text):
    """{name: normalised declaration} of the genuine (non-`_def`) bare
    π-axioms in a .lp text."""
    names = set(bare_axioms(text))
    out = {}
    for m in re.finditer(r"^[^\n/]*?symbol\s+(\S+)([^;]*);", text, re.M):
        if m.group(1) in names:
            out[m.group(1)] = re.sub(r"\s+", " ", m.group(2)).strip()
    return out


def trusted_axioms():
    """The trusted base, as checked in: `name : declaration` per line."""
    out = {}
    if TRUSTED.exists():
        for ln in TRUSTED.read_text().splitlines():
            if ln.strip() and not ln.lstrip().startswith("#"):
                name, decl = ln.split(" ", 1)
                out[name] = re.sub(r"\s+", " ", decl).strip()
    return out


def gate_checks():
    """Anti-cheat gates, each (name, ok, detail).

    * no-forbidden-flags: no `--no-sr-check` in sources or hooks.
    * trusted-axioms: the port's bare logical axioms are EXACTLY those listed
      (name and statement) in trusted-axioms.txt — Isabelle's ZF axioms plus
      choice. Changing the trusted base means editing that file, visibly.
    * no-proof-reverted (vs git HEAD, whole port): a symbol proved in HEAD
      that still exists anywhere must still be proved (no admit). Symbols may
      move between modules; helpers may be deleted.
    * no-fact-lost (vs git HEAD): every Isabelle fact ported in HEAD is still
      ported (the census may only grow)."""
    res = []
    hits = []
    scan = list(REPO.glob("*.lp")) + list((REPO / ".claude" / "hooks").glob("*"))
    for p in scan:
        for k, ln in enumerate(p.read_text(errors="replace").splitlines(), 1):
            if FORBIDDEN.search(ln):
                hits.append(f"{p.name}:{k}")
    res.append(("no-forbidden-flags", not hits, ", ".join(hits) or "clean"))

    wt_files, _ = port_modules()
    wt = {f: (REPO / f).read_text(errors="replace") for f in wt_files}
    have = {}
    for f, t in wt.items():
        for name, decl in bare_axiom_decls(t).items():
            have[name] = (f[:-3], decl)
    want = trusted_axioms()
    bad = [f"{m}:{n} (not trusted)" for n, (m, d) in sorted(have.items())
           if n not in want]
    bad += [f"{m}:{n} (statement differs from trusted-axioms.txt)"
            for n, (m, d) in sorted(have.items())
            if n in want and d != want[n]]
    res.append(("trusted-axioms", not bad,
                ", ".join(bad) or f"exactly the {len(want)} trusted axioms"))

    head_files = head_lp_files()
    if not head_files:
        res.append(("vs-HEAD", False, "no git HEAD to compare against"))
        return res
    head_excl = parse_exclude(head_text(".check-exclude") or "")
    head = {f: head_text(f) or "" for f in head_files if f not in head_excl}
    proved_head = set().union(*(proved_symbols(t) for t in head.values()))
    proved_wt = set().union(*(proved_symbols(t) for t in wt.values()))
    exists_wt = set().union(*(lp_symbols(t) for t in wt.values()))
    defax_wt = set().union(*(_scan_axioms(t)[1] for t in wt.values()))
    reverted = sorted((proved_head & exists_wt) - proved_wt - defax_wt)
    res.append(("no-proof-reverted", not reverted, ", ".join(reverted) or "ok"))

    facts = set()
    for mod in ported_modules():
        thy = ISA / f"{LP_TO_THY.get(mod, mod)}.thy"
        facts |= {nm for nm, kind, _ in thy_facts(thy) if kind != "bundle"}
    def ported_set(texts):  # (module, name) for @-tags, bare names otherwise
        out = set()
        for f, t in texts.items():
            for n in lp_ported_names(t):
                out.add((f[:-3], n) if n.startswith("@") else n)
        return out
    facts |= {(mod, nm) for mod in ported_modules()
              for nm, kind, _ in thy_facts(ISA / f"{LP_TO_THY.get(mod, mod)}.thy")
              if nm.startswith("@")}
    ported_head = ported_set(head) & facts
    ported_wt = ported_set(wt) & facts
    lost = sorted(str(x) for x in ported_head - ported_wt)
    res.append(("no-fact-lost", not lost, ", ".join(lost) or
                f"ok ({len(ported_wt)} facts ported)"))
    return res


def repo_state():
    """Branch, unpushed count, and working-tree drift — so the loop can see
    accidental deletions / leftover scratch edits without running git."""
    rc, branch = git("rev-parse", "--abbrev-ref", "HEAD")
    branch = branch.strip() if rc == 0 else "?"
    rc, ahead = git("rev-list", "--count", "@{u}..HEAD")
    unpushed = int(ahead.strip()) if rc == 0 else None
    _, out = git("status", "--porcelain")
    _, excl = port_modules()
    dirty, deleted, untracked = [], [], []
    for ln in out.splitlines():
        st, name = ln[:2], ln[3:]
        if st == "??":
            if name not in excl:
                untracked.append(name)
        elif "D" in st:
            deleted.append(name)
        else:
            dirty.append(name)
    return {"branch": branch, "unpushed": unpushed, "dirty": dirty,
            "deleted": deleted, "untracked": untracked}


# ---------------------------------------------------------------------------
# next action & dashboard
# ---------------------------------------------------------------------------

def next_action(ok, errors, axioms, admits_by_mod, comp):
    if not ok:
        e = errors[0] if errors else {"file": "?", "line": "?",
                                      "msg": "build failed"}
        return f"FIX BUILD — {e['file']}:{e['line']}  {e['msg']}"
    # STAGE 1 — completeness: every Isabelle statement PRESENT (proofs may be
    # admits). Smallest gap first, in dependency order among equals.
    rdy = ready_to_port()
    if rdy:
        return (f"SKELETON NEW MODULE — {rdy[0]}  (create {rdy[0]}.lp: each def "
                f"with a faithful body, each lemma as `… ≔ begin admit end`, "
                f"build green).\n    ready now: {', '.join(rdy)}")
    gaps = [c for c in comp if c["genuine"] or c["renamed"]]
    if gaps:
        g = min(gaps, key=lambda c: len(c["genuine"]) + len(c["renamed"]))
        first = (g["genuine"] or g["renamed"])[0][0]
        return (f"PORT MISSING STATEMENT into {g['module']}.lp — {first} "
                f"({len(g['genuine']) + len(g['renamed'])} missing there; "
                f"`./check.py --missing {g['module']}`)")
    # STAGE 2 — prove the admits, finishing the closest-to-done module first.
    if admits_by_mod:
        mod = min(admits_by_mod, key=admits_by_mod.get)
        first = min((a for a in axioms if a["file"] == mod + ".lp"),
                    key=lambda a: a["line"])
        return (f"PROVE ADMIT — {mod}.lp:{first['line']}  "
                f"({admits_by_mod[mod]} left in {mod})\n    {first['stmt']}")
    return "DONE — no admits, no gaps, build green."


def gather():
    ok, axioms, errors, warnings, dt = run_cold_build()
    files, scratch = port_modules()
    admits_by_mod = {}
    for a in axioms:
        m = a["file"][:-3]
        admits_by_mod[m] = admits_by_mod.get(m, 0) + 1
    comp = completeness()
    gates = gate_checks()
    return {"build_ok": ok, "seconds": round(dt, 2), "n_modules": len(files),
            "warnings": warnings, "errors": errors, "axioms": axioms,
            "admits_by_mod": admits_by_mod, "total_admits": len(axioms),
            "completeness": [
                {"module": c["module"],
                 "present": len(c["present"]) + len(c["elsewhere"]),
                 "elsewhere": len(c["elsewhere"]), "total": c["total"],
                 "missing": len(c["genuine"]) + len(c["renamed"]),
                 "missing_names": [n for n, _ in c["genuine"] + c["renamed"]]}
                for c in comp],
            "scratch": scratch, "repo": repo_state(),
            "ready_to_port": ready_to_port(),
            "gates": [{"name": n, "ok": o, "detail": d} for n, o, d in gates],
            "next": next_action(ok, errors, axioms, admits_by_mod, comp)}


def fmt_dashboard(s):
    out = []
    build = "✓ GREEN" if s["build_ok"] else "✗ RED"
    warn = f"  ⚠ {s['warnings']} warnings" if s["warnings"] else ""
    out.append(f"BUILD  {build}   {s['n_modules']} port modules, "
               f"{s['seconds']}s cold{warn}")
    if not s["build_ok"]:
        for e in s["errors"][:5]:
            out.append(f"   ✗ {e['file']}:{e['line']}  {e['msg']}")
    if s["scratch"]:
        out.append(f"       (scratch excluded: {', '.join(s['scratch'])})")
    r = s["repo"]
    bits = [r["branch"] + (f" +{r['unpushed']} unpushed"
                           if r["unpushed"] else "")]
    if r["dirty"]:
        bits.append("dirty: " + " ".join(r["dirty"]))
    if r["deleted"]:
        bits.append("⚠ deleted: " + " ".join(r["deleted"]))
    if r["untracked"]:
        bits.append("untracked: " + " ".join(r["untracked"]))
    out.append("REPO   " + "  |  ".join(bits))
    out.append("")
    by = "  ".join(f"{m} {n}" for m, n in
                   sorted(s["admits_by_mod"].items(), key=lambda kv: -kv[1]))
    out.append(f"ADMITS {s['total_admits']} to prove   {by}")
    comp = s["completeness"]
    tot = sum(c["total"] for c in comp)
    have = sum(c["present"] for c in comp)
    out.append(f"PORTED {have}/{tot} Isabelle facts "
               f"({tot - have} missing; `./check.py --missing [Mod]`)")
    gaps = [c for c in comp if c["missing"] > 0]
    if gaps:
        gs = "  ".join(f"{c['module']} -{c['missing']}"
                       for c in sorted(gaps, key=lambda c: -c["missing"]))
        out.append(f"GAPS   {gs}")
    if s["ready_to_port"]:
        out.append(f"READY  un-ported, deps met: {', '.join(s['ready_to_port'])}")
    out.append("")
    for g in s["gates"]:
        out.append(f"GATE   {'✓' if g['ok'] else '✗'} {g['name']}: {g['detail']}")
    out.append("")
    out.append("NEXT   " + s["next"])
    return "\n".join(out)


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def cmd_admits(mod, as_json):
    _, axioms, *_ = run_cold_build()
    if mod:
        axioms = [a for a in axioms if a["file"][:-3] == mod]
    if as_json:
        print(json.dumps(axioms, indent=2, ensure_ascii=False))
        return
    for a in axioms:
        print(f"{a['file']}:{a['line']}  {a['name']}\n    {a['stmt']}")


def cmd_missing(mod, as_json):
    mods = [mod] if mod else ported_modules()
    rows = [r for r in (audit_module(m) for m in mods) if r]
    if as_json:
        print(json.dumps(rows, indent=2, ensure_ascii=False))
        return
    for r in rows:
        have = len(r["present"]) + len(r["elsewhere"])
        print(f"\n=== {r['module']} (vs {r['thy']}.thy) — "
              f"{have}/{r['total']} ported, "
              f"{len(r['genuine']) + len(r['renamed'])} missing"
              + (f" ({len(r['elsewhere'])} live in other modules)"
                 if r["elsewhere"] else "")
              + (f", {len(r['skip'])} skipped" if r["skip"] else ""))
        if r["genuine"]:
            print("  MISSING:")
            for n, _ in r["genuine"]:
                print(f"    - {n}")
        if r["renamed"]:
            print("  MISSING, but a similar .lp name exists — if it is the "
                  "port, tag it `// isa: <name>`:")
            for n, hint in r["renamed"]:
                print(f"    - {n}  ~?  {hint}")
        if r["elsewhere"] and mod:
            print("  ported in another module: " + ", ".join(r["elsewhere"]))
        if r["skip"] and mod:
            print("  skipped (lemma bundles / automation plumbing): "
                  + ", ".join(r["skip"]))


def cmd_table():
    """Markdown coverage table for README.md (regenerate, never hand-edit)."""
    rows = [r for r in (audit_module(m) for m in ported_modules()) if r]
    print("| Theory | port | ported / Isabelle facts | missing |")
    print("|---|---|--:|--:|")
    tot = have = 0
    for r in rows:
        n_have = len(r["present"]) + len(r["elsewhere"])
        miss = len(r["genuine"]) + len(r["renamed"])
        tot += r["total"]
        have += n_have
        print(f"| {r['thy']} | [`{r['module']}.lp`]({r['module']}.lp) | "
              f"{n_have}/{r['total']} | {miss or ''} |")
    print(f"| **all** | | **{have}/{tot}** | **{tot - have or ''}** |")


def cmd_fidelity(module, only, diff, as_json):
    rows = fidelity_pairs(module)
    if only:
        rows = {only: rows.get(only, {"isabelle": None, "lp": None})}
    if diff:
        rows = {n: r for n, r in rows.items() if suspicious(r)}
    if as_json:
        print(json.dumps(rows, indent=2, ensure_ascii=False))
        return
    print(f"=== {module}: {len(rows)} statement(s)"
          + (" (suspicious only)" if diff else "") + " ===")
    for name, r in rows.items():
        flag = "  ⚠" if suspicious(r) else ""
        print(f"\n▸ {name}{flag}")
        print(f"  ISA: {r['isabelle'] if r['isabelle'] is not None else '(no source lemma)'}")
        print(f"  LP : {r['lp'] if r['lp'] is not None else '(NOT PORTED)'}")


def main():
    p = argparse.ArgumentParser(
        description="lambdapi-zf: build, worklist, anti-cheat gates, next action.")
    p.add_argument("files", nargs="*", metavar="FILE.lp",
                   help="targeted type-check of specific files (warm, writes .lpo)")
    p.add_argument("--gate", action="store_true",
                   help="exit non-zero iff build red or any gate fails")
    p.add_argument("--json", action="store_true", help="machine-readable output")
    p.add_argument("--next", dest="next_only", action="store_true",
                   help="print just the next-action line")
    p.add_argument("--admits", nargs="?", const="", metavar="MOD",
                   help="dump the admit worklist (all modules, or one)")
    p.add_argument("--missing", nargs="?", const="", metavar="MOD",
                   help="completeness detail vs isabelle-src")
    p.add_argument("--table", action="store_true",
                   help="markdown coverage table for README.md")
    p.add_argument("--fidelity", metavar="MOD",
                   help="Isabelle vs .lp statements, side by side")
    p.add_argument("--only", metavar="NAME", help="with --fidelity: one lemma")
    p.add_argument("--diff", action="store_true",
                   help="with --fidelity: only suspicious pairs")
    args = p.parse_args()

    if args.files:
        sys.exit(check_files(args.files))
    if args.admits is not None:
        cmd_admits(args.admits, args.json)
        return
    if args.missing is not None:
        cmd_missing(args.missing, args.json)
        return
    if args.fidelity:
        cmd_fidelity(args.fidelity, args.only, args.diff, args.json)
        return
    if args.table:
        cmd_table()
        return

    s = gather()
    if args.json:
        print(json.dumps(s, indent=2, ensure_ascii=False))
    elif args.next_only:
        print(s["next"])
    else:
        print(fmt_dashboard(s))
    if args.gate:
        sys.exit(0 if s["build_ok"] and all(g["ok"] for g in s["gates"]) else 1)


if __name__ == "__main__":
    main()
