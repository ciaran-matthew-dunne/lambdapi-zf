# CLAUDE.md — porting Isabelle/ZF to Lambdapi

This repository (`lambdapi-zf`) is the **authoritative** Lambdapi port of
Isabelle/ZF. It is vendored into `~/prog/hyperset` as the `lp/ZF` submodule.

> Older attempts in `~/prog/lp-slop/zf` and the previous `hyperset` history are
> **superseded** — do not treat their `.lp` files as correct. The only thing
> worth reusing from `lp-slop` is occasionally a *draft proof* as a starting
> hint, and even then verify it against this repo's conventions. The Isabelle
> sources are vendored **here**, in `isabelle-src/` — use those, not lp-slop's.

Activate the **`lambdapi` skill** (`Skill` tool, `skill="lambdapi"`) before
editing `.lp` files — it documents the CLI, tactics, and stdlib.

---

## 1. Quick start

**`./check.py` is the single feedback tool** — build, worklist, anti-cheat
gates, and the next action, in one place:

```bash
./check.py                 # THE loop sensor: cold build of the whole port +
                           #   admit worklist + gaps + repo hygiene +
                           #   anti-cheat gates + NEXT action  (~4s)
./check.py Order.lp        # targeted cold type-check (+ deps; no cache)
lambdapi check Foo.lp      # read-only check (no .lpo written)
./check.py --gate          # exit nonzero iff build red / cheated / regressed
                           #   — run BEFORE every commit
./check.py --admits Cardinal   # the admit worklist, as full statements
./check.py --missing Order     # completeness detail vs isabelle-src
./check.py --fidelity Order    # pair each Isabelle statement with its .lp port
```

The anti-cheat gates compare the working tree against **git HEAD** (no state
file): a lemma proved in HEAD must not revert to `admit` or vanish, no new bare
`π`-axiom may appear, no forbidden flags (`--no-sr-check`) anywhere. Gating
before each commit means a regression can never be committed silently. For
autonomous work, one iteration = `./check.py` (sense) → do the NEXT action →
`./check.py --gate` must pass → commit. `.check-exclude` lists
scratch/experimental `.lp` that are NOT part of the port (currently none), so a
broken experiment can never turn the build red or mask the port's state.

A **PostToolUse hook** (`.claude/hooks/lp_check.py`, wired up in
`.claude/settings.json`) automatically runs a read-only `lambdapi check` on
every `.lp` you Write/Edit and surfaces the diagnostics at the failure point.
The local `lambdapi` is a moving dev target (we work on lambdapi PRs); the hook
probes for the rich CLI (`--json --proof-state-on-error`, which renders the
goal state a failing tactic faced) and falls back to plain-text parsing when
the installed binary lacks it.

---

## 2. Layout

```
lambdapi.pkg          package zf, root_path = ZF  → file Foo.lp is module ZF.Foo
check.py              THE tool: build/dashboard/gates/completeness/fidelity (§1)
*.lp                  the port (ZF.* modules)
isabelle-src/*.thy    the Isabelle/ZF sources being ported (the source of truth)
.claude/hooks/        lp_check.py — edit-time type-check hook
.claude/settings.json shared: enables the hook + common permissions
Makefile, opam        packaging only (`opam install`, lambdapi's `make test_libs`):
                      `make` writes .lpo, `make install` copies to <lib_root>/ZF
.github/workflows/    CI: ./check.py --gate + make install, on lambdapi
                      {4.0.0, dev} × lambdapi-stdlib {2.0.0, dev}, minus
                      4.0.0 × stdlib-dev (stdlib master needs lambdapi > 4.0.0)
```

`Stdlib.*` (Set, Prop, FOL, Eq, Classic, Impred, HOL, PropExt, Epsilon) is the
**lambdapi-stdlib** opam package (≥ 2.0.0), installed in Lambdapi's library
root; `ZF.*` resolves locally via `lambdapi.pkg`. `Stdlib.PropExt` is
`require`d but deliberately **not opened** (only `Stdlib.PropExt.propExt` is
used): since stdlib 2.0.0 it declares names such as `⇔_refl : (x ⇔ x) = ⊤`
that would shadow `Stdlib.Prop`'s. Don't open further stdlib modules casually
for the same reason: the stdlib is actively renaming toward Rocq's names.

---

## 3. Authoritative encodings — DO NOT silently change these

These were deliberate decisions (faithful to Isabelle/ZF). Match them; never
"simplify" a definition to make a proof easier.

### Isabelle `definition` = declared constant + `_def` axiom (2026-07-10)
Every symbol that corresponds to an Isabelle keyword-`definition` is encoded
as a **declared constant** plus a **defining axiom** named `<name>_def`:
```
constant symbol pred (A x r : τ ι) : τ ι;
constant symbol pred_def (A x r : τ ι) :
  π (pred A x r = Collect A (λ y, Pair y x ∈ r));
```
Prop-valued definitions state `=` at code `o` (a `unif_rule` in upair.lp makes
plain `=` elaborate); the axiom RHS is the old `≔` body verbatim. check.py's
no-new-axioms gate shape-checks `_def` axioms (LHS must be the twin constant
applied to exactly its Π-params) so they are conservative extensions.
**Exceptions that stay transparent `≔`:** Isabelle `abbreviation`s (`∉`, `le`,
`cart_prod`, `function_space`, …), the π-computing plumbing
`Ball`/`Bex`/`⊆`/`Ex1`, port-internal helpers (`singleton`,
`vimage_singleton`, `rel_image_sing`, `id_rel`, `inductive_set`, …), and
inductive-package sets (`Fin`, `list`, `TFin`).
**Proof idioms:** unfold in the GOAL with `rewrite X_def;` (before `assume x hx`
when the membership lands in a hypothesis); unfold a HYPOTHESIS `h` with
`ind_eq (eq_sym (X_def …)) (λ p, p) h` (Prop) or
`ind_eq (eq_sym (X_def …)) (λ w, t ∈ w) h` (membership).
All ~190 definitions are converted. The `_def` RHS must be Isabelle's
definition body **verbatim** (modulo notation) — not a provably-equal variant.

### Foundations mirror ZF_Base.thy (`ZF_Base.lp`)
`ZF_Base.lp` holds the whole ZF_Base.thy signature and **every** ZF_Base.thy
definition with Isabelle's body verbatim (Replace, RepFun, Collect, Upair,
The, If, Pair, fst, snd, split, Sigma, converse, domain, range, field,
relation, function, Image, vimage, restrict, Lambda, fapply, Pi), plus the
ZF axioms exactly as Isabelle states them — nothing else is assumed (the
trusted base is pinned in `trusted-axioms.txt`). Later modules prove rules
about these constants, as in Isabelle (upair.lp, pair.lp, equalities.lp,
func.lp). `Image` is Isabelle's RELATIONAL image `r``A` (`image_iff`,
`imageI`, `imageE`); for a function, `Image_fun_iff`/`Image_fun_eq` give the
`{f`x. x∈C∩domain f}` view. `fapply f a` is Isabelle's `f`a ≡ ⋃(f``{a})`
(`function_apply_equality`, `beta`, `apply_0`). Transparent port names:
`singleton a` = `{a}` = `cons a empty`, `vimage_singleton r a` = `r-``{a}`,
`rel_image_sing r a` = `r``{a}`, `rel_vimage r X` = `r-``X`,
`cart_prod A B` = `A×B`, `function_space A B` = `A→B`.

### Ordered pairs are CONCRETE (`Pair_def`: Isabelle's `{{a,a},{a,b}}`)
`Pair_def` is Isabelle's body; the bridge lemma
`Pair_eq_Upair a b : Pair a b = Upair (singleton a) (Upair a b)` gives the
Kuratowski form used by the injectivity proofs. `fst`/`snd` are THE-based:
`fst (Pair a b)` does **NOT** reduce — rewrite with `fst_conv`/`snd_conv`.

### `lt` / `le` CARRY `Ord` (`Ordinal.lp`), exactly as Isabelle
```
lt i j ≔ i ∈ j ∧ Ord j
le i j ≔ lt i (succ j)        -- i.e. (i ∈ succ j) ∧ Ord (succ j)
```
So `lt`/`le` are **not** bare membership. From `h : lt i j` use `ltD i j h : i∈j`
and `∧ₑ₂ h : Ord j`. From `h : le i j` use `leE i j h : i∈j ∨ i=j` and
`le_Ord2 i j h : Ord j`. To **build** them: `ltI i j (i∈j) (Ord j)`,
`leI i j (i∈j) (Ord j)`, `le_eqI i j (i=j) (Ord j)`, `le_refl i (Ord i)`.
This is why ordinal lemmas need no extra `Ord` hypotheses beyond Isabelle's — the
`Ord` travels inside `lt`/`le`.

See memory `concrete-kuratowski-pairs-and-isabelle-lt` for the rationale.

---

## 4. Faithfulness — the prime directive

A port is faithful iff **both** hold:

1. **Statement fidelity.** Every ported `definition`/`lemma`/`theorem` matches the
   Isabelle statement (same quantifier structure, hypotheses, conclusion). Do not
   weaken a statement (e.g. add an `Ord` hypothesis Isabelle lacks, or special-case
   it) to make a proof go through. If a proof needs something extra, derive it.
2. **Completeness.** The `.lp` must contain **every** genuine def/lemma/theorem in
   the source `.thy`. The lp-slop drafts silently dropped many lemmas — do not
   inherit that. Run `./check.py --missing <Module>` and add what's missing.
   `--fidelity <Module>` puts each Isabelle statement next to its port so a
   weakened statement is visible.

**Difficult proofs may be left as `admit`** (with a clear `// TODO` explaining
what's needed) — the goal is no *missing statements*, not no *holes*. But never
fake a proof, never use `--no-sr-check`, and never `admit` something easy.

**The target is a FULL port: every named fact of every `.thy` in
`isabelle-src/`** — simp lemmas included; nothing is "noise". How the census
(`./check.py --missing`, dashboard PORTED/GAPS lines) counts:

- Facts are read from the `.thy` with every `and`-conjoined name
  (`lemma a: … and b: …`), `inductive_cases`, `axiomatization`, `consts`,
  `primrec`, datatype/inductive rules. A lemma with **no name** appears as
  `@<line>` (line in the vendored `.thy`); port it under a descriptive name
  and tag it `// isa: @<line>` on the line(s) above the symbol.
- A fact counts as ported if a **public** symbol of that exact name exists in
  **any** module (`private` symbols do not count — they are invisible
  downstream). Put a fact in its home module whenever the dependency order
  allows; the census lists facts living elsewhere.
- When Lambdapi forces a different name (e.g. Isabelle's `apply` is a tactic
  keyword → `fapply`; `repeat` is a tactical → `list_repeat`), tag the port symbol
  `// isa: <isabelle_name>`. Use the Isabelle name in every other case.
- Only `lemmas` bags of ≥2 facts (`lemmas foo_rls = a b c`) are skipped. A
  one-fact `lemmas foo = bar [THEN baz]` is a genuine statement to port.
- A local helper standing in for a fact that is missing from an *upstream*
  module must NOT take the Isabelle name (that would mask the upstream gap):
  make it `private` and suffix it `_h`.

---

## 5. Porting workflow for a module `Foo`

1. **Check it's ready:** all theories `Foo.thy` *imports* must already be `.lp`
   here. The dashboard's READY line (`./check.py`) lists un-ported `.thy` whose
   deps are met.
2. **Read** `isabelle-src/Foo.thy` and **all** dependency `.lp` files (to know the
   available symbol names — they are Isabelle's except where Lambdapi forces a
   change (tagged `// isa:`).
3. **Translate** definitions first, then notations, then lemmas easy→hard. Use the
   type table below. Keep statements faithful (§4.1).
4. **Iterate** with `lambdapi check Foo.lp` (the hook also reports on each edit).
   Fix the first error; repeat.
5. **Audit completeness:** `./check.py --missing Foo` — add every genuine
   missing item (prove, or `admit` + TODO if hard).
6. **Finalize:** `./check.py --gate` must pass (green cold build + no gate
   failures); its ADMITS line is the authoritative admit count.
7. **Commit + push**, then (only where `~/prog/hyperset` exists) **bump the
   submodule** there:
   ```bash
   (cd ~/prog/hyperset/lp/ZF && git fetch -q origin && git checkout -q main && git merge --ff-only origin/main)
   (cd ~/prog/hyperset && git add lp/ZF && git commit -m "Bump lp/ZF: <what>" && git push)
   ```

### Type translation (Isabelle → Lambdapi)
| Isabelle | Lambdapi | from |
|---|---|---|
| `i` (set) | `τ ι` | Stdlib.Set |
| `o` (prop) | `Prop` / `π (…)` | Stdlib |
| `∈ 0 ⟨a,b⟩ A∪B A∩B A-B ⋃A Pow` | `∈ empty (Pair a b) (Un A B) (Int A B) (Diff A B) (Union A) (Pow A)` | ZF_Base/upair |
| `succ cons {a} {a,b}` | `succ`, `cons a A`, `singleton a`, `Upair a b` | upair |
| `Sigma fst snd split` | `Sigma A B`, `fst`, `snd`, `split` | pair |
| `f`a Lambda(A,b) Pi` | `fapply f a`, `Lambda A b`, `Pi A B` | pair/func |
| `∀x∈A.P / ∃x∈A.P` | `Ball A (λ x, P)` / `Bex A (λ x, P)` | ZF_Base |
| `THE x. P` | `The (λ x, P)` (ε-free: Isabelle's `⋃{y. x∈{0}, P(y)}`) | upair |
| `True False ∧ ∨ ⟶ ⟷ ¬` | `⊤ ⊥ ∧ ∨ ⇒ ⇔ ¬` | Stdlib.Prop |
| `0 succ` ordinals; `i<j i≤j Ord` | `empty succ`; `lt i j`, `le i j`, `Ord i` | Ordinal |

---

## 6. Lambdapi proof cheatsheet (this codebase's idioms)

**Structure:** `opaque symbol name (args) : π (STATEMENT) ≔ begin … end;`
Parameters declared before `:` are Π-bound — the proof must `assume` them first.

**Stdlib intro/elim** (note the subscript-i/e naming):
`∧ᵢ`, `∧ₑ₁`, `∧ₑ₂`; `∨ᵢ₁`, `∨ᵢ₂`, `∨ₑ h fL fR`; `∃ᵢ witness pf`, `∃ₑ h (λ x hx, …)`
(here used as `refine ∃ₑ h _; assume x hx; …`); `⊥ₑ`; `⊤ᵢ`; `em P : P ∨ ¬P`
(classical); `eq_refl`, `eq_sym`.

**Rewriting with equalities** — `ind_eq` direction matters:
```
ind_eq (h : a = b) (P : τ ι → Prop) (pf : π (P b)) : π (P a)    -- rewrites b → a
```
So to turn a proof of `P a` into `P b`, use `ind_eq (eq_sym h) …`. The `rewrite`
tactic also works (left-to-right on the goal); `reflexivity` closes `x = x`.

**Sets:** `equality_iffI A B (λ x, ⟨pf x∈A ⇔ x∈B⟩) : A = B`; `subset_antisym`;
`extension`; membership in goal `A ⊆ B` is proved by `assume x hx; …`.
`CollectI/CollectD1/CollectD2`, `RepFunI/RepFun_iff`, `UnionI/UnionE`,
`Upair_iff/UpairI1/UpairI2/UpairE`, `singleton_iff/singletonI`,
`cons_iff/consI1/consI2`, `emptyE`, `equals0I`.

**Pairs (concrete!):** project with `fst_conv`/`snd_conv` (do NOT expect
reduction). `SigmaI x y A B (x∈A) (y∈B x)`, `SigmaE`, `Pair_inject1/2`.

**Ordinals:** `Ord_0`, `Ord_succ`, `Ord_in_Ord`, `Ord_trans`, `Ord_linear`,
`OrdmemD`, `trans_induct`; `succ_iff c i : c∈succ i ⇔ (c=i ∨ c∈i)`,
`succI1 i : i∈succ i`, `succI2 c i : c∈i → c∈succ i`. For `lt`/`le` see §3.

**Tactic power-ups** (verified on lambdapi 3.0.0-87 — use these, they cut
proof length substantially):

- `simplify rule off;` β-normalizes the goal **without** unfolding
  `≔`-definitions (`fst` stays `fst`, no `The`-explosion). Use it right after a
  `rewrite` whose RHS is a meta-application (`case_Inl`, `beta`, …) and leaves
  `(λ …) x` redexes blocking the next rewrite — replaces the old
  `have hstep : π (reduced form) {…}; refine hstep` workaround.
- `rewrite` takes **Π-quantified** equations: `rewrite fst_conv;` finds the
  instance itself — don't spell out `rewrite (fst_conv (Pair a b) c)`.
- `rewrite left h;` rewrites **right-to-left** — use instead of
  `eq_sym`/`ind_eq` transport gymnastics.
- Tacticals are script-level, prefix, **no parentheses**:
  `repeat orelse rewrite fst_conv rewrite snd_conv;` is a one-line simp-lite;
  `repeat refine SigmaI _ _ _ _ _ _` stacks intro rules greedily. Two quirks:
  `repeat` **stops as soon as the goal count decreases** (a leaf closes), so
  put closing steps after the loop, and a step leaving N goals must be
  followed by N `{ … }` subproof blocks.

**Worked micro-example** (extract `Ord` from `lt`, build a new `lt`):
```
assume i k P hik hstep;          // hik : lt i k
have hOk : π (Ord k) { refine ∧ₑ₂ hik };
have hik_mem : π (i ∈ k) { refine ltD i k hik };
… refine hstep x (ltI x k hxk hOk) …   // rebuild lt x k from x∈k and Ord k
```

---

## 7. Gotchas

- **Stale `.lpo` caches.** `lambdapi check` reuses a `.lpo` that is newer than its
  own *source* even when a *dependency* changed — giving false greens or a
  `sign.ml … Assertion failed` link crash. `check.py` never writes `.lpo`
  (every build is cold, ~6 s). If you ran `lambdapi check -c` yourself, delete
  `*.lpo` before trusting a targeted result.
- **Counting admits.** `grep -cw admit` counts *comment* lines containing the
  word too. The authoritative count is the dashboard's ADMITS line (harvested
  from the type-checker itself); `./check.py --admits Foo` lists them as
  statements. `admit` (tactic, leaves a hole + axiom) ≠ `admitted` (ends a proof).
- **The `lambdapi` binary changes under us** (it's a locally-built dev version;
  we work on lambdapi PRs). If tooling output suddenly looks wrong, suspect a
  rebuilt binary before suspecting the port. `check.py` uses only stable CLI
  surface; the hook probes for rich flags and falls back automatically.
- **Don't reintroduce an abstract `Pair`** or **bare `lt`/`le`** (see §3).
- `private`/`opaque` symbols can't be unfolded by callers — match the existing
  visibility of the lemma you're porting.

---

## 8. Status & direction

Completeness is done: `./check.py` reports every Isabelle fact ported (3105/3105),
0 admits, trusted base = Isabelle's ZF axioms + choice. The remaining work is
FIDELITY — see README.md "Known fidelity gaps" (a few non-verbatim
definitions, duplicate constants in Order/EquivClass/OrderType,
a handful of statement shapes, non-forced renames). Fix them with the two
techniques used throughout: (1) to change a definition X, first prove the old
body as `X_unfold` and sed old `X_def` uses to it; (2) to change a statement,
rename the old lemma to a non-Isabelle name, sed its uses, and add the
Isabelle-shaped lemma under the Isabelle name.
