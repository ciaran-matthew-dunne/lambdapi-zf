// ZF_Base: Base of Zermelo-Fraenkel Set Theory
//
// Isabelle source: ZF_Base.thy — the signature, EVERY definition of
// ZF_Base.thy (verbatim bodies), the ZF axioms exactly as Isabelle states
// them, and the ZF_Base.thy lemmas. Later theories (upair, pair, equalities,
// func) prove the rules about the constants defined here, as in Isabelle.
//
// Types: i (sets) → τ ι (Stdlib.Set); o (propositions) → Prop / code o
// (Stdlib.Impred); Isabelle's meta-level ⇒ on o → ⤳ (Stdlib.HOL).

require open Stdlib.Set Stdlib.Prop Stdlib.FOL Stdlib.Eq
             Stdlib.Classic Stdlib.Impred Stdlib.HOL;
// PropExt is required but NOT opened: only its axiom `propExt` is used, and
// opening it would let its lemma names (e.g. stdlib ≥ 2.0.0's
// `⇔_refl : (x ⇔ x) = ⊤`) shadow Stdlib.Prop's.
require Stdlib.PropExt;

// Definition-encoding convention: each Isabelle `definition` is a declared
// constant plus a `<name>_def` defining axiom whose RHS is Isabelle's body
// verbatim (shape-checked by check.py's no-new-axioms gate); only Isabelle
// `abbreviation`s and port-internal helpers are transparent ≔-symbols.
// Prop-valued defining axioms use `=` at code o (τ o ↪ Prop has no inverse,
// so guide the unifier):
unif_rule Prop ≡ τ $x ↪ [ $x ≡ o ];

// ===========================================================================
// Signature   (axiomatization mem zero Pow Inf Union PrimReplace)
// ===========================================================================

// isa: mem
constant symbol ∈ : τ ι → τ ι → Prop;
notation ∈ infix 10;

// isa: not_mem
symbol ∉ (x A : τ ι) ≔ ¬ (x ∈ A);
notation ∉ infix 10;

// isa: zero
constant symbol empty : τ ι;
constant symbol Pow : τ ι → τ ι;
constant symbol Inf : τ ι;
constant symbol Union : τ ι → τ ι;
constant symbol PrimReplace : τ ι → (τ ι → τ ι → Prop) → τ ι;

// ===========================================================================
// Bounded quantifiers — transparent: they compute π-types (proof plumbing)
// ===========================================================================

// Ball(A, P) ≡ ∀x. x∈A ⟶ P(x)
symbol Ball (A : τ ι) (P : τ ι → Prop) : Prop ≔
  `∀ (x : τ ι), x ∈ A ⇒ P x;

// Bex(A, P) ≡ ∃x. x∈A ∧ P(x)
symbol Bex (A : τ ι) (P : τ ι → Prop) : Prop ≔
  `∃ (x : τ ι), x ∈ A ∧ P x;

// FOL's unique existence ∃!x. P(x) ≡ ∃x. P(x) ∧ (∀y. P(y) ⟶ y = x)
// (IFOL ex1_def; Isabelle/FOL supplies it, Lambdapi's Stdlib does not).
symbol Ex1 (P : τ ι → Prop) : Prop ≔
  `∃ (x : τ ι), P x ∧ (`∀ (y : τ ι), P y ⇒ y = x);

// ===========================================================================
// Variations on replacement
// ===========================================================================

// Replace(A,P) ≡ PrimReplace(A, λx y. (∃!z. P(x,z)) ∧ P(x,y))
constant symbol Replace (A : τ ι) (P : τ ι → τ ι → Prop) : τ ι;
constant symbol Replace_def (A : τ ι) (P : τ ι → τ ι → Prop) :
  π (Replace A P = PrimReplace A (λ x y, Ex1 (λ z, P x z) ∧ P x y));

// RepFun(A,f) ≡ {y . x∈A, y=f(x)}
constant symbol RepFun (A : τ ι) (f : τ ι → τ ι) : τ ι;
constant symbol RepFun_def (A : τ ι) (f : τ ι → τ ι) :
  π (RepFun A f = Replace A (λ x y, y = f x));

// Collect(A,P) ≡ {y . x∈A, x=y ∧ P(x)}
constant symbol Collect (A : τ ι) (P : τ ι → Prop) : τ ι;
constant symbol Collect_def (A : τ ι) (P : τ ι → Prop) :
  π (Collect A P = Replace A (λ x y, x = y ∧ P x));

// ===========================================================================
// General union and intersection
// ===========================================================================

// ⋂(A) ≡ { x∈⋃(A) . ∀y∈A. x∈y}
constant symbol Inter (A : τ ι) : τ ι;
constant symbol Inter_def (A : τ ι) :
  π (Inter A = Collect (Union A) (λ x, Ball A (λ y, x ∈ y)));

// ===========================================================================
// Finite sets and binary operations
// ===========================================================================

// Upair(a,b) ≡ {y. x∈Pow(Pow(0)), (x=0 ∧ y=a) | (x=Pow(0) ∧ y=b)}
constant symbol Upair (a b : τ ι) : τ ι;
constant symbol Upair_def (a b : τ ι) :
  π (Upair a b = Replace (Pow (Pow empty))
    (λ x y, (x = empty ∧ y = a) ∨ (x = Pow empty ∧ y = b)));

// subset_def: A ⊆ B ≡ ∀x∈A. x∈B   (transparent: π-computing plumbing)
// isa: Subset
symbol ⊆ (A B : τ ι) : Prop ≔ Ball A (λ x, x ∈ B);
notation ⊆ infix 8;

// A - B ≡ { x∈A . ¬(x∈B) }
constant symbol Diff (A B : τ ι) : τ ι;
constant symbol Diff_def (A B : τ ι) : π (Diff A B = Collect A (λ x, ¬ (x ∈ B)));

// A ∪ B ≡ ⋃(Upair(A,B))
constant symbol Un (A B : τ ι) : τ ι;
constant symbol Un_def (A B : τ ι) : π (Un A B = Union (Upair A B));
notation Un infix left 20;

// A ∩ B ≡ ⋂(Upair(A,B))
constant symbol Int (A B : τ ι) : τ ι;
constant symbol Int_def (A B : τ ι) : π (Int A B = Inter (Upair A B));
notation Int infix left 20;

// cons(a,A) ≡ Upair(a,a) ∪ A
constant symbol cons (a A : τ ι) : τ ι;
constant symbol cons_def (a A : τ ι) : π (cons a A = Un (Upair a a) A);

// Isabelle's set-enumeration syntax {a} = cons(a, 0) (a translation, not a
// constant): transparent.
symbol singleton (a : τ ι) : τ ι ≔ cons a empty;

// succ(i) ≡ cons(i, i)
constant symbol succ (i : τ ι) : τ ι;
constant symbol succ_def (i : τ ι) : π (succ i = cons i i);

// ===========================================================================
// Axioms  (ZF_Base.thy `axiomatization where …`, verbatim)
// ===========================================================================

constant symbol extension (A B : τ ι) :
  π (A = B ⇔ (A ⊆ B ∧ B ⊆ A));

constant symbol Union_iff (A C : τ ι) :
  π (A ∈ Union C ⇔ Bex C (λ B, A ∈ B));

constant symbol Pow_iff (A B : τ ι) :
  π (A ∈ Pow B ⇔ A ⊆ B);

constant symbol infinity :
  π (empty ∈ Inf ∧ Ball Inf (λ y, succ y ∈ Inf));

constant symbol foundation (A : τ ι) :
  π (A = empty ∨ Bex A (λ x, Ball x (λ y, y ∉ A)));

constant symbol replacement (A : τ ι) (P : τ ι → τ ι → Prop) (b : τ ι) :
  π (Ball A (λ x, `∀ (y : τ ι), `∀ (z : τ ι), P x y ∧ P x z ⇒ y = z)) →
  π (b ∈ PrimReplace A P ⇔ Bex A (λ x, P x b));

// ===========================================================================
// Definite descriptions — via Replace over the set "1"
// ===========================================================================

// the_def: The(P) ≡ ⋃({y . x ∈ {0}, P(y)})   (ε-free: no Hilbert choice)
constant symbol The (P : τ ι → Prop) : τ ι;
constant symbol The_def (P : τ ι → Prop) :
  π (The P = Union (Replace (singleton empty) (λ x y, P y)));

// if_def: if P then a else b ≡ THE z. P ∧ z=a | ¬P ∧ z=b
// isa: old_if
constant symbol If (P : Prop) (a b : τ ι) : τ ι;
constant symbol If_def (P : Prop) (a b : τ ι) :
  π (If P a b = The (λ z, (P ∧ z = a) ∨ (¬ P ∧ z = b)));

// ===========================================================================
// Ordered pairing
// ===========================================================================

// Pair(a,b) ≡ {{a,a}, {a,b}}
constant symbol Pair (a b : τ ι) : τ ι;
constant symbol Pair_def (a b : τ ι) :
  π (Pair a b = cons (cons a (cons a empty)) (cons (cons a (cons b empty)) empty));

// fst(p) ≡ THE a. ∃b. p = Pair(a, b)
constant symbol fst (p : τ ι) : τ ι;
constant symbol fst_def (p : τ ι) :
  π (fst p = The (λ a, `∃ (b : τ ι), p = Pair a b));

// snd(p) ≡ THE b. ∃a. p = Pair(a, b)
constant symbol snd (p : τ ι) : τ ι;
constant symbol snd_def (p : τ ι) :
  π (snd p = The (λ b, `∃ (a : τ ι), p = Pair a b));

// split(c) ≡ λp. c(fst(p), snd(p))   — polymorphic in the result sort,
// exactly as Isabelle's `[[i, i] ⇒ 'a, i] ⇒ 'a::{}`.
constant symbol split [a : Set] (c : τ ι → τ ι → τ a) (p : τ ι) : τ a;
constant symbol split_def [a : Set] (c : τ ι → τ ι → τ a) (p : τ ι) :
  π (@split a c p = c (fst p) (snd p));

// Sigma(A,B) ≡ ⋃x∈A. ⋃y∈B(x). {⟨x,y⟩}
constant symbol Sigma (A : τ ι) (B : τ ι → τ ι) : τ ι;
constant symbol Sigma_def (A : τ ι) (B : τ ι → τ ι) :
  π (Sigma A B =
     Union (RepFun A (λ x, Union (RepFun (B x) (λ y, cons (Pair x y) empty)))));

// A × B ≡ Sigma(A, λ_. B)   (abbreviation)
symbol cart_prod (A B : τ ι) : τ ι ≔ Sigma A (λ _, B);

// ===========================================================================
// Relations and functions
// ===========================================================================

// converse(r) ≡ {z. w∈r, ∃x y. w=⟨x,y⟩ ∧ z=⟨y,x⟩}
constant symbol converse (r : τ ι) : τ ι;
constant symbol converse_def (r : τ ι) :
  π (converse r = Replace r (λ w z,
       `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ z = Pair y x));

// domain(r) ≡ {x. w∈r, ∃y. w=⟨x,y⟩}
constant symbol domain (r : τ ι) : τ ι;
constant symbol domain_def (r : τ ι) :
  π (domain r = Replace r (λ w x, `∃ (y : τ ι), w = Pair x y));

// range(r) ≡ domain(converse(r))
constant symbol range (r : τ ι) : τ ι;
constant symbol range_def (r : τ ι) : π (range r = domain (converse r));

// field(r) ≡ domain(r) ∪ range(r)
constant symbol field (r : τ ι) : τ ι;
constant symbol field_def (r : τ ι) : π (field r = Un (domain r) (range r));

// relation(r) ≡ ∀z∈r. ∃x y. z = ⟨x,y⟩
constant symbol relation (r : τ ι) : Prop;
constant symbol relation_def (r : τ ι) :
  π (relation r = Ball r (λ z, `∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y));

// function(r) ≡ ∀x y. ⟨x,y⟩ ∈ r ⟶ (∀y'. ⟨x,y'⟩ ∈ r ⟶ y = y')
constant symbol function (r : τ ι) : Prop;
constant symbol function_def (r : τ ι) :
  π (function r = (`∀ (x : τ ι), `∀ (y : τ ι),
       Pair x y ∈ r ⇒ (`∀ (y' : τ ι), Pair x y' ∈ r ⇒ y = y')));

// image_def: r `` A ≡ {y ∈ range(r). ∃x∈A. ⟨x,y⟩ ∈ r}
constant symbol Image (r A : τ ι) : τ ι;
// isa: image_def
constant symbol Image_def (r A : τ ι) :
  π (Image r A = Collect (range r) (λ y, Bex A (λ x, Pair x y ∈ r)));

// vimage_def: r -`` A ≡ converse(r)``A
constant symbol vimage (r A : τ ι) : τ ι;
constant symbol vimage_def (r A : τ ι) : π (vimage r A = Image (converse r) A);

// restrict(r,A) ≡ {z ∈ r. ∃x∈A. ∃y. z = ⟨x,y⟩}
constant symbol restrict (r A : τ ι) : τ ι;
constant symbol restrict_def (r A : τ ι) :
  π (restrict r A = Collect r (λ z, Bex A (λ x, `∃ (y : τ ι), z = Pair x y)));

// lam_def: Lambda(A,b) ≡ {⟨x,b(x)⟩. x∈A}
constant symbol Lambda (A : τ ι) (b : τ ι → τ ι) : τ ι;
// isa: lam_def
constant symbol Lambda_def (A : τ ι) (b : τ ι → τ ι) :
  π (Lambda A b = RepFun A (λ x, Pair x (b x)));

// f`a ≡ ⋃(f``{a})   (`apply` is a Lambdapi tactic keyword, hence `fapply`)
// isa: apply
constant symbol fapply (f a : τ ι) : τ ι;
// isa: apply_def
constant symbol fapply_def (f a : τ ι) :
  π (fapply f a = Union (Image f (singleton a)));

// Pi(A,B) ≡ {f∈Pow(Sigma(A,B)). A⊆domain(f) ∧ function(f)}
constant symbol Pi (A : τ ι) (B : τ ι → τ ι) : τ ι;
constant symbol Pi_def (A : τ ι) (B : τ ι → τ ι) :
  π (Pi A B = Collect (Pow (Sigma A B)) (λ f, A ⊆ domain f ∧ function f));

// A → B ≡ Pi(A, λ_. B)   (abbreviation)
symbol function_space (A B : τ ι) : τ ι ≔ Pi A (λ _, B);

// ===========================================================================
// Substitution
// ===========================================================================

opaque symbol subst_elem (a b A : τ ι) :
  π (b ∈ A) → π (a = b) → π (a ∈ A) ≔
begin
  assume a b A hb heq;
  rewrite heq;
  apply hb
end;

// ===========================================================================
// Bounded universal quantifier
// ===========================================================================

opaque symbol ballI (A : τ ι) (P : τ ι → Prop) :
  (Π (x : τ ι), π (x ∈ A) → π (P x)) → π (Ball A P) ≔
begin
  assume A P h x hx;
  refine h x hx
end;

opaque symbol bspec (A : τ ι) (P : τ ι → Prop) (x : τ ι) :
  π (Ball A P) → π (x ∈ A) → π (P x) ≔
begin
  assume A P x hball hx;
  refine hball x hx
end;

opaque symbol rev_ballE (A : τ ι) (P : τ ι → Prop) (x : τ ι) (Q : Prop) :
  π (Ball A P) → (π (x ∉ A) → π Q) → (π (P x) → π Q) → π Q ≔
begin
  assume A P x Q hball hna hpq;
  refine ∨ₑ (em (x ∈ A)) _ _
  { assume hx; refine hpq (hball x hx) }
  { assume hnx; refine hna hnx }
end;

opaque symbol ballE (A : τ ι) (P : τ ι → Prop) (x : τ ι) (Q : Prop) :
  π (Ball A P) → (π (P x) → π Q) → (π (x ∉ A) → π Q) → π Q ≔
begin
  assume A P x Q hball hpq hna;
  refine rev_ballE A P x Q hball hna hpq
end;

opaque symbol rev_bspec (x A : τ ι) (P : τ ι → Prop) :
  π (x ∈ A) → π (Ball A P) → π (P x) ≔
begin
  assume x A P hx hball;
  refine hball x hx
end;

opaque symbol ball_triv (A : τ ι) (P : Prop) :
  π (Ball A (λ _, P) ⇔ ((`∃ (x : τ ι), x ∈ A) ⇒ P)) ≔
begin
  assume A P;
  apply ∧ᵢ
  { assume h hex;
    refine ∃ₑ hex _;
    assume x hx; refine h x hx }
  { assume h x hx; refine h (∃ᵢ x hx) }
end;

opaque symbol ball_cong (A A' : τ ι) (P P' : τ ι → Prop) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (P x ⇔ P' x)) →
  π (Ball A P ⇔ Ball A' P') ≔
begin
  assume A A' P P' heq hPP';
  rewrite heq;
  apply ∧ᵢ
  { assume h x hx; refine ∧ₑ₁ (hPP' x hx) (h x hx) }
  { assume h x hx; refine ∧ₑ₂ (hPP' x hx) (h x hx) }
end;

// ===========================================================================
// Bounded existential quantifier
// ===========================================================================

opaque symbol bexI (A : τ ι) (P : τ ι → Prop) (x : τ ι) :
  π (P x) → π (x ∈ A) → π (Bex A P) ≔
begin
  assume A P x hp hx;
  refine ∃ᵢ x _;
  apply ∧ᵢ hx hp
end;

opaque symbol rev_bexI (A : τ ι) (P : τ ι → Prop) (x : τ ι) :
  π (x ∈ A) → π (P x) → π (Bex A P) ≔
begin
  assume A P x hx hp;
  refine bexI A P x hp hx
end;

opaque symbol bexCI (A : τ ι) (P : τ ι → Prop) (a : τ ι) :
  (π (Ball A (λ x, ¬ (P x))) → π (P a)) → π (a ∈ A) → π (Bex A P) ≔
begin
  assume A P a h ha;
  refine ∨ₑ (em (Bex A P)) _ _
  { assume hb; refine hb }
  { assume hnb;
    have hall : π (Ball A (λ x, ¬ (P x)))
      { assume x hx hPx; refine hnb (bexI A P x hPx hx) };
    refine bexI A P a (h hall) ha }
end;

opaque symbol bexE (A : τ ι) (P : τ ι → Prop) (Q : Prop) :
  π (Bex A P) → (Π (x : τ ι), π (x ∈ A) → π (P x) → π Q) → π Q ≔
begin
  assume A P Q hbex hpq;
  refine ∃ₑ hbex _;
  assume x hx;
  refine hpq x (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

opaque symbol bex_triv (A : τ ι) (P : Prop) :
  π (Bex A (λ _, P) ⇔ ((`∃ (x : τ ι), x ∈ A) ∧ P)) ≔
begin
  assume A P;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _;
    assume x hx; refine ∧ᵢ (∃ᵢ x (∧ₑ₁ hx)) (∧ₑ₂ hx) }
  { assume h;
    refine ∃ₑ (∧ₑ₁ h) _;
    assume x hx; refine ∃ᵢ x (∧ᵢ hx (∧ₑ₂ h)) }
end;

opaque symbol bex_cong (A A' : τ ι) (P P' : τ ι → Prop) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (P x ⇔ P' x)) →
  π (Bex A P ⇔ Bex A' P') ≔
begin
  assume A A' P P' heq hPP';
  rewrite heq;
  apply ∧ᵢ
  { assume h; refine ∃ₑ h _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ₑ₁ (hPP' x (∧ₑ₁ hx)) (∧ₑ₂ hx))) }
  { assume h; refine ∃ₑ h _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ₑ₂ (hPP' x (∧ₑ₁ hx)) (∧ₑ₂ hx))) }
end;

// ===========================================================================
// Rules for subsets
// ===========================================================================

opaque symbol subsetI (A B : τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (x ∈ B)) → π (A ⊆ B) ≔
begin
  assume A B h x hx;
  refine h x hx
end;

opaque symbol subsetD (A B : τ ι) (c : τ ι) :
  π (A ⊆ B) → π (c ∈ A) → π (c ∈ B) ≔
begin
  assume A B c hsub hc;
  refine hsub c hc
end;

opaque symbol subsetCE (A B : τ ι) (c : τ ι) (P : Prop) :
  π (A ⊆ B) → (π (c ∉ A) → π P) → (π (c ∈ B) → π P) → π P ≔
begin
  assume A B c P hsub hna hb;
  refine ∨ₑ (em (c ∈ A)) _ _
  { assume hca; refine hb (hsub c hca) }
  { assume hnca; refine hna hnca }
end;

opaque symbol rev_subsetD (A B : τ ι) (c : τ ι) :
  π (c ∈ A) → π (A ⊆ B) → π (c ∈ B) ≔
begin
  assume A B c hc hsub;
  refine hsub c hc
end;

opaque symbol contra_subsetD (A B : τ ι) (c : τ ι) :
  π (A ⊆ B) → π (c ∉ B) → π (c ∉ A) ≔
begin
  assume A B c hsub hnb hca;
  refine hnb (hsub c hca)
end;

opaque symbol rev_contra_subsetD (A B : τ ι) (c : τ ι) :
  π (c ∉ B) → π (A ⊆ B) → π (c ∉ A) ≔
begin
  assume A B c hnb hsub hca;
  refine hnb (hsub c hca)
end;

opaque symbol subset_refl (A : τ ι) : π (A ⊆ A) ≔
begin
  assume A x hx; apply hx
end;

opaque symbol subset_trans (A B C : τ ι) :
  π (A ⊆ B) → π (B ⊆ C) → π (A ⊆ C) ≔
begin
  assume A B C hab hbc x hx;
  refine hbc x (hab x hx)
end;

opaque symbol subset_iff (A B : τ ι) :
  π (A ⊆ B ⇔ (`∀ (x : τ ι), x ∈ A ⇒ x ∈ B)) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h x hx; refine h x hx }
  { assume h x hx; refine h x hx }
end;

// ===========================================================================
// Rules for equality
// ===========================================================================

opaque symbol equalityI (A B : τ ι) :
  π (A ⊆ B) → π (B ⊆ A) → π (A = B) ≔
begin
  assume A B hab hba;
  refine ∧ₑ₂ (extension A B) (∧ᵢ hab hba)
end;

// Port name for equalityI (used throughout the port).
opaque symbol subset_antisym (A B : τ ι) :
  π (A ⊆ B) → π (B ⊆ A) → π (A = B) ≔
begin
  assume A B; refine equalityI A B
end;

opaque symbol equality_iffI (A B : τ ι) :
  (Π (x : τ ι), π (x ∈ A ⇔ x ∈ B)) → π (A = B) ≔
begin
  assume A B h;
  refine equalityI A B _ _
  { assume x hx; refine ∧ₑ₁ (h x) hx }
  { assume x hx; refine ∧ₑ₂ (h x) hx }
end;

opaque symbol equalityD1 (A B : τ ι) :
  π (A = B) → π (A ⊆ B) ≔
begin
  assume A B heq;
  refine ∧ₑ₁ (∧ₑ₁ (extension A B) heq)
end;

opaque symbol equalityD2 (A B : τ ι) :
  π (A = B) → π (B ⊆ A) ≔
begin
  assume A B heq;
  refine ∧ₑ₂ (∧ₑ₁ (extension A B) heq)
end;

// Equal sets are subsets of each other (port name for equalityD1).
opaque symbol eq_subset (A B : τ ι) :
  π (A = B) → π (A ⊆ B) ≔
begin
  assume A B; refine equalityD1 A B
end;

opaque symbol equalityE (A B : τ ι) (P : Prop) :
  π (A = B) → (π (A ⊆ B) → π (B ⊆ A) → π P) → π P ≔
begin
  assume A B P heq hk;
  refine hk (equalityD1 A B heq) (equalityD2 A B heq)
end;

opaque symbol equalityCE (A B : τ ι) (c : τ ι) (P : Prop) :
  π (A = B) → (π (c ∈ A) → π (c ∈ B) → π P) →
  (π (c ∉ A) → π (c ∉ B) → π P) → π P ≔
begin
  assume A B c P heq hin hout;
  refine ∨ₑ (em (c ∈ A)) _ _
  { assume hca;
    refine hin hca (subsetD A B c (equalityD1 A B heq) hca) }
  { assume hnca;
    refine hout hnca (contra_subsetD B A c (equalityD2 A B heq) hnca) }
end;

opaque symbol equality_iffD (A B : τ ι) (x : τ ι) :
  π (A = B) → π (x ∈ A ⇔ x ∈ B) ≔
begin
  assume A B x heq;
  apply ∧ᵢ
  { assume hx; refine equalityD1 A B heq x hx }
  { assume hx; refine equalityD2 A B heq x hx }
end;

// Extensionality in membership form (port helper: A = B ⟷ same members).
opaque symbol extension_iff (A B : τ ι) :
  π (A = B ⇔ (`∀ (x : τ ι), (x ∈ A ⇔ x ∈ B))) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume heq x; refine equality_iffD A B x heq }
  { assume h; refine equality_iffI A B h }
end;

// ===========================================================================
// Rules for Replace — the derived form of replacement
// ===========================================================================

// The functional part of P, as fed to the replacement axiom by Replace_def.
private opaque symbol Replace_functional (A : τ ι) (P : τ ι → τ ι → Prop) :
  π (Ball A (λ x, `∀ (y : τ ι), `∀ (z : τ ι),
      (Ex1 (λ w, P x w) ∧ P x y) ∧ (Ex1 (λ w, P x w) ∧ P x z) ⇒ y = z)) ≔
begin
  assume A P x hx y z hyz;
  refine ∃ₑ (∧ₑ₁ (∧ₑ₁ hyz)) _;
  assume w hw;
  have hyw : π (y = w) { refine (∧ₑ₂ hw) y (∧ₑ₂ (∧ₑ₁ hyz)) };
  have hzw : π (z = w) { refine (∧ₑ₂ hw) z (∧ₑ₂ (∧ₑ₂ hyz)) };
  rewrite hyw; rewrite hzw; reflexivity
end;

opaque symbol Replace_iff (b A : τ ι) (P : τ ι → τ ι → Prop) :
  π (b ∈ Replace A P ⇔
     Bex A (λ x, P x b ∧ (`∀ (y : τ ι), P x y ⇒ y = b))) ≔
begin
  assume b A P;
  rewrite Replace_def;
  have rep : π (b ∈ PrimReplace A (λ x y, Ex1 (λ z, P x z) ∧ P x y)
                ⇔ Bex A (λ x, Ex1 (λ z, P x z) ∧ P x b))
    { refine replacement A (λ x y, Ex1 (λ z, P x z) ∧ P x y) b
        (Replace_functional A P) };
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ (∧ₑ₁ rep h) _;
    assume x hx;
    have hPb : π (P x b) { refine ∧ₑ₂ (∧ₑ₂ hx) };
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ᵢ hPb _));
    refine ∃ₑ (∧ₑ₁ (∧ₑ₂ hx)) _;
    assume w hw;
    have hbw : π (b = w) { refine (∧ₑ₂ hw) b hPb };
    assume y hy;
    have hyw : π (y = w) { refine (∧ₑ₂ hw) y hy };
    rewrite hyw; rewrite hbw; reflexivity }
  { assume h;
    refine ∧ₑ₂ rep _;
    refine ∃ₑ h _;
    assume x hx;
    have hPb : π (P x b) { refine ∧ₑ₁ (∧ₑ₂ hx) };
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ᵢ (∃ᵢ b (∧ᵢ hPb (∧ₑ₂ (∧ₑ₂ hx)))) hPb)) }
end;

// Introduction; there must be a unique y such that P(x,y), namely y=b.
opaque symbol ReplaceI (x b A : τ ι) (P : τ ι → τ ι → Prop) :
  π (P x b) → π (x ∈ A) → (Π (y : τ ι), π (P x y) → π (y = b)) →
  π (b ∈ Replace A P) ≔
begin
  assume x b A P hP hx huniq;
  refine ∧ₑ₂ (Replace_iff b A P) (∃ᵢ x (∧ᵢ hx (∧ᵢ hP _)));
  assume y hy; refine huniq y hy
end;

// Elimination; may assume there is a unique y such that P(x,y), namely y=b.
opaque symbol ReplaceE (b A : τ ι) (P : τ ι → τ ι → Prop) (R : Prop) :
  π (b ∈ Replace A P) →
  (Π (x : τ ι), π (x ∈ A) → π (P x b) → π (`∀ (y : τ ι), P x y ⇒ y = b) → π R) →
  π R ≔
begin
  assume b A P R hb hR;
  refine ∃ₑ (∧ₑ₁ (Replace_iff b A P) hb) _;
  assume x hx;
  refine hR x (∧ₑ₁ hx) (∧ₑ₁ (∧ₑ₂ hx)) (∧ₑ₂ (∧ₑ₂ hx))
end;

// As above but without the (generally useless) 3rd assumption.
opaque symbol ReplaceE2 (b A : τ ι) (P : τ ι → τ ι → Prop) (R : Prop) :
  π (b ∈ Replace A P) →
  (Π (x : τ ι), π (x ∈ A) → π (P x b) → π R) → π R ≔
begin
  assume b A P R hb hR;
  refine ReplaceE b A P R hb _;
  assume x hx hP hu; refine hR x hx hP
end;

opaque symbol Replace_cong (A B : τ ι) (P Q : τ ι → τ ι → Prop) :
  π (A = B) → (Π (x y : τ ι), π (x ∈ B) → π (P x y ⇔ Q x y)) →
  π (Replace A P = Replace B Q) ≔
begin
  assume A B P Q heq hPQ;
  rewrite heq;
  refine equality_iffI (Replace B P) (Replace B Q) _;
  assume b;
  apply ∧ᵢ
  { assume hb;
    refine ReplaceE b B P (b ∈ Replace B Q) hb _;
    assume x hx hPb hu;
    refine ReplaceI x b B Q (∧ₑ₁ (hPQ x b hx) hPb) hx _;
    assume y hy; refine hu y (∧ₑ₂ (hPQ x y hx) hy) }
  { assume hb;
    refine ReplaceE b B Q (b ∈ Replace B P) hb _;
    assume x hx hQb hu;
    refine ReplaceI x b B P (∧ₑ₂ (hPQ x b hx) hQb) hx _;
    assume y hy; refine hu y (∧ₑ₁ (hPQ x y hx) hy) }
end;

// ===========================================================================
// Rules for RepFun
// ===========================================================================

opaque symbol RepFun_iff (b A : τ ι) (f : τ ι → τ ι) :
  π ((b ∈ RepFun A f) ⇔ Bex A (λ x, b = f x)) ≔
begin
  assume b A f;
  rewrite RepFun_def;
  apply ∧ᵢ
  { assume hb;
    refine ReplaceE2 b A (λ x y, y = f x) (Bex A (λ x, b = f x)) hb _;
    assume x hx hbx; refine ∃ᵢ x (∧ᵢ hx hbx) }
  { assume h;
    refine ∃ₑ h _;
    assume x hx;
    refine ReplaceI x b A (λ x y, y = f x) (∧ₑ₂ hx) (∧ₑ₁ hx) _;
    assume y hy; rewrite hy; symmetry; refine ∧ₑ₂ hx }
end;

opaque symbol RepFunI (a A : τ ι) (f : τ ι → τ ι) :
  π (a ∈ A) → π (f a ∈ RepFun A f) ≔
begin
  assume a A f ha;
  refine ∧ₑ₂ (RepFun_iff (f a) A f) (∃ᵢ a (∧ᵢ ha (eq_refl (f a))))
end;

// Useful for coinduction proofs.
opaque symbol RepFun_eqI (b a A : τ ι) (f : τ ι → τ ι) :
  π (b = f a) → π (a ∈ A) → π (b ∈ RepFun A f) ≔
begin
  assume b a A f hb ha;
  rewrite hb; refine RepFunI a A f ha
end;

opaque symbol RepFunE (b A : τ ι) (f : τ ι → τ ι) (P : Prop) :
  π (b ∈ RepFun A f) → (Π (x : τ ι), π (x ∈ A) → π (b = f x) → π P) → π P ≔
begin
  assume b A f P hb hP;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff b A f) hb) _;
  assume x hx; refine hP x (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

opaque symbol RepFun_cong (A B : τ ι) (f g : τ ι → τ ι) :
  π (A = B) → (Π (x : τ ι), π (x ∈ B) → π (f x = g x)) →
  π (RepFun A f = RepFun B g) ≔
begin
  assume A B f g heq hfg;
  rewrite heq;
  refine equality_iffI (RepFun B f) (RepFun B g) _;
  assume b;
  apply ∧ᵢ
  { assume hb; refine RepFunE b B f (b ∈ RepFun B g) hb _;
    assume x hx hbx; refine RepFun_eqI b x B g _ hx;
    rewrite hbx; refine hfg x hx }
  { assume hb; refine RepFunE b B g (b ∈ RepFun B f) hb _;
    assume x hx hbx; refine RepFun_eqI b x B f _ hx;
    rewrite hbx; symmetry; refine hfg x hx }
end;

opaque symbol triv_RepFun (A : τ ι) : π (RepFun A (λ x, x) = A) ≔
begin
  assume A;
  refine equality_iffI (RepFun A (λ x, x)) A _;
  assume b;
  apply ∧ᵢ
  { assume hb; refine RepFunE b A (λ x, x) (b ∈ A) hb _;
    assume x hx hbx; rewrite hbx; refine hx }
  { assume hb; refine RepFunI b A (λ x, x) hb }
end;

// ===========================================================================
// Rules for Collect — forming a subset by separation
// ===========================================================================

// Separation is derivable from Replacement.
opaque symbol separation (a A : τ ι) (P : τ ι → Prop) :
  π (a ∈ Collect A P ⇔ (a ∈ A ∧ P a)) ≔
begin
  assume a A P;
  rewrite Collect_def;
  apply ∧ᵢ
  { assume ha;
    refine ReplaceE2 a A (λ x y, x = y ∧ P x) (a ∈ A ∧ P a) ha _;
    assume x hx hxa;
    have heq : π (x = a) { refine ∧ₑ₁ hxa };
    rewrite left heq;
    refine ∧ᵢ hx (∧ₑ₂ hxa) }
  { assume h;
    refine ReplaceI a a A (λ x y, x = y ∧ P x) (∧ᵢ (eq_refl a) (∧ₑ₂ h)) (∧ₑ₁ h) _;
    assume y hy; symmetry; refine ∧ₑ₁ hy }
end;

// Port name for separation (used throughout the port).
opaque symbol Collect_iff (c A : τ ι) (P : τ ι → Prop) :
  π ((c ∈ Collect A P) ⇔ (c ∈ A ∧ P c)) ≔
begin
  assume c A P; refine separation c A P
end;

opaque symbol CollectI (c A : τ ι) (P : τ ι → Prop) :
  π (c ∈ A) → π (P c) → π (c ∈ Collect A P) ≔
begin
  assume c A P hc hPc;
  refine ∧ₑ₂ (separation c A P) (∧ᵢ hc hPc)
end;

opaque symbol CollectE (a A : τ ι) (P : τ ι → Prop) (R : Prop) :
  π (a ∈ Collect A P) → (π (a ∈ A) → π (P a) → π R) → π R ≔
begin
  assume a A P R ha hR;
  have h : π (a ∈ A ∧ P a) { refine ∧ₑ₁ (separation a A P) ha };
  refine hR (∧ₑ₁ h) (∧ₑ₂ h)
end;

opaque symbol CollectD1 (c A : τ ι) (P : τ ι → Prop) :
  π (c ∈ Collect A P) → π (c ∈ A) ≔
begin
  assume c A P h;
  refine ∧ₑ₁ (∧ₑ₁ (separation c A P) h)
end;

opaque symbol CollectD2 (c A : τ ι) (P : τ ι → Prop) :
  π (c ∈ Collect A P) → π (P c) ≔
begin
  assume c A P h;
  refine ∧ₑ₂ (∧ₑ₁ (separation c A P) h)
end;

opaque symbol Collect_cong (A B : τ ι) (P Q : τ ι → Prop) :
  π (A = B) → (Π (x : τ ι), π (x ∈ B) → π (P x ⇔ Q x)) →
  π (Collect A P = Collect B Q) ≔
begin
  assume A B P Q heq hPQ;
  rewrite heq;
  refine equality_iffI (Collect B P) (Collect B Q) _;
  assume x;
  apply ∧ᵢ
  { assume hx; refine CollectE x B P (x ∈ Collect B Q) hx _;
    assume hxB hPx; refine CollectI x B Q hxB (∧ₑ₁ (hPQ x hxB) hPx) }
  { assume hx; refine CollectE x B Q (x ∈ Collect B P) hx _;
    assume hxB hQx; refine CollectI x B P hxB (∧ₑ₂ (hPQ x hxB) hQx) }
end;

// ===========================================================================
// Rules for Unions
// ===========================================================================

opaque symbol UnionI (x B C : τ ι) :
  π (x ∈ B) → π (B ∈ C) → π (x ∈ Union C) ≔
begin
  assume x B C hxB hBC;
  refine ∧ₑ₂ (Union_iff x C) (∃ᵢ B (∧ᵢ hBC hxB))
end;

// Port helper: Union membership as a bounded existential.
opaque symbol UnionE_bex (x C : τ ι) :
  π (x ∈ Union C) → π (Bex C (λ B, x ∈ B)) ≔
begin
  assume x C h;
  refine ∧ₑ₁ (Union_iff x C) h
end;

opaque symbol UnionE (A C : τ ι) (R : Prop) :
  π (A ∈ Union C) → (Π (B : τ ι), π (A ∈ B) → π (B ∈ C) → π R) → π R ≔
begin
  assume A C R hA hR;
  refine ∃ₑ (UnionE_bex A C hA) _;
  assume B hB; refine hR B (∧ₑ₂ hB) (∧ₑ₁ hB)
end;

// ===========================================================================
// Rules for unions of families   (⋃x∈A. B(x) abbreviates ⋃({B(x). x∈A}))
// ===========================================================================

opaque symbol UN_iff (b A : τ ι) (B : τ ι → τ ι) :
  π (b ∈ Union (RepFun A B) ⇔ Bex A (λ x, b ∈ B x)) ≔
begin
  assume b A B;
  apply ∧ᵢ
  { assume hb;
    refine ∃ₑ (UnionE_bex b (RepFun A B) hb) _;
    assume D hD;
    refine RepFunE D A B (Bex A (λ x, b ∈ B x)) (∧ₑ₁ hD) _;
    assume x hx hDx;
    refine ∃ᵢ x (∧ᵢ hx _);
    rewrite left hDx; refine ∧ₑ₂ hD }
  { assume h;
    refine ∃ₑ h _;
    assume x hx;
    refine UnionI b (B x) (RepFun A B) (∧ₑ₂ hx) (RepFunI x A B (∧ₑ₁ hx)) }
end;

// The order of the premises presupposes that A is rigid; b may be flexible.
opaque symbol UN_I (a b A : τ ι) (B : τ ι → τ ι) :
  π (a ∈ A) → π (b ∈ B a) → π (b ∈ Union (RepFun A B)) ≔
begin
  assume a b A B ha hb;
  refine ∧ₑ₂ (UN_iff b A B) (∃ᵢ a (∧ᵢ ha hb))
end;

opaque symbol UN_E (b A : τ ι) (B : τ ι → τ ι) (R : Prop) :
  π (b ∈ Union (RepFun A B)) → (Π (x : τ ι), π (x ∈ A) → π (b ∈ B x) → π R) →
  π R ≔
begin
  assume b A B R hb hR;
  refine ∃ₑ (∧ₑ₁ (UN_iff b A B) hb) _;
  assume x hx; refine hR x (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

opaque symbol UN_cong (A B : τ ι) (C D : τ ι → τ ι) :
  π (A = B) → (Π (x : τ ι), π (x ∈ B) → π (C x = D x)) →
  π (Union (RepFun A C) = Union (RepFun B D)) ≔
begin
  assume A B C D heq hCD;
  rewrite RepFun_cong A B C D heq hCD;
  reflexivity
end;

// ===========================================================================
// Rules for the empty set
// ===========================================================================

// The set {x∈0. False} is empty; by foundation it equals 0 (Suppes p.21).
opaque symbol not_mem_empty (a : τ ι) : π (a ∉ empty) ≔
begin
  assume a ha;
  have hE : π (Collect empty (λ _, ⊥) = empty)
    { refine ∨ₑ (foundation (Collect empty (λ _, ⊥))) _ _
      { assume h; refine h }
      { assume h;
        refine ∃ₑ h _;
        assume x hx;
        refine ⊥ₑ (CollectD2 x empty (λ _, ⊥) (∧ₑ₁ hx)) } };
  refine CollectD2 a empty (λ _, ⊥) (ind_eq hE (λ s, a ∈ s) ha)
end;

// lemmas emptyE [elim!] = not_mem_empty [THEN notE]
opaque symbol emptyE (a : τ ι) (R : Prop) : π (a ∈ empty) → π R ≔
begin
  assume a R ha;
  refine ⊥ₑ (not_mem_empty a ha)
end;

opaque symbol empty_subsetI (A : τ ι) : π (empty ⊆ A) ≔
begin
  assume A x hx;
  refine ⊥ₑ (not_mem_empty x hx)
end;

// Port name for empty_subsetI.
opaque symbol empty_subset (A : τ ι) : π (empty ⊆ A) ≔
begin
  assume A; refine empty_subsetI A
end;

opaque symbol equals0I (A : τ ι) :
  (Π (y : τ ι), π (y ∈ A) → π ⊥) → π (A = empty) ≔
begin
  assume A h;
  refine equalityI A empty _ (empty_subsetI A);
  assume x hx;
  refine ⊥ₑ (h x hx)
end;

opaque symbol equals0D (A : τ ι) (a : τ ι) :
  π (A = empty) → π (a ∉ A) ≔
begin
  assume A a heq ha;
  refine not_mem_empty a _;
  rewrite left heq;
  apply ha
end;

opaque symbol not_emptyI (a A : τ ι) : π (a ∈ A) → π (A ≠ empty) ≔
begin
  assume a A ha heq;
  refine equals0D A a heq ha
end;

// Port name for not_emptyI (argument order A, x).
opaque symbol ne_empty (A : τ ι) (x : τ ι) :
  π (x ∈ A) → π (A ≠ empty) ≔
begin
  assume A x; refine not_emptyI x A
end;

opaque symbol not_emptyE (A : τ ι) (R : Prop) :
  π (A ≠ empty) → (Π (x : τ ι), π (x ∈ A) → π R) → π R ≔
begin
  assume A R hne hk;
  refine ∨ₑ (foundation A) _ _
  { assume heq; refine ⊥ₑ (hne heq) }
  { assume hbex;
    refine ∃ₑ hbex _;
    assume x hx;
    refine hk x (∧ₑ₁ hx) }
end;

// If A ⊆ 0 then A = 0 (port helper).
opaque symbol subset_empty (A : τ ι) :
  π (A ⊆ empty) → π (A = empty) ≔
begin
  assume A h;
  refine equalityI A empty h (empty_subsetI A)
end;

// ===========================================================================
// Rules for Inter
// ===========================================================================

// Not obviously useful for proving InterI, InterD, InterE.
opaque symbol Inter_iff (A C : τ ι) :
  π (A ∈ Inter C ⇔ (Ball C (λ x, A ∈ x) ∧ C ≠ empty)) ≔
begin
  assume A C;
  rewrite Inter_def;
  apply ∧ᵢ
  { assume hA;
    have hU : π (A ∈ Union C) { refine CollectD1 A (Union C) (λ x, Ball C (λ y, x ∈ y)) hA };
    refine ∧ᵢ (CollectD2 A (Union C) (λ x, Ball C (λ y, x ∈ y)) hA) _;
    refine ∃ₑ (UnionE_bex A C hU) _;
    assume B hB; refine not_emptyI B C (∧ₑ₁ hB) }
  { assume h;
    refine not_emptyE C (A ∈ Collect (Union C) (λ x, Ball C (λ y, x ∈ y))) (∧ₑ₂ h) _;
    assume x hx;
    refine CollectI A (Union C) (λ x, Ball C (λ y, x ∈ y))
      (UnionI A x C ((∧ₑ₁ h) x hx) hx) (∧ₑ₁ h) }
end;

// Intersection is well-behaved only if the family is non-empty!
opaque symbol InterI (A C : τ ι) :
  (Π (x : τ ι), π (x ∈ C) → π (A ∈ x)) → π (C ≠ empty) → π (A ∈ Inter C) ≔
begin
  assume A C h hne;
  refine ∧ₑ₂ (Inter_iff A C) (∧ᵢ _ hne);
  assume x hx; refine h x hx
end;

// A "destruct" rule — every B in C contains A as an element, but A∈B can
// hold when B∈C does not!  This rule is analogous to "spec".
opaque symbol InterD (A B C : τ ι) :
  π (A ∈ Inter C) → π (B ∈ C) → π (A ∈ B) ≔
begin
  assume A B C hA hB;
  refine (∧ₑ₁ (∧ₑ₁ (Inter_iff A C) hA)) B hB
end;

// "Classical" elimination rule — does not require exhibiting B∈C.
opaque symbol InterE (A B C : τ ι) (R : Prop) :
  π (A ∈ Inter C) → (π (B ∉ C) → π R) → (π (A ∈ B) → π R) → π R ≔
begin
  assume A B C R hA hnB hAB;
  refine ∨ₑ (em (B ∈ C)) _ _
  { assume hB; refine hAB (InterD A B C hA hB) }
  { assume hnb; refine hnB hnb }
end;

// ===========================================================================
// Rules for intersections of families  (⋂x∈A. B(x) ≡ ⋂({B(x). x∈A}))
// ===========================================================================

opaque symbol INT_iff (b A : τ ι) (B : τ ι → τ ι) :
  π (b ∈ Inter (RepFun A B) ⇔ (Ball A (λ x, b ∈ B x) ∧ A ≠ empty)) ≔
begin
  assume b A B;
  apply ∧ᵢ
  { assume hb;
    have h : π (Ball (RepFun A B) (λ x, b ∈ x) ∧ RepFun A B ≠ empty)
      { refine ∧ₑ₁ (Inter_iff b (RepFun A B)) hb };
    refine ∧ᵢ _ _
    { assume x hx; refine (∧ₑ₁ h) (B x) (RepFunI x A B hx) }
    { assume hA0;
      refine not_emptyE (RepFun A B) ⊥ (∧ₑ₂ h) _;
      assume y hy;
      refine RepFunE y A B ⊥ hy _;
      assume x hx hyx; refine equals0D A x hA0 hx } }
  { assume h;
    refine ∧ₑ₂ (Inter_iff b (RepFun A B)) (∧ᵢ _ _)
    { assume y hy;
      refine RepFunE y A B (b ∈ y) hy _;
      assume x hx hyx; rewrite hyx; refine (∧ₑ₁ h) x hx }
    { refine not_emptyE A (RepFun A B ≠ empty) (∧ₑ₂ h) _;
      assume x hx; refine not_emptyI (B x) (RepFun A B) (RepFunI x A B hx) } }
end;

opaque symbol INT_I (b A : τ ι) (B : τ ι → τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (b ∈ B x)) → π (A ≠ empty) →
  π (b ∈ Inter (RepFun A B)) ≔
begin
  assume b A B h hne;
  refine ∧ₑ₂ (INT_iff b A B) (∧ᵢ _ hne);
  assume x hx; refine h x hx
end;

opaque symbol INT_E (b a A : τ ι) (B : τ ι → τ ι) :
  π (b ∈ Inter (RepFun A B)) → π (a ∈ A) → π (b ∈ B a) ≔
begin
  assume b a A B hb ha;
  refine (∧ₑ₁ (∧ₑ₁ (INT_iff b A B) hb)) a ha
end;

opaque symbol INT_cong (A B : τ ι) (C D : τ ι → τ ι) :
  π (A = B) → (Π (x : τ ι), π (x ∈ B) → π (C x = D x)) →
  π (Inter (RepFun A C) = Inter (RepFun B D)) ≔
begin
  assume A B C D heq hCD;
  rewrite RepFun_cong A B C D heq hCD;
  reflexivity
end;

// ===========================================================================
// Rules for powersets
// ===========================================================================

opaque symbol PowI (A B : τ ι) : π (A ⊆ B) → π (A ∈ Pow B) ≔
begin
  assume A B h;
  refine ∧ₑ₂ (Pow_iff A B) h
end;

opaque symbol PowD (A B : τ ι) : π (A ∈ Pow B) → π (A ⊆ B) ≔
begin
  assume A B h;
  refine ∧ₑ₁ (Pow_iff A B) h
end;

// lemmas Pow_bottom = empty_subsetI [THEN PowI]    — 0 ∈ Pow(B)
opaque symbol Pow_bottom (B : τ ι) : π (empty ∈ Pow B) ≔
begin
  assume B;
  refine PowI empty B (empty_subsetI B)
end;

// lemmas Pow_top = subset_refl [THEN PowI]         — A ∈ Pow(A)
opaque symbol Pow_top (A : τ ι) : π (A ∈ Pow A) ≔
begin
  assume A;
  refine PowI A A (subset_refl A)
end;

// ===========================================================================
// Cantor's Theorem: there is no surjection from a set to its powerset.
// ===========================================================================

opaque symbol cantor (A : τ ι) (b : τ ι → τ ι) :
  π (Bex (Pow A) (λ S, Ball A (λ x, b x ≠ S))) ≔
begin
  assume A b;
  refine ∃ᵢ (Collect A (λ x, x ∉ b x))
    (∧ᵢ (PowI (Collect A (λ x, x ∉ b x)) A (λ y hy, CollectD1 y A (λ x, x ∉ b x) hy)) _);
  assume x hx heq;
  refine ∨ₑ (em (x ∈ b x)) _ _
  { assume hin;
    have hin' : π (x ∈ Collect A (λ x, x ∉ b x))
      { refine ind_eq (eq_sym heq) (λ s, x ∈ s) hin };
    refine CollectD2 x A (λ x, x ∉ b x) hin' hin }
  { assume hout;
    have hin' : π (x ∈ Collect A (λ x, x ∉ b x))
      { refine CollectI x A (λ x, x ∉ b x) hx hout };
    refine hout (ind_eq heq (λ s, x ∈ s) hin') }
end;
