// upair: rules for unordered pairs, binary union/intersection/difference,
// cons, succ, descriptions and conditionals
//
// Isabelle source: upair.thy. The constants (Upair, Un, Int, Diff, cons,
// succ, The, If, …) are defined in ZF_Base.lp, as in Isabelle's ZF_Base.thy.

require open ZF.ZF_Base;

// ===========================================================================
// Upair — unordered pairs {a, b}
// ===========================================================================

// Upair(a,b) ≡ {y. x∈Pow(Pow(0)), (x=0 ∧ y=a) | (x=Pow(0) ∧ y=b)}  (ZF_Base.lp)

// Key facts about Pow(Pow(empty)):
// - empty ∈ Pow(Pow(empty))         [since empty ⊆ Pow(empty)]
// - Pow(empty) ∈ Pow(Pow(empty))    [since Pow(empty) ⊆ Pow(empty)]
// - empty ≠ Pow(empty)              [since empty ∈ Pow(empty)]

// empty ⊆ anything (already proved as empty_subset)
// empty ∈ Pow(anything)
opaque symbol empty_in_Pow (A : τ ι) : π (empty ∈ Pow A) ≔
begin
  assume A;
  refine PowI empty A (empty_subset A)
end;

// Pow(empty) ⊆ Pow(empty) (reflexive)
// so Pow(empty) ∈ Pow(Pow(empty))
opaque symbol Pow_empty_in_PowPow : π (Pow empty ∈ Pow (Pow empty)) ≔
begin
  refine PowI (Pow empty) (Pow empty) (subset_refl (Pow empty))
end;

// empty ∈ Pow(Pow(empty))
opaque symbol empty_in_PowPow : π (empty ∈ Pow (Pow empty)) ≔
begin
  refine empty_in_Pow (Pow empty)
end;

// empty ∈ Pow(empty)
opaque symbol empty_in_Pow_empty : π (empty ∈ Pow empty) ≔
begin
  refine empty_in_Pow empty
end;

// empty ≠ Pow(empty)
opaque symbol empty_ne_Pow_empty : π (empty ≠ Pow empty) ≔
begin
  assume heq;
  // If empty = Pow(empty), then transport empty ∈ Pow(empty) along heq
  have h : π (empty ∈ empty)
    { refine ind_eq heq (λ A, empty ∈ A) empty_in_Pow_empty };
  refine emptyE empty h
end;

// Upair membership: c ∈ Upair(a,b) ⟷ (c = a ∨ c = b)
opaque symbol Upair_iff (c a b : τ ι) :
  π ((c ∈ Upair a b) ⇔ (c = a ∨ c = b)) ≔
begin
  assume c a b;
  rewrite Upair_def;
  apply ∧ᵢ
  { assume hc;
    refine ReplaceE2 c (Pow (Pow empty))
      (λ x y, (x = empty ∧ y = a) ∨ (x = Pow empty ∧ y = b)) (c = a ∨ c = b) hc _;
    assume x hx hdisj;
    refine ∨ₑ hdisj _ _
    { assume h; refine ∨ᵢ₁ (∧ₑ₂ h) }
    { assume h; refine ∨ᵢ₂ (∧ₑ₂ h) } }
  { assume hdisj;
    refine ∨ₑ hdisj _ _
    { assume hca;
      refine ReplaceI empty c (Pow (Pow empty))
        (λ x y, (x = empty ∧ y = a) ∨ (x = Pow empty ∧ y = b))
        (∨ᵢ₁ (∧ᵢ (eq_refl empty) hca)) empty_in_PowPow _;
      assume y hy;
      refine ∨ₑ hy _ _
      { assume h; rewrite hca; refine ∧ₑ₂ h }
      { assume h; refine ⊥ₑ (empty_ne_Pow_empty (∧ₑ₁ h)) } }
    { assume hcb;
      refine ReplaceI (Pow empty) c (Pow (Pow empty))
        (λ x y, (x = empty ∧ y = a) ∨ (x = Pow empty ∧ y = b))
        (∨ᵢ₂ (∧ᵢ (eq_refl (Pow empty)) hcb)) Pow_empty_in_PowPow _;
      assume y hy;
      refine ∨ₑ hy _ _
      { assume h; refine ⊥ₑ (empty_ne_Pow_empty (eq_sym (∧ₑ₁ h))) }
      { assume h; rewrite hcb; refine ∧ₑ₂ h } } }
end;

// Upair intro/elim
opaque symbol UpairI1 (a b : τ ι) : π (a ∈ Upair a b) ≔
begin
  assume a b;
  refine ∧ₑ₂ (Upair_iff a a b) _;
  refine ∨ᵢ₁ (eq_refl a)
end;

opaque symbol UpairI2 (a b : τ ι) : π (b ∈ Upair a b) ≔
begin
  assume a b;
  refine ∧ₑ₂ (Upair_iff b a b) _;
  refine ∨ᵢ₂ (eq_refl b)
end;

opaque symbol UpairE (c a b : τ ι) :
  π (c ∈ Upair a b) → π (c = a ∨ c = b) ≔
begin
  assume c a b h;
  refine ∧ₑ₁ (Upair_iff c a b) h
end;

// ===========================================================================
// Binary union — A ∪ B = ⋃(Upair(A,B))
// ===========================================================================

// Un membership: c ∈ A ∪ B ⟷ c ∈ A ∨ c ∈ B
opaque symbol Un_iff (c A B : τ ι) :
  π ((c ∈ Un A B) ⇔ (c ∈ A ∨ c ∈ B)) ≔
begin
  assume c A B;
  rewrite Un_def;
  apply ∧ᵢ
  { // forward
    assume hc;
    have hbex : π (Bex (Upair A B) (λ D, c ∈ D))
      { refine UnionE c (Upair A B) hc };
    refine ∃ₑ hbex _;
    assume D hD;
    have hDin : π (D ∈ Upair A B) { refine ∧ₑ₁ hD };
    have hcD : π (c ∈ D) { refine ∧ₑ₂ hD };
    have hdisj : π (D = A ∨ D = B) { refine UpairE D A B hDin };
    refine ∨ₑ hdisj _ _
    { assume hDA; rewrite left hDA; refine ∨ᵢ₁ hcD }
    { assume hDB; rewrite left hDB; refine ∨ᵢ₂ hcD } }
  { // backward
    assume hdisj;
    refine ∨ₑ hdisj _ _
    { assume hcA; refine UnionI c A (Upair A B) hcA (UpairI1 A B) }
    { assume hcB; refine UnionI c B (Upair A B) hcB (UpairI2 A B) } }
end;

// Un intro/elim
opaque symbol UnI1 (c A B : τ ι) : π (c ∈ A) → π (c ∈ Un A B) ≔
begin
  assume c A B h;
  refine ∧ₑ₂ (Un_iff c A B) (∨ᵢ₁ h)
end;

opaque symbol UnI2 (c A B : τ ι) : π (c ∈ B) → π (c ∈ Un A B) ≔
begin
  assume c A B h;
  refine ∧ₑ₂ (Un_iff c A B) (∨ᵢ₂ h)
end;

opaque symbol UnE (c A B : τ ι) :
  π (c ∈ Un A B) → π (c ∈ A ∨ c ∈ B) ≔
begin
  assume c A B h;
  refine ∧ₑ₁ (Un_iff c A B) h
end;

// ===========================================================================
// General intersection — ⋂(A) = {x ∈ ⋃A | ∀y∈A. x∈y}
// ===========================================================================

// ===========================================================================
// Binary intersection — A ∩ B
// ===========================================================================

// Int membership: c ∈ A ∩ B ⟷ c ∈ A ∧ c ∈ B
opaque symbol Int_iff (c A B : τ ι) :
  π ((c ∈ Int A B) ⇔ (c ∈ A ∧ c ∈ B)) ≔
begin
  assume c A B;
  // Int A B = Collect (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y))
  rewrite Int_def;
  rewrite Inter_def;
  apply ∧ᵢ
  { assume hc;
    // hc : c ∈ Collect (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y))
    have hball : π (Ball (Upair A B) (λ y, c ∈ y))
      { refine CollectD2 c (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y)) hc };
    // hball: ∀ y ∈ Upair A B. c ∈ y
    apply ∧ᵢ
    { refine hball A (UpairI1 A B) }
    { refine hball B (UpairI2 A B) } }
  { assume hcAB;
    have hcA : π (c ∈ A) { refine ∧ₑ₁ hcAB };
    have hcB : π (c ∈ B) { refine ∧ₑ₂ hcAB };
    // Need: c ∈ Collect (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y))
    refine CollectI c (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y)) _ _
    { // c ∈ Union (Upair A B)
      refine UnionI c A (Upair A B) hcA (UpairI1 A B) }
    { // Ball (Upair A B) (λ y, c ∈ y)
      assume y hy;
      have hdisj : π (y = A ∨ y = B) { refine UpairE y A B hy };
      refine ∨ₑ hdisj _ _
      { assume hyA; rewrite hyA; apply hcA }
      { assume hyB; rewrite hyB; apply hcB } } }
end;

// Int intro/elim
opaque symbol IntI (c A B : τ ι) :
  π (c ∈ A) → π (c ∈ B) → π (c ∈ Int A B) ≔
begin
  assume c A B hA hB;
  refine ∧ₑ₂ (Int_iff c A B) (∧ᵢ hA hB)
end;

opaque symbol IntD1 (c A B : τ ι) :
  π (c ∈ Int A B) → π (c ∈ A) ≔
begin
  assume c A B h;
  refine ∧ₑ₁ (∧ₑ₁ (Int_iff c A B) h)
end;

opaque symbol IntD2 (c A B : τ ι) :
  π (c ∈ Int A B) → π (c ∈ B) ≔
begin
  assume c A B h;
  refine ∧ₑ₂ (∧ₑ₁ (Int_iff c A B) h)
end;

// ===========================================================================
// Set difference — A \ B = {x ∈ A | x ∉ B}
// ===========================================================================

// Diff membership: c ∈ Diff A B ⟷ c ∈ A ∧ c ∉ B
opaque symbol Diff_iff (c A B : τ ι) :
  π ((c ∈ Diff A B) ⇔ (c ∈ A ∧ c ∉ B)) ≔
begin
  assume c A B;
  rewrite Diff_def;
  apply Collect_iff c A (λ x, x ∉ B)
end;

opaque symbol DiffI (c A B : τ ι) :
  π (c ∈ A) → π (c ∉ B) → π (c ∈ Diff A B) ≔
begin
  assume c A B hA hnB;
  refine ∧ₑ₂ (Diff_iff c A B) (∧ᵢ hA hnB)
end;

opaque symbol DiffD1 (c A B : τ ι) :
  π (c ∈ Diff A B) → π (c ∈ A) ≔
begin
  assume c A B h;
  refine ∧ₑ₁ (∧ₑ₁ (Diff_iff c A B) h)
end;

opaque symbol DiffD2 (c A B : τ ι) :
  π (c ∈ Diff A B) → π (c ∉ B) ≔
begin
  assume c A B h;
  refine ∧ₑ₂ (∧ₑ₁ (Diff_iff c A B) h)
end;

// ===========================================================================
// cons — cons(a, A) = Upair(a,a) ∪ A  (adjoin element)
// ===========================================================================

// cons membership: c ∈ cons(a, A) ⟷ c = a ∨ c ∈ A
opaque symbol cons_iff (c a A : τ ι) :
  π ((c ∈ cons a A) ⇔ (c = a ∨ c ∈ A)) ≔
begin
  assume c a A;
  rewrite cons_def;
  apply ∧ᵢ
  { assume hc;
    have hdisj : π (c ∈ Upair a a ∨ c ∈ A) { refine UnE c (Upair a a) A hc };
    refine ∨ₑ hdisj _ _
    { assume hup;
      have hdisj2 : π (c = a ∨ c = a) { refine UpairE c a a hup };
      refine ∨ₑ hdisj2 _ _
      { assume h; refine ∨ᵢ₁ h }
      { assume h; refine ∨ᵢ₁ h } }
    { assume hA; refine ∨ᵢ₂ hA } }
  { assume hdisj;
    refine ∨ₑ hdisj _ _
    { assume hca;
      refine UnI1 c (Upair a a) A _;
      rewrite hca;
      refine UpairI1 a a }
    { assume hcA; refine UnI2 c (Upair a a) A hcA } }
end;

opaque symbol consI1 (a A : τ ι) : π (a ∈ cons a A) ≔
begin
  assume a A;
  refine ∧ₑ₂ (cons_iff a a A) (∨ᵢ₁ (eq_refl a))
end;

opaque symbol consI2 (c a A : τ ι) : π (c ∈ A) → π (c ∈ cons a A) ≔
begin
  assume c a A h;
  refine ∧ₑ₂ (cons_iff c a A) (∨ᵢ₂ h)
end;

// ===========================================================================
// Singleton — {a} = cons(a, empty)
// ===========================================================================

opaque symbol singleton_iff (c a : τ ι) :
  π ((c ∈ singleton a) ⇔ (c = a)) ≔
begin
  assume c a;
  apply ∧ᵢ
  { assume hc;
    have hdisj : π (c = a ∨ c ∈ empty)
      { refine ∧ₑ₁ (cons_iff c a empty) hc };
    refine ∨ₑ hdisj _ _
    { assume h; apply h }
    { assume h; refine ⊥ₑ (emptyE c h) } }
  { assume hca;
    refine ∧ₑ₂ (cons_iff c a empty) (∨ᵢ₁ hca) }
end;

opaque symbol singletonI (a : τ ι) : π (a ∈ singleton a) ≔
begin
  assume a;
  refine consI1 a empty
end;

// singletonE: z ∈ {a} → z = a   (Isabelle upair.thy:148, singleton_iff [THEN iffD1])
opaque symbol singletonE (z a : τ ι) :
  π (z ∈ singleton a) → π (z = a) ≔
begin
  assume z a hz;
  refine ∧ₑ₁ (singleton_iff z a) hz
end;

// ===========================================================================
// Foundation consequences (proved here since they need singleton/Upair)
// ===========================================================================

// Foundation consequence: no set is a member of itself
opaque symbol mem_irrefl (A : τ ι) : π (A ∉ A) ≔
begin
  assume A hAA;
  // Apply foundation to singleton A = cons A empty
  have hfound : π (singleton A = empty ∨ Bex (singleton A) (λ x, Ball x (λ y, y ∉ singleton A)))
    { refine foundation (singleton A) };
  // Case split on foundation
  refine ∨ₑ hfound _ _
  { // Case 1: singleton A = empty → contradiction (A ∈ singleton A)
    assume heq;
    refine emptyE A _;
    rewrite left heq;
    refine singletonI A }
  { // Case 2: there exists x ∈ singleton A with Ball x (λ y, y ∉ singleton A)
    assume hbex;
    refine ∃ₑ hbex _;
    assume x hx;
    have hxsing : π (x ∈ singleton A) { refine ∧ₑ₁ hx };
    have hball : π (Ball x (λ y, y ∉ singleton A)) { refine ∧ₑ₂ hx };
    // x = A (since x ∈ singleton A)
    have hxA : π (x = A) { refine ∧ₑ₁ (singleton_iff x A) hxsing };
    // A ∈ A (hAA), so A ∈ x (since x = A via ind_eq), so hball gives A ∉ singleton A
    // But A ∈ singleton A — contradiction
    have hAxin : π (A ∈ x) { refine ind_eq hxA (λ z, A ∈ z) hAA };
    refine hball A hAxin (singletonI A) }
end;

// Foundation consequence: membership is asymmetric
opaque symbol mem_asym (A B : τ ι) : π (A ∈ B) → π (B ∉ A) ≔
begin
  assume A B hAB hBA;
  // Apply foundation to Upair A B
  have hfound : π (Upair A B = empty ∨ Bex (Upair A B) (λ x, Ball x (λ y, y ∉ Upair A B)))
    { refine foundation (Upair A B) };
  // Upair A B ≠ empty since A ∈ Upair A B
  refine ∨ₑ hfound _ _
  { // Case 1: Upair A B = empty → contradiction
    assume heq;
    refine emptyE A _;
    rewrite left heq;
    refine UpairI1 A B }
  { // Case 2: ∃ x ∈ Upair(A,B) with Ball x (λ y, y ∉ Upair A B)
    assume hbex;
    refine ∃ₑ hbex _;
    assume x hx;
    have hxup : π (x ∈ Upair A B) { refine ∧ₑ₁ hx };
    have hball : π (Ball x (λ y, y ∉ Upair A B)) { refine ∧ₑ₂ hx };
    // x = A or x = B
    have hdisj : π (x = A ∨ x = B) { refine UpairE x A B hxup };
    refine ∨ₑ hdisj _ _
    { // x = A: B ∈ A (hBA), so B ∈ x, so B ∉ Upair A B. But B ∈ Upair A B — contradiction.
      assume hxA;
      have hBxin : π (B ∈ x) { refine ind_eq hxA (λ z, B ∈ z) hBA };
      refine hball B hBxin (UpairI2 A B) }
    { // x = B: A ∈ B (hAB), so A ∈ x, so A ∉ Upair A B. But A ∈ Upair A B — contradiction.
      assume hxB;
      have hAxin : π (A ∈ x) { refine ind_eq hxB (λ z, A ∈ z) hAB };
      refine hball A hAxin (UpairI1 A B) } }
end;

// ===========================================================================
// Successor — succ(i) = cons(i, i)
// ===========================================================================

opaque symbol succ_iff (c i : τ ι) :
  π ((c ∈ succ i) ⇔ (c = i ∨ c ∈ i)) ≔
begin
  assume c i;
  rewrite succ_def;
  apply cons_iff c i i
end;

opaque symbol succI1 (i : τ ι) : π (i ∈ succ i) ≔
begin
  assume i;
  rewrite succ_def;
  refine consI1 i i
end;

opaque symbol succI2 (c i : τ ι) : π (c ∈ i) → π (c ∈ succ i) ≔
begin
  assume c i h;
  rewrite succ_def;
  refine consI2 c i i h
end;

// succ_neq_0 (Isabelle upair.thy): succ(n) is never 0.
opaque symbol succ_neq_0 (n : τ ι) : π (succ n ≠ empty) ≔
begin
  assume n h;
  refine emptyE n _;
  rewrite left h;
  refine succI1 n
end;

// ===========================================================================
// Infinity axiom (now that succ is defined)
// ===========================================================================

// ===========================================================================
// The (definite description) and If (conditional)
// ===========================================================================

// The(P) ≡ ⋃({y . x ∈ {0}, P(y)}) (ZF_Base.lp): a unique witness a makes the
// replacement {a} and ⋃{a} = a; without one it is 0 (the_0) — no Hilbert
// choice anywhere.

// the_equality: if P holds at a and only at a, then The(P) = a.  (upair.thy)
opaque symbol the_equality (P : τ ι → Prop) (a : τ ι) :
  π (P a) → (Π (x : τ ι), π (P x) → π (x = a)) → π (The P = a) ≔
begin
  assume P a hPa huniq;
  rewrite The_def;
  refine equality_iffI _ _ _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    have hb : π (Bex (Replace (singleton empty) (λ _ y, P y)) (λ B, x ∈ B))
      { refine UnionE x _ hx };
    refine ∃ₑ hb _;
    assume B hB;
    have hguard : π (Bex (singleton empty)
                         (λ _, P B ∧ (`∀ (z : τ ι), P z ⇒ z = B)))
      { refine ∧ₑ₁ (Replace_iff B (singleton empty) (λ _ y, P y)) (∧ₑ₁ hB) };
    refine ∃ₑ hguard _;
    assume w hw;
    have hBa : π (B = a) { refine huniq B (∧ₑ₁ (∧ₑ₂ hw)) };
    refine ind_eq (eq_sym hBa) (λ t, x ∈ t) (∧ₑ₂ hB) }
  { assume hxa;
    have huniv : π (`∀ (z : τ ι), P z ⇒ z = a)
      { assume z hz; refine huniq z hz };
    have haPR : π (a ∈ Replace (singleton empty) (λ _ y, P y))
      { refine ∧ₑ₂ (Replace_iff a (singleton empty) (λ _ y, P y)) _;
        refine ∃ᵢ empty (∧ᵢ (singletonI empty) (∧ᵢ hPa huniv)) };
    refine UnionI x a _ hxa haPR }
end;

// theI: a unique witness satisfies its own description.  (Isabelle theI,
// with ∃!x. P(x) spelled out as ∃x. P(x) ∧ ∀z. P(z) → z = x.)
opaque symbol theI (P : τ ι → Prop) :
  π (`∃ (x : τ ι), P x ∧ (`∀ (z : τ ι), P z ⇒ z = x)) → π (P (The P)) ≔
begin
  assume P hex;
  refine ∃ₑ hex _;
  assume x hx;
  have heq : π (The P = x)
    { refine the_equality P x (∧ₑ₁ hx) _;
      assume z hz; refine (∧ₑ₂ hx) z hz };
  rewrite heq;
  refine ∧ₑ₁ hx
end;

// the_0: without a unique witness the description defaults to 0.  (Isabelle
// the_0: ¬(∃!x. P(x)) ⟹ (THE x. P(x)) = 0 — provable only because The is
// ε-free.)
opaque symbol the_0 (P : τ ι → Prop) :
  π (¬ (`∃ (x : τ ι), P x ∧ (`∀ (z : τ ι), P z ⇒ z = x))) →
  π (The P = empty) ≔
begin
  assume P hno;
  rewrite The_def;
  refine equality_iffI _ _ _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    have hb : π (Bex (Replace (singleton empty) (λ _ y, P y)) (λ B, x ∈ B))
      { refine UnionE x _ hx };
    refine ∃ₑ hb _;
    assume B hB;
    have hguard : π (Bex (singleton empty)
                         (λ _, P B ∧ (`∀ (z : τ ι), P z ⇒ z = B)))
      { refine ∧ₑ₁ (Replace_iff B (singleton empty) (λ _ y, P y)) (∧ₑ₁ hB) };
    refine ∃ₑ hguard _;
    assume w hw;
    refine ⊥ₑ (hno (∃ᵢ B (∧ₑ₂ hw))) }
  { assume hx; refine ⊥ₑ (emptyE x hx) }
end;

// If(P, a, b) = The(λ x. (P ∧ x = a) ∨ (¬P ∧ x = b))
// If_P: when P holds, If(P,a,b) = a.  (Isabelle: if_P)
// The defining predicate collapses to x = a, a unique description.
opaque symbol If_P (P : Prop) (a b : τ ι) : π P → π (If P a b = a) ≔
begin
  assume P a b hP;
  rewrite If_def;
  refine the_equality (λ x, (P ∧ x = a) ∨ (¬ P ∧ x = b)) a
    (∨ᵢ₁ (∧ᵢ hP (eq_refl a))) _;
  assume x hx;
  refine ∨ₑ hx _ _
  { assume h; refine ∧ₑ₂ h }
  { assume h; refine ⊥ₑ ((∧ₑ₁ h) hP) }
end;

// If_not_P: when P fails, If(P,a,b) = b.  (Isabelle: if_not_P)
opaque symbol If_not_P (P : Prop) (a b : τ ι) : π (¬ P) → π (If P a b = b) ≔
begin
  assume P a b hnP;
  rewrite If_def;
  refine the_equality (λ x, (P ∧ x = a) ∨ (¬ P ∧ x = b)) b
    (∨ᵢ₂ (∧ᵢ hnP (eq_refl b))) _;
  assume x hx;
  refine ∨ₑ hx _ _
  { assume h; refine ⊥ₑ (hnP (∧ₑ₁ h)) }
  { assume h; refine ∧ₑ₂ h }
end;

// succ_neq_self: succ(b) ≠ b  (proved, via mem_irrefl / foundation)
opaque symbol succ_neq_self (b : τ ι) : π (succ b ≠ b) ≔
begin
  assume b heq;
  // b ∈ succ b by succI1
  have hbsucc : π (b ∈ succ b) { refine succI1 b };
  // rewrite succ b = b to get b ∈ b
  have hbb : π (b ∈ b) { refine ind_eq (eq_sym heq) (λ z, b ∈ z) hbsucc };
  // contradiction with mem_irrefl
  refine mem_irrefl b hbb
end;

// cons is not empty
opaque symbol cons_not_empty (a A : τ ι) : π (cons a A ≠ empty) ≔
begin
  assume a A heq;
  have h : π (a ∈ cons a A) { refine consI1 a A };
  refine emptyE a _;
  rewrite left heq;
  apply h
end;

// ===========================================================================
// Collect_subset: {x ∈ A | P x} ⊆ A   (from upair.thy / subset.thy)
// ===========================================================================
opaque symbol Collect_subset (A : τ ι) (P : τ ι → Prop) :
  π (Collect A P ⊆ A) ≔
begin
  assume A P x hx;
  refine CollectD1 x A P hx
end;
