// upair: rules for unordered pairs, binary union/intersection/difference,
// cons, succ, descriptions and conditionals
//
// Isabelle source: upair.thy. The constants (Upair, Un, Int, Diff, cons,
// succ, The, If, …) are defined in ZF_Base.lp, as in Isabelle's ZF_Base.thy.
// Sections follow upair.thy. Port-shaped companions of Isabelle's
// elimination rules (UpairD, UnD, singletonD, mem_asymD) give the
// disjunction / negation directly.

require open ZF.ZF_Base;

// ===========================================================================
// Unordered Pairs: constant Upair
// ===========================================================================

// Upair(a,b) ≡ {y. x∈Pow(Pow(0)), (x=0 ∧ y=a) | (x=Pow(0) ∧ y=b)}  (ZF_Base.lp)

// Key facts about Pow(Pow(empty)):
// - empty ∈ Pow(Pow(empty))         [since empty ⊆ Pow(empty)]
// - Pow(empty) ∈ Pow(Pow(empty))    [since Pow(empty) ⊆ Pow(empty)]
// - empty ≠ Pow(empty)              [since empty ∈ Pow(empty)]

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
  refine not_mem_empty empty h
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

// Port companion of UpairE: the disjunction itself.
opaque symbol UpairD (c a b : τ ι) :
  π (c ∈ Upair a b) → π (c = a ∨ c = b) ≔
begin
  assume c a b h;
  refine ∧ₑ₁ (Upair_iff c a b) h
end;

opaque symbol UpairE (a b c : τ ι) (P : Prop) :
  π (a ∈ Upair b c) → (π (a = b) → π P) → (π (a = c) → π P) → π P ≔
begin
  assume a b c P h h1 h2;
  refine ∨ₑ (UpairD a b c h) h1 h2
end;

// ===========================================================================
// Rules for Binary Union, Defined via Upair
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
      { refine UnionE_bex c (Upair A B) hc };
    refine ∃ₑ hbex _;
    assume D hD;
    have hDin : π (D ∈ Upair A B) { refine ∧ₑ₁ hD };
    have hcD : π (c ∈ D) { refine ∧ₑ₂ hD };
    have hdisj : π (D = A ∨ D = B) { refine UpairD D A B hDin };
    refine ∨ₑ hdisj _ _
    { assume hDA; rewrite left hDA; refine ∨ᵢ₁ hcD }
    { assume hDB; rewrite left hDB; refine ∨ᵢ₂ hcD } }
  { // backward
    assume hdisj;
    refine ∨ₑ hdisj _ _
    { assume hcA; refine UnionI c A (Upair A B) hcA (UpairI1 A B) }
    { assume hcB; refine UnionI c B (Upair A B) hcB (UpairI2 A B) } }
end;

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

// Port companion of UnE: the disjunction itself.
opaque symbol UnD (c A B : τ ι) :
  π (c ∈ Un A B) → π (c ∈ A ∨ c ∈ B) ≔
begin
  assume c A B h;
  refine ∧ₑ₁ (Un_iff c A B) h
end;

opaque symbol UnE (c A B : τ ι) (P : Prop) :
  π (c ∈ Un A B) → (π (c ∈ A) → π P) → (π (c ∈ B) → π P) → π P ≔
begin
  assume c A B P h h1 h2;
  refine ∨ₑ (UnD c A B h) h1 h2
end;

// Stronger version of the rule above
opaque symbol UnE' (c A B : τ ι) (P : Prop) :
  π (c ∈ Un A B) → (π (c ∈ A) → π P) → (π (c ∈ B) → π (c ∉ A) → π P) → π P ≔
begin
  assume c A B P h h1 h2;
  refine ∨ₑ (em (c ∈ A)) h1 _;
  assume hnA;
  refine UnE c A B P h h1 _;
  assume hB;
  refine h2 hB hnA
end;

// Classical introduction rule: no commitment to A vs B
opaque symbol UnCI (c B A : τ ι) :
  (π (c ∉ B) → π (c ∈ A)) → π (c ∈ Un A B) ≔
begin
  assume c B A h;
  refine ∨ₑ (em (c ∈ B)) _ _
  { assume hB; refine UnI2 c A B hB }
  { assume hnB; refine UnI1 c A B (h hnB) }
end;

// ===========================================================================
// Rules for Binary Intersection, Defined via Upair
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
    have hball : π (Ball (Upair A B) (λ y, c ∈ y))
      { refine CollectD2 c (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y)) hc };
    apply ∧ᵢ
    { refine hball A (UpairI1 A B) }
    { refine hball B (UpairI2 A B) } }
  { assume hcAB;
    have hcA : π (c ∈ A) { refine ∧ₑ₁ hcAB };
    have hcB : π (c ∈ B) { refine ∧ₑ₂ hcAB };
    refine CollectI c (Union (Upair A B)) (λ x, Ball (Upair A B) (λ y, x ∈ y)) _ _
    { // c ∈ Union (Upair A B)
      refine UnionI c A (Upair A B) hcA (UpairI1 A B) }
    { // Ball (Upair A B) (λ y, c ∈ y)
      assume y hy;
      have hdisj : π (y = A ∨ y = B) { refine UpairD y A B hy };
      refine ∨ₑ hdisj _ _
      { assume hyA; rewrite hyA; apply hcA }
      { assume hyB; rewrite hyB; apply hcB } } }
end;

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

opaque symbol IntE (c A B : τ ι) (P : Prop) :
  π (c ∈ Int A B) → (π (c ∈ A) → π (c ∈ B) → π P) → π P ≔
begin
  assume c A B P h h1;
  refine h1 (IntD1 c A B h) (IntD2 c A B h)
end;

// ===========================================================================
// Rules for Set Difference, Defined via Upair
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

opaque symbol DiffE (c A B : τ ι) (P : Prop) :
  π (c ∈ Diff A B) → (π (c ∈ A) → π (c ∉ B) → π P) → π P ≔
begin
  assume c A B P h h1;
  refine h1 (DiffD1 c A B h) (DiffD2 c A B h)
end;

// ===========================================================================
// Rules for cons
// ===========================================================================

// cons membership: c ∈ cons(a, A) ⟷ c = a ∨ c ∈ A
opaque symbol cons_iff (c a A : τ ι) :
  π ((c ∈ cons a A) ⇔ (c = a ∨ c ∈ A)) ≔
begin
  assume c a A;
  rewrite cons_def;
  apply ∧ᵢ
  { assume hc;
    have hdisj : π (c ∈ Upair a a ∨ c ∈ A) { refine UnD c (Upair a a) A hc };
    refine ∨ₑ hdisj _ _
    { assume hup;
      have hdisj2 : π (c = a ∨ c = a) { refine UpairD c a a hup };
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

opaque symbol consE (a b A : τ ι) (P : Prop) :
  π (a ∈ cons b A) → (π (a = b) → π P) → (π (a ∈ A) → π P) → π P ≔
begin
  assume a b A P h h1 h2;
  refine ∨ₑ (∧ₑ₁ (cons_iff a b A) h) h1 h2
end;

// Stronger version of the rule above
opaque symbol consE' (a b A : τ ι) (P : Prop) :
  π (a ∈ cons b A) → (π (a = b) → π P) → (π (a ∈ A) → π (a ≠ b) → π P) →
  π P ≔
begin
  assume a b A P h h1 h2;
  refine ∨ₑ (em (a = b)) h1 _;
  assume hne;
  refine consE a b A P h h1 _;
  assume hA;
  refine h2 hA hne
end;

// Classical introduction rule
opaque symbol consCI (a B b : τ ι) :
  (π (a ∉ B) → π (a = b)) → π (a ∈ cons b B) ≔
begin
  assume a B b h;
  refine ∨ₑ (em (a ∈ B)) _ _
  { assume hB; refine consI2 a b B hB }
  { assume hnB; refine ∧ₑ₂ (cons_iff a b B) (∨ᵢ₁ (h hnB)) }
end;

opaque symbol cons_not_0 (a B : τ ι) : π (cons a B ≠ empty) ≔
begin
  assume a B heq;
  refine not_mem_empty a _;
  rewrite left heq;
  refine consI1 a B
end;

// lemmas cons_neq_0 = cons_not_0 [THEN notE]
opaque symbol cons_neq_0 (a B : τ ι) (R : Prop) :
  π (cons a B = empty) → π R ≔
begin
  assume a B R h;
  refine ⊥ₑ (cons_not_0 a B h)
end;

// ===========================================================================
// Singletons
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
    { assume h; refine ⊥ₑ (not_mem_empty c h) } }
  { assume hca;
    refine ∧ₑ₂ (cons_iff c a empty) (∨ᵢ₁ hca) }
end;

opaque symbol singletonI (a : τ ι) : π (a ∈ singleton a) ≔
begin
  assume a;
  refine consI1 a empty
end;

// Port companion of singletonE: singleton_iff [THEN iffD1].
opaque symbol singletonD (z a : τ ι) :
  π (z ∈ singleton a) → π (z = a) ≔
begin
  assume z a hz;
  refine ∧ₑ₁ (singleton_iff z a) hz
end;

// lemmas singletonE = singleton_iff [THEN iffD1, elim_format]
opaque symbol singletonE (a b : τ ι) (P : Prop) :
  π (a ∈ singleton b) → (π (a = b) → π P) → π P ≔
begin
  assume a b P h h1;
  refine h1 (singletonD a b h)
end;

// ===========================================================================
// Descriptions
// ===========================================================================

// The(P) ≡ ⋃({y . x ∈ {0}, P(y)}) (ZF_Base.lp): a unique witness a makes the
// replacement {a} and ⋃{a} = a; without one it is 0 (the_0) — no Hilbert
// choice anywhere.

// the_equality: if P holds at a and only at a, then The(P) = a.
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
      { refine UnionE_bex x _ hx };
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

// Only use this if you already know ∃!x. P(x)
opaque symbol the_equality2 (P : τ ι → Prop) (a : τ ι) :
  π (Ex1 P) → π (P a) → π (The P = a) ≔
begin
  assume P a hex hPa;
  refine ∃ₑ hex _;
  assume w hw;
  have haw : π (a = w) { refine (∧ₑ₂ hw) a hPa };
  refine the_equality P a hPa _;
  assume x hx;
  have hxw : π (x = w) { refine (∧ₑ₂ hw) x hx };
  rewrite hxw; rewrite haw; reflexivity
end;

// theI: a unique witness satisfies its own description.
opaque symbol theI (P : τ ι → Prop) :
  π (Ex1 P) → π (P (The P)) ≔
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

// the_0: without a unique witness the description defaults to 0 (provable
// only because The is ε-free).
opaque symbol the_0 (P : τ ι → Prop) :
  π (¬ (Ex1 P)) → π (The P = empty) ≔
begin
  assume P hno;
  rewrite The_def;
  refine equality_iffI _ _ _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    have hb : π (Bex (Replace (singleton empty) (λ _ y, P y)) (λ B, x ∈ B))
      { refine UnionE_bex x _ hx };
    refine ∃ₑ hb _;
    assume B hB;
    have hguard : π (Bex (singleton empty)
                         (λ _, P B ∧ (`∀ (z : τ ι), P z ⇒ z = B)))
      { refine ∧ₑ₁ (Replace_iff B (singleton empty) (λ _ y, P y)) (∧ₑ₁ hB) };
    refine ∃ₑ hguard _;
    assume w hw;
    refine ⊥ₑ (hno (∃ᵢ B (∧ₑ₂ hw))) }
  { assume hx; refine ⊥ₑ (not_mem_empty x hx) }
end;

// Easier to apply than theI: conclusion has only one occurrence of P
opaque symbol theI2 (Q P : τ ι → Prop) :
  (π (¬ (Q empty)) → π (Ex1 P)) → (Π (x : τ ι), π (P x) → π (Q x)) →
  π (Q (The P)) ≔
begin
  assume Q P p1 p2;
  refine ∨ₑ (em (Ex1 P)) _ _
  { assume hex; refine p2 (The P) (theI P hex) }
  { assume hno;
    rewrite the_0 P hno;
    refine ∨ₑ (em (Q empty)) _ _
    { assume hQ; refine hQ }
    { assume hnQ; refine ⊥ₑ (hno (p1 hnQ)) } }
end;

opaque symbol the_eq_trivial (a : τ ι) : π (The (λ x, x = a) = a) ≔
begin
  assume a;
  refine the_equality (λ x, x = a) a (eq_refl a) _;
  assume x hx; refine hx
end;

opaque symbol the_eq_trivial2 (a : τ ι) : π (The (λ x, a = x) = a) ≔
begin
  assume a;
  refine the_equality (λ x, a = x) a (eq_refl a) _;
  assume x hx; refine eq_sym hx
end;

// ===========================================================================
// Conditional Terms: if-then-else
// ===========================================================================

// If(P, a, b) = The(λ x. (P ∧ x = a) ∨ (¬P ∧ x = b))   (ZF_Base.lp)

opaque symbol if_true (a b : τ ι) : π (If ⊤ a b = a) ≔
begin
  assume a b;
  rewrite If_def;
  refine the_equality (λ x, (⊤ ∧ x = a) ∨ (¬ ⊤ ∧ x = b)) a
    (∨ᵢ₁ (∧ᵢ ⊤ᵢ (eq_refl a))) _;
  assume x hx;
  refine ∨ₑ hx _ _
  { assume h; refine ∧ₑ₂ h }
  { assume h; refine ⊥ₑ ((∧ₑ₁ h) ⊤ᵢ) }
end;

opaque symbol if_false (a b : τ ι) : π (If ⊥ a b = b) ≔
begin
  assume a b;
  rewrite If_def;
  refine the_equality (λ x, (⊥ ∧ x = a) ∨ (¬ ⊥ ∧ x = b)) b
    (∨ᵢ₂ (∧ᵢ (λ h, h) (eq_refl b))) _;
  assume x hx;
  refine ∨ₑ hx _ _
  { assume h; refine ⊥ₑ (∧ₑ₁ h) }
  { assume h; refine ∧ₑ₂ h }
end;

// if_P: when P holds, If(P,a,b) = a.
// (Not needed for rewriting in Isabelle, since P would rewrite to True.)
opaque symbol if_P (P : Prop) (a b : τ ι) : π P → π (If P a b = a) ≔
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

// if_not_P: when P fails, If(P,a,b) = b.
opaque symbol if_not_P (P : Prop) (a b : τ ι) : π (¬ P) → π (If P a b = b) ≔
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

// Never use with case splitting, or if P is known to be true or false
opaque symbol if_cong (P Q : Prop) (a c b d : τ ι) :
  π (P ⇔ Q) → (π Q → π (a = c)) → (π (¬ Q) → π (b = d)) →
  π (If P a b = If Q c d) ≔
begin
  assume P Q a c b d hPQ hac hbd;
  refine ∨ₑ (em Q) _ _
  { assume hQ;
    rewrite if_P P a b (∧ₑ₂ hPQ hQ);
    rewrite if_P Q c d hQ;
    refine hac hQ }
  { assume hnQ;
    rewrite if_not_P P a b (λ hP, hnQ (∧ₑ₁ hPQ hP));
    rewrite if_not_P Q c d hnQ;
    refine hbd hnQ }
end;

// Prevents simplification of x and y: faster and allows the execution of
// functional programs.
opaque symbol if_weak_cong (P Q : Prop) (x y : τ ι) :
  π (P ⇔ Q) → π (If P x y = If Q x y) ≔
begin
  assume P Q x y hPQ;
  refine if_cong P Q x x y y hPQ _ _
  { assume hq; reflexivity }
  { assume hq; reflexivity }
end;

opaque symbol split_if (P : τ ι → Prop) (Q : Prop) (x y : τ ι) :
  π (P (If Q x y) ⇔ ((Q ⇒ P x) ∧ (¬ Q ⇒ P y))) ≔
begin
  assume P Q x y;
  refine ∨ₑ (em Q) _ _
  { assume hQ;
    rewrite if_P Q x y hQ;
    apply ∧ᵢ
    { assume hPx; refine ∧ᵢ (λ _, hPx) (λ hnQ, ⊥ₑ (hnQ hQ)) }
    { assume h; refine ∧ₑ₁ h hQ } }
  { assume hnQ;
    rewrite if_not_P Q x y hnQ;
    apply ∧ᵢ
    { assume hPy; refine ∧ᵢ (λ hQ, ⊥ₑ (hnQ hQ)) (λ _, hPy) }
    { assume h; refine ∧ₑ₂ h hnQ } }
end;

// Rewrite rules for boolean case-splitting: faster than split_if [split]

// lemmas split_if_eq1 = split_if [of "λx. x = b"] for b
opaque symbol split_if_eq1 (Q : Prop) (x y b : τ ι) :
  π ((If Q x y = b) ⇔ ((Q ⇒ x = b) ∧ (¬ Q ⇒ y = b))) ≔
begin
  assume Q x y b;
  refine split_if (λ z, z = b) Q x y
end;

// lemmas split_if_eq2 = split_if [of "λx. a = x"] for a
opaque symbol split_if_eq2 (a : τ ι) (Q : Prop) (x y : τ ι) :
  π ((a = If Q x y) ⇔ ((Q ⇒ a = x) ∧ (¬ Q ⇒ a = y))) ≔
begin
  assume a Q x y;
  refine split_if (λ z, a = z) Q x y
end;

// lemmas split_if_mem1 = split_if [of "λx. x ∈ b"] for b
opaque symbol split_if_mem1 (Q : Prop) (x y b : τ ι) :
  π ((If Q x y ∈ b) ⇔ ((Q ⇒ x ∈ b) ∧ (¬ Q ⇒ y ∈ b))) ≔
begin
  assume Q x y b;
  refine split_if (λ z, z ∈ b) Q x y
end;

// lemmas split_if_mem2 = split_if [of "λx. a ∈ x"] for a
opaque symbol split_if_mem2 (a : τ ι) (Q : Prop) (x y : τ ι) :
  π ((a ∈ If Q x y) ⇔ ((Q ⇒ a ∈ x) ∧ (¬ Q ⇒ a ∈ y))) ≔
begin
  assume a Q x y;
  refine split_if (λ z, a ∈ z) Q x y
end;

// Logically equivalent to split_if_mem2
opaque symbol if_iff (a : τ ι) (P : Prop) (x y : τ ι) :
  π (a ∈ If P x y ⇔ ((P ∧ a ∈ x) ∨ (¬ P ∧ a ∈ y))) ≔
begin
  assume a P x y;
  refine ∨ₑ (em P) _ _
  { assume hP;
    rewrite if_P P x y hP;
    apply ∧ᵢ
    { assume h; refine ∨ᵢ₁ (∧ᵢ hP h) }
    { assume h;
      refine ∨ₑ h _ _
      { assume h1; refine ∧ₑ₂ h1 }
      { assume h2; refine ⊥ₑ (∧ₑ₁ h2 hP) } } }
  { assume hnP;
    rewrite if_not_P P x y hnP;
    apply ∧ᵢ
    { assume h; refine ∨ᵢ₂ (∧ᵢ hnP h) }
    { assume h;
      refine ∨ₑ h _ _
      { assume h1; refine ⊥ₑ (hnP (∧ₑ₁ h1)) }
      { assume h2; refine ∧ₑ₂ h2 } } }
end;

opaque symbol if_type (P : Prop) (a A b : τ ι) :
  (π P → π (a ∈ A)) → (π (¬ P) → π (b ∈ A)) → π (If P a b ∈ A) ≔
begin
  assume P a A b ha hb;
  refine ∨ₑ (em P) _ _
  { assume hP; rewrite if_P P a b hP; refine ha hP }
  { assume hnP; rewrite if_not_P P a b hnP; refine hb hnP }
end;

// Splitting IFs in the assumptions
opaque symbol split_if_asm (P : τ ι → Prop) (Q : Prop) (x y : τ ι) :
  π (P (If Q x y) ⇔ ¬ ((Q ∧ ¬ (P x)) ∨ (¬ Q ∧ ¬ (P y)))) ≔
begin
  assume P Q x y;
  refine ∨ₑ (em Q) _ _
  { assume hQ;
    rewrite if_P Q x y hQ;
    apply ∧ᵢ
    { assume hPx hd;
      refine ∨ₑ hd _ _
      { assume h; refine ∧ₑ₂ h hPx }
      { assume h; refine ∧ₑ₁ h hQ } }
    { assume hn;
      refine ∨ₑ (em (P x)) _ _
      { assume hPx; refine hPx }
      { assume hnPx; refine ⊥ₑ (hn (∨ᵢ₁ (∧ᵢ hQ hnPx))) } } }
  { assume hnQ;
    rewrite if_not_P Q x y hnQ;
    apply ∧ᵢ
    { assume hPy hd;
      refine ∨ₑ hd _ _
      { assume h; refine hnQ (∧ₑ₁ h) }
      { assume h; refine ∧ₑ₂ h hPy } }
    { assume hn;
      refine ∨ₑ (em (P y)) _ _
      { assume hPy; refine hPy }
      { assume hnPy; refine ⊥ₑ (hn (∨ᵢ₂ (∧ᵢ hnQ hnPy))) } } }
end;

// ===========================================================================
// Consequences of Foundation
// ===========================================================================

// Port companion of mem_asym: membership is asymmetric (via foundation on
// the doubleton {a,b}, as in Isabelle's proof).
opaque symbol mem_asymD (A B : τ ι) : π (A ∈ B) → π (B ∉ A) ≔
begin
  assume A B hAB hBA;
  have hfound : π (Upair A B = empty ∨ Bex (Upair A B) (λ x, Ball x (λ y, y ∉ Upair A B)))
    { refine foundation (Upair A B) };
  refine ∨ₑ hfound _ _
  { // Upair A B = empty contradicts A ∈ Upair A B
    assume heq;
    refine not_mem_empty A _;
    rewrite left heq;
    refine UpairI1 A B }
  { // a ∈-minimal x ∈ {A,B}: x = A meets B, x = B meets A
    assume hbex;
    refine ∃ₑ hbex _;
    assume x hx;
    have hxup : π (x ∈ Upair A B) { refine ∧ₑ₁ hx };
    have hball : π (Ball x (λ y, y ∉ Upair A B)) { refine ∧ₑ₂ hx };
    have hdisj : π (x = A ∨ x = B) { refine UpairD x A B hxup };
    refine ∨ₑ hdisj _ _
    { assume hxA;
      have hBxin : π (B ∈ x) { refine ind_eq hxA (λ z, B ∈ z) hBA };
      refine hball B hBxin (UpairI2 A B) }
    { assume hxB;
      have hAxin : π (A ∈ x) { refine ind_eq hxB (λ z, A ∈ z) hAB };
      refine hball A hAxin (UpairI1 A B) } }
end;

// was called mem_anti_sym
opaque symbol mem_asym (a b : τ ι) (P : Prop) :
  π (a ∈ b) → (π (¬ P) → π (b ∈ a)) → π P ≔
begin
  assume a b P hab h;
  refine ∨ₑ (em P) _ _
  { assume hP; refine hP }
  { assume hnP; refine ⊥ₑ (mem_asymD a b hab (h hnP)) }
end;

// was called mem_anti_refl
opaque symbol mem_irrefl (a : τ ι) (P : Prop) : π (a ∈ a) → π P ≔
begin
  assume a P h;
  refine mem_asym a a P h _;
  assume hn; refine h
end;

opaque symbol mem_not_refl (a : τ ι) : π (a ∉ a) ≔
begin
  assume a h;
  refine mem_irrefl a ⊥ h
end;

// Good for proving inequalities by rewriting
opaque symbol mem_imp_not_eq (a A : τ ι) : π (a ∈ A) → π (a ≠ A) ≔
begin
  assume a A h heq;
  refine mem_irrefl a ⊥ (ind_eq heq (λ z, a ∈ z) h)
end;

opaque symbol eq_imp_not_mem (a A : τ ι) : π (a = A) → π (a ∉ A) ≔
begin
  assume a A heq h;
  refine mem_imp_not_eq a A h heq
end;

// ===========================================================================
// Rules for Successor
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

opaque symbol succE (i j : τ ι) (P : Prop) :
  π (i ∈ succ j) → (π (i = j) → π P) → (π (i ∈ j) → π P) → π P ≔
begin
  assume i j P h h1 h2;
  refine ∨ₑ (∧ₑ₁ (succ_iff i j) h) h1 h2
end;

// Classical introduction rule
opaque symbol succCI (i j : τ ι) :
  (π (i ∉ j) → π (i = j)) → π (i ∈ succ j) ≔
begin
  assume i j h;
  refine ∨ₑ (em (i ∈ j)) _ _
  { assume hj; refine succI2 i j hj }
  { assume hnj; refine ∧ₑ₂ (succ_iff i j) (∨ᵢ₁ (h hnj)) }
end;

opaque symbol succ_not_0 (n : τ ι) : π (succ n ≠ empty) ≔
begin
  assume n h;
  refine not_mem_empty n _;
  rewrite left h;
  refine succI1 n
end;

// lemmas succ_neq_0 = succ_not_0 [THEN notE, elim!]
opaque symbol succ_neq_0 (n : τ ι) (R : Prop) :
  π (succ n = empty) → π R ≔
begin
  assume n R h;
  refine ⊥ₑ (succ_not_0 n h)
end;

// lemmas succ_subsetD = succI1 [THEN [2] subsetD]:  succ(c) ⊆ B ⟹ c ∈ B
opaque symbol succ_subsetD (i B : τ ι) : π (succ i ⊆ B) → π (i ∈ B) ≔
begin
  assume i B h;
  refine h i (succI1 i)
end;

// lemmas succ_neq_self = succI1 [THEN mem_imp_not_eq, THEN not_sym]
opaque symbol succ_neq_self (b : τ ι) : π (succ b ≠ b) ≔
begin
  assume b heq;
  refine mem_imp_not_eq b (succ b) (succI1 b) (eq_sym heq)
end;

opaque symbol succ_inject_iff (m n : τ ι) : π (succ m = succ n ⇔ m = n) ≔
begin
  assume m n;
  apply ∧ᵢ
  { assume heq;
    have hm : π (m ∈ succ n) { rewrite left heq; refine succI1 m };
    have hn : π (n ∈ succ m) { rewrite heq; refine succI1 n };
    refine succE m n (m = n) hm (λ h, h) _;
    assume hmn;
    refine succE n m (m = n) hn (λ h, eq_sym h) _;
    assume hnm;
    refine ⊥ₑ (mem_asymD m n hmn hnm) }
  { assume h; rewrite h; reflexivity }
end;

// ===========================================================================
// Miniscoping of the Bounded Universal Quantifier
// ===========================================================================

// (ball_simps1 / ball_simps2 are multi-equation simp bundles.)

opaque symbol ball_simps3 (A : τ ι) (Q P : τ ι → Prop) :
  π (Ball (Collect A Q) P ⇔ Ball A (λ x, Q x ⇒ P x)) ≔
begin
  assume A Q P;
  apply ∧ᵢ
  { assume h x hx hQ; refine h x (CollectI x A Q hx hQ) }
  { assume h x hx;
    refine h x (CollectD1 x A Q hx) (CollectD2 x A Q hx) }
end;

opaque symbol ball_conj_distrib (A : τ ι) (P Q : τ ι → Prop) :
  π (Ball A (λ x, P x ∧ Q x) ⇔ (Ball A P ∧ Ball A Q)) ≔
begin
  assume A P Q;
  apply ∧ᵢ
  { assume h;
    apply ∧ᵢ
    { assume x hx; refine ∧ₑ₁ (h x hx) }
    { assume x hx; refine ∧ₑ₂ (h x hx) } }
  { assume h x hx; refine ∧ᵢ (∧ₑ₁ h x hx) (∧ₑ₂ h x hx) }
end;

// ===========================================================================
// Miniscoping of the Bounded Existential Quantifier
// ===========================================================================

// (bex_simps1 / bex_simps2 are multi-equation simp bundles.)

opaque symbol bex_simps3 (A : τ ι) (Q P : τ ι → Prop) :
  π (Bex (Collect A Q) P ⇔ Bex A (λ x, Q x ∧ P x)) ≔
begin
  assume A Q P;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (CollectD1 x A Q (∧ₑ₁ hx))
                    (∧ᵢ (CollectD2 x A Q (∧ₑ₁ hx)) (∧ₑ₂ hx))) }
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (CollectI x A Q (∧ₑ₁ hx) (∧ₑ₁ (∧ₑ₂ hx)))
                    (∧ₑ₂ (∧ₑ₂ hx))) }
end;

opaque symbol bex_disj_distrib (A : τ ι) (P Q : τ ι → Prop) :
  π (Bex A (λ x, P x ∨ Q x) ⇔ (Bex A P ∨ Bex A Q)) ≔
begin
  assume A P Q;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ∨ₑ (∧ₑ₂ hx) _ _
    { assume hP; refine ∨ᵢ₁ (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) hP)) }
    { assume hQ; refine ∨ᵢ₂ (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) hQ)) } }
  { assume h;
    refine ∨ₑ h _ _
    { assume hP;
      refine ∃ₑ hP _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∨ᵢ₁ (∧ₑ₂ hx))) }
    { assume hQ;
      refine ∃ₑ hQ _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∨ᵢ₂ (∧ₑ₂ hx))) } }
end;

// One-point rules for bounded quantifiers

opaque symbol bex_triv_one_point1 (A a : τ ι) :
  π (Bex A (λ x, x = a) ⇔ a ∈ A) ≔
begin
  assume A a;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ind_eq (eq_sym (∧ₑ₂ hx)) (λ z, z ∈ A) (∧ₑ₁ hx) }
  { assume h; refine ∃ᵢ a (∧ᵢ h (eq_refl a)) }
end;

opaque symbol bex_triv_one_point2 (A a : τ ι) :
  π (Bex A (λ x, a = x) ⇔ a ∈ A) ≔
begin
  assume A a;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ind_eq (∧ₑ₂ hx) (λ z, z ∈ A) (∧ₑ₁ hx) }
  { assume h; refine ∃ᵢ a (∧ᵢ h (eq_refl a)) }
end;

opaque symbol bex_one_point1 (A a : τ ι) (P : τ ι → Prop) :
  π (Bex A (λ x, x = a ∧ P x) ⇔ (a ∈ A ∧ P a)) ≔
begin
  assume A a P;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    have hxa : π (x = a) { refine ∧ₑ₁ (∧ₑ₂ hx) };
    refine ∧ᵢ (ind_eq (eq_sym hxa) (λ z, z ∈ A) (∧ₑ₁ hx))
              (ind_eq (eq_sym hxa) P (∧ₑ₂ (∧ₑ₂ hx))) }
  { assume h; refine ∃ᵢ a (∧ᵢ (∧ₑ₁ h) (∧ᵢ (eq_refl a) (∧ₑ₂ h))) }
end;

opaque symbol bex_one_point2 (A a : τ ι) (P : τ ι → Prop) :
  π (Bex A (λ x, a = x ∧ P x) ⇔ (a ∈ A ∧ P a)) ≔
begin
  assume A a P;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume x hx;
    have hax : π (a = x) { refine ∧ₑ₁ (∧ₑ₂ hx) };
    refine ∧ᵢ (ind_eq hax (λ z, z ∈ A) (∧ₑ₁ hx))
              (ind_eq hax P (∧ₑ₂ (∧ₑ₂ hx))) }
  { assume h; refine ∃ᵢ a (∧ᵢ (∧ₑ₁ h) (∧ᵢ (eq_refl a) (∧ₑ₂ h))) }
end;

opaque symbol ball_one_point1 (A a : τ ι) (P : τ ι → Prop) :
  π (Ball A (λ x, x = a ⇒ P x) ⇔ (a ∈ A ⇒ P a)) ≔
begin
  assume A a P;
  apply ∧ᵢ
  { assume h ha; refine h a ha (eq_refl a) }
  { assume h x hx hxa;
    refine ind_eq hxa P (h (ind_eq (eq_sym hxa) (λ z, z ∈ A) hx)) }
end;

opaque symbol ball_one_point2 (A a : τ ι) (P : τ ι → Prop) :
  π (Ball A (λ x, a = x ⇒ P x) ⇔ (a ∈ A ⇒ P a)) ≔
begin
  assume A a P;
  apply ∧ᵢ
  { assume h ha; refine h a ha (eq_refl a) }
  { assume h x hx hax;
    refine ind_eq (eq_sym hax) P (h (ind_eq hax (λ z, z ∈ A) hx)) }
end;

// ===========================================================================
// Miniscoping of Unions
// ===========================================================================

// (UN_simps1 / UN_simps2 / UN_extend_simps1 / UN_extend_simps2 are
// multi-equation simp bundles.)

// (⋃x∈A. ⋃z∈B(x). C(z)) = (⋃z∈(⋃x∈A. B(x)). C(z))
opaque symbol UN_UN_extend (A : τ ι) (B C : τ ι → τ ι) :
  π (Union (RepFun A (λ x, Union (RepFun (B x) C)))
     = Union (RepFun (Union (RepFun A B)) C)) ≔
begin
  assume A B C;
  refine equality_iffI _ _ _;
  assume w;
  apply ∧ᵢ
  { assume hw;
    refine UN_E w A (λ x, Union (RepFun (B x) C)) _ hw _;
    assume x hx hwx;
    refine UN_E w (B x) C _ hwx _;
    assume z hz hwz;
    refine UN_I z w (Union (RepFun A B)) C _ hwz;
    refine UN_I x z A B hx hz }
  { assume hw;
    refine UN_E w (Union (RepFun A B)) C _ hw _;
    assume z hz hwz;
    refine UN_E z A B _ hz _;
    assume x hx hzx;
    refine UN_I x w A (λ x, Union (RepFun (B x) C)) hx _;
    refine UN_I z w (B x) C hzx hwz }
end;

// ===========================================================================
// Collect_subset: {x ∈ A | P x} ⊆ A   (equalities.thy; needed early)
// ===========================================================================
opaque symbol Collect_subset (A : τ ι) (P : τ ι → Prop) :
  π (Collect A P ⊆ A) ≔
begin
  assume A P x hx;
  refine CollectD1 x A P hx
end;
