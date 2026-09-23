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

// ball_simps1 (nine parts, as one conjunction in Isabelle's order):
//   (∀x∈A. P(x) ∧ Q) ⟷ (∀x∈A. P(x)) ∧ (A=0 | Q)
//   (∀x∈A. P(x) | Q) ⟷ ((∀x∈A. P(x)) | Q)
//   (∀x∈A. P(x) ⟶ Q) ⟷ ((∃x∈A. P(x)) ⟶ Q)
//   (¬(∀x∈A. P(x))) ⟷ (∃x∈A. ¬P(x))
//   (∀x∈0. P(x)) ⟷ True
//   (∀x∈succ(i). P(x)) ⟷ P(i) ∧ (∀x∈i. P(x))
//   (∀x∈cons(a,B). P(x)) ⟷ P(a) ∧ (∀x∈B. P(x))
//   (∀x∈RepFun(A,f). P(x)) ⟷ (∀y∈A. P(f(y)))
//   (∀x∈⋃(A). P(x)) ⟷ (∀y∈A. ∀x∈y. P(x))
opaque symbol ball_simps1 (A : τ ι) (P : τ ι → Prop) (Q : Prop) (i a B : τ ι)
  (f : τ ι → τ ι) :
  π ((Ball A (λ x, P x ∧ Q) ⇔ (Ball A (λ x, P x) ∧ (A = empty ∨ Q))) ∧
     ((Ball A (λ x, P x ∨ Q) ⇔ (Ball A (λ x, P x) ∨ Q)) ∧
     ((Ball A (λ x, P x ⇒ Q) ⇔ (Bex A (λ x, P x) ⇒ Q)) ∧
     ((¬ (Ball A (λ x, P x)) ⇔ Bex A (λ x, ¬ (P x))) ∧
     ((Ball empty (λ x, P x) ⇔ ⊤) ∧
     ((Ball (succ i) (λ x, P x) ⇔ (P i ∧ Ball i (λ x, P x))) ∧
     ((Ball (cons a B) (λ x, P x) ⇔ (P a ∧ Ball B (λ x, P x))) ∧
     ((Ball (RepFun A f) (λ x, P x) ⇔ Ball A (λ y, P (f y))) ∧
      (Ball (Union A) (λ x, P x) ⇔ Ball A (λ y, Ball y (λ x, P x))))))))))) ≔
begin
  assume A P Q i a B f;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _)))))))
  { refine ∧ᵢ _ _
    { assume h;
      refine ∧ᵢ _ _
      { assume x hx; refine ∧ₑ₁ (h x hx) }
      { refine ∨ₑ (em Q) _ _
        { assume hQ; refine ∨ᵢ₂ hQ }
        { assume hnQ; refine ∨ᵢ₁ (equals0I A _);
          assume x hx; refine hnQ (∧ₑ₂ (h x hx)) } } }
    { assume h x hx;
      refine ∧ᵢ (∧ₑ₁ h x hx) _;
      refine ∨ₑ (∧ₑ₂ h) _ _
      { assume hA; refine ⊥ₑ (equals0D A x hA hx) }
      { assume hQ; refine hQ } } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∨ₑ (em Q) _ _
      { assume hQ; refine ∨ᵢ₂ hQ }
      { assume hnQ; refine ∨ᵢ₁ _; assume x hx;
        refine ∨ₑ (h x hx) _ _
        { assume hP; refine hP }
        { assume hQ; refine ⊥ₑ (hnQ hQ) } } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hP x hx; refine ∨ᵢ₁ (hP x hx) }
      { assume hQ x hx; refine ∨ᵢ₂ hQ } } }
  { refine ∧ᵢ _ _
    { assume h hex;
      refine ∃ₑ hex _; assume x hx;
      refine h x (∧ₑ₁ hx) (∧ₑ₂ hx) }
    { assume h x hx hP; refine h (∃ᵢ x (∧ᵢ hx hP)) } }
  { refine ∧ᵢ _ _
    { assume hn;
      refine ∨ₑ (em (Bex A (λ x, ¬ (P x)))) _ _
      { assume hex; refine hex }
      { assume hno;
        refine ⊥ₑ (hn _);
        assume x hx;
        refine ∨ₑ (em (P x)) _ _
        { assume hP; refine hP }
        { assume hnP; refine ⊥ₑ (hno (∃ᵢ x (∧ᵢ hx hnP))) } } }
    { assume hex hall;
      refine ∃ₑ hex _; assume x hx;
      refine (∧ₑ₂ hx) (hall x (∧ₑ₁ hx)) } }
  { refine ∧ᵢ _ _
    { assume h; refine ⊤ᵢ }
    { assume h x hx; refine ⊥ₑ (not_mem_empty x hx) } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∧ᵢ (h i (succI1 i)) _;
      assume x hx; refine h x (succI2 x i hx) }
    { assume h x hx;
      refine succE x i (P x) hx _ _
      { assume hxi; rewrite hxi; refine ∧ₑ₁ h }
      { assume hxi; refine ∧ₑ₂ h x hxi } } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∧ᵢ (h a (consI1 a B)) _;
      assume x hx; refine h x (consI2 x a B hx) }
    { assume h x hx;
      refine consE x a B (P x) hx _ _
      { assume hxa; rewrite hxa; refine ∧ₑ₁ h }
      { assume hxB; refine ∧ₑ₂ h x hxB } } }
  { refine ∧ᵢ _ _
    { assume h y hy; refine h (f y) (RepFunI y A f hy) }
    { assume h x hx;
      refine RepFunE x A f (P x) hx _;
      assume y hy hxy; rewrite hxy; refine h y hy } }
  { refine ∧ᵢ _ _
    { assume h y hy x hx; refine h x (UnionI x y A hx hy) }
    { assume h x hx;
      refine ∃ₑ (UnionE_bex x A hx) _; assume y hy;
      refine h y (∧ₑ₁ hy) x (∧ₑ₂ hy) } }
end;

// ball_simps2 (three parts, as one conjunction in Isabelle's order):
//   (∀x∈A. P ∧ Q(x)) ⟷ (A=0 | P) ∧ (∀x∈A. Q(x))
//   (∀x∈A. P | Q(x)) ⟷ (P | (∀x∈A. Q(x)))
//   (∀x∈A. P ⟶ Q(x)) ⟷ (P ⟶ (∀x∈A. Q(x)))
opaque symbol ball_simps2 (A : τ ι) (P : Prop) (Q : τ ι → Prop) :
  π ((Ball A (λ x, P ∧ Q x) ⇔ ((A = empty ∨ P) ∧ Ball A (λ x, Q x))) ∧
     ((Ball A (λ x, P ∨ Q x) ⇔ (P ∨ Ball A (λ x, Q x))) ∧
      (Ball A (λ x, P ⇒ Q x) ⇔ (P ⇒ Ball A (λ x, Q x))))) ≔
begin
  assume A P Q;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine ∧ᵢ _ _
    { assume h;
      refine ∧ᵢ _ _
      { refine ∨ₑ (em P) _ _
        { assume hP; refine ∨ᵢ₂ hP }
        { assume hnP; refine ∨ᵢ₁ (equals0I A _);
          assume x hx; refine hnP (∧ₑ₁ (h x hx)) } }
      { assume x hx; refine ∧ₑ₂ (h x hx) } }
    { assume h x hx;
      refine ∧ᵢ _ (∧ₑ₂ h x hx);
      refine ∨ₑ (∧ₑ₁ h) _ _
      { assume hA; refine ⊥ₑ (equals0D A x hA hx) }
      { assume hP; refine hP } } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∨ₑ (em P) _ _
      { assume hP; refine ∨ᵢ₁ hP }
      { assume hnP; refine ∨ᵢ₂ _; assume x hx;
        refine ∨ₑ (h x hx) _ _
        { assume hP; refine ⊥ₑ (hnP hP) }
        { assume hQ; refine hQ } } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hP x hx; refine ∨ᵢ₁ hP }
      { assume hQ x hx; refine ∨ᵢ₂ (hQ x hx) } } }
  { refine ∧ᵢ _ _
    { assume h hP x hx; refine h x hx hP }
    { assume h x hx hP; refine h hP x hx } }
end;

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

// bex_simps1 (nine parts, as one conjunction in Isabelle's order):
//   (∃x∈A. P(x) ∧ Q) ⟷ ((∃x∈A. P(x)) ∧ Q)
//   (∃x∈A. P(x) | Q) ⟷ (∃x∈A. P(x)) | (A≠0 ∧ Q)
//   (∃x∈A. P(x) ⟶ Q) ⟷ ((∀x∈A. P(x)) ⟶ (A≠0 ∧ Q))
//   (∃x∈0. P(x)) ⟷ False
//   (∃x∈succ(i). P(x)) ⟷ P(i) | (∃x∈i. P(x))
//   (∃x∈cons(a,B). P(x)) ⟷ P(a) | (∃x∈B. P(x))
//   (∃x∈RepFun(A,f). P(x)) ⟷ (∃y∈A. P(f(y)))
//   (∃x∈⋃(A). P(x)) ⟷ (∃y∈A. ∃x∈y. P(x))
//   (¬(∃x∈A. P(x))) ⟷ (∀x∈A. ¬P(x))
opaque symbol bex_simps1 (A : τ ι) (P : τ ι → Prop) (Q : Prop) (i a B : τ ι)
  (f : τ ι → τ ι) :
  π ((Bex A (λ x, P x ∧ Q) ⇔ (Bex A (λ x, P x) ∧ Q)) ∧
     ((Bex A (λ x, P x ∨ Q) ⇔ (Bex A (λ x, P x) ∨ (A ≠ empty ∧ Q))) ∧
     ((Bex A (λ x, P x ⇒ Q) ⇔ (Ball A (λ x, P x) ⇒ (A ≠ empty ∧ Q))) ∧
     ((Bex empty (λ x, P x) ⇔ ⊥) ∧
     ((Bex (succ i) (λ x, P x) ⇔ (P i ∨ Bex i (λ x, P x))) ∧
     ((Bex (cons a B) (λ x, P x) ⇔ (P a ∨ Bex B (λ x, P x))) ∧
     ((Bex (RepFun A f) (λ x, P x) ⇔ Bex A (λ y, P (f y))) ∧
     ((Bex (Union A) (λ x, P x) ⇔ Bex A (λ y, Bex y (λ x, P x))) ∧
      (¬ (Bex A (λ x, P x)) ⇔ Ball A (λ x, ¬ (P x))))))))))) ≔
begin
  assume A P Q i a B f;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _)))))))
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine ∧ᵢ (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ₑ₁ (∧ₑ₂ hx)))) (∧ₑ₂ (∧ₑ₂ hx)) }
    { assume h;
      refine ∃ₑ (∧ₑ₁ h) _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ᵢ (∧ₑ₂ hx) (∧ₑ₂ h))) } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine ∨ₑ (∧ₑ₂ hx) _ _
      { assume hP; refine ∨ᵢ₁ (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) hP)) }
      { assume hQ; refine ∨ᵢ₂ (∧ᵢ (not_emptyI x A (∧ₑ₁ hx)) hQ) } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hex;
        refine ∃ₑ hex _; assume x hx;
        refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∨ᵢ₁ (∧ₑ₂ hx))) }
      { assume hAQ;
        refine not_emptyE A _ (∧ₑ₁ hAQ) _; assume x hx;
        refine ∃ᵢ x (∧ᵢ hx (∨ᵢ₂ (∧ₑ₂ hAQ))) } } }
  { refine ∧ᵢ _ _
    { assume h hall;
      refine ∃ₑ h _; assume x hx;
      refine ∧ᵢ (not_emptyI x A (∧ₑ₁ hx)) ((∧ₑ₂ hx) (hall x (∧ₑ₁ hx))) }
    { assume h;
      refine ∨ₑ (em (Ball A (λ x, P x))) _ _
      { assume hall;
        have hAQ : π (A ≠ empty ∧ Q) { refine h hall };
        refine not_emptyE A _ (∧ₑ₁ hAQ) _; assume x hx;
        refine ∃ᵢ x (∧ᵢ hx _);
        assume hP; refine ∧ₑ₂ hAQ }
      { assume hnall;
        refine ∨ₑ (em (Bex A (λ x, ¬ (P x)))) _ _
        { assume hex;
          refine ∃ₑ hex _; assume x hx;
          refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) _);
          assume hP; refine ⊥ₑ ((∧ₑ₂ hx) hP) }
        { assume hno;
          refine ⊥ₑ (hnall _);
          assume x hx;
          refine ∨ₑ (em (P x)) _ _
          { assume hP; refine hP }
          { assume hnP; refine ⊥ₑ (hno (∃ᵢ x (∧ᵢ hx hnP))) } } } } }
  { refine ∧ᵢ _ _
    { assume h; refine ∃ₑ h _; assume x hx; refine not_mem_empty x (∧ₑ₁ hx) }
    { assume h; refine ⊥ₑ h } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine succE x i _ (∧ₑ₁ hx) _ _
      { assume hxi; refine ∨ᵢ₁ _; rewrite left hxi; refine ∧ₑ₂ hx }
      { assume hxi; refine ∨ᵢ₂ (∃ᵢ x (∧ᵢ hxi (∧ₑ₂ hx))) } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hP; refine ∃ᵢ i (∧ᵢ (succI1 i) hP) }
      { assume hex;
        refine ∃ₑ hex _; assume x hx;
        refine ∃ᵢ x (∧ᵢ (succI2 x i (∧ₑ₁ hx)) (∧ₑ₂ hx)) } } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine consE x a B _ (∧ₑ₁ hx) _ _
      { assume hxa; refine ∨ᵢ₁ _; rewrite left hxa; refine ∧ₑ₂ hx }
      { assume hxB; refine ∨ᵢ₂ (∃ᵢ x (∧ᵢ hxB (∧ₑ₂ hx))) } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hP; refine ∃ᵢ a (∧ᵢ (consI1 a B) hP) }
      { assume hex;
        refine ∃ₑ hex _; assume x hx;
        refine ∃ᵢ x (∧ᵢ (consI2 x a B (∧ₑ₁ hx)) (∧ₑ₂ hx)) } } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine RepFunE x A f _ (∧ₑ₁ hx) _;
      assume y hy hxy;
      refine ∃ᵢ y (∧ᵢ hy _);
      rewrite left hxy; refine ∧ₑ₂ hx }
    { assume h;
      refine ∃ₑ h _; assume y hy;
      refine ∃ᵢ (f y) (∧ᵢ (RepFunI y A f (∧ₑ₁ hy)) (∧ₑ₂ hy)) } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine ∃ₑ (UnionE_bex x A (∧ₑ₁ hx)) _; assume y hy;
      refine ∃ᵢ y (∧ᵢ (∧ₑ₁ hy) (∃ᵢ x (∧ᵢ (∧ₑ₂ hy) (∧ₑ₂ hx)))) }
    { assume h;
      refine ∃ₑ h _; assume y hy;
      refine ∃ₑ (∧ₑ₂ hy) _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (UnionI x y A (∧ₑ₁ hx) (∧ₑ₁ hy)) (∧ₑ₂ hx)) } }
  { refine ∧ᵢ _ _
    { assume hn x hx hP; refine hn (∃ᵢ x (∧ᵢ hx hP)) }
    { assume h hex;
      refine ∃ₑ hex _; assume x hx;
      refine h x (∧ₑ₁ hx) (∧ₑ₂ hx) } }
end;

// bex_simps2 (three parts, as one conjunction in Isabelle's order):
//   (∃x∈A. P ∧ Q(x)) ⟷ (P ∧ (∃x∈A. Q(x)))
//   (∃x∈A. P | Q(x)) ⟷ (A≠0 ∧ P) | (∃x∈A. Q(x))
//   (∃x∈A. P ⟶ Q(x)) ⟷ ((A=0 | P) ⟶ (∃x∈A. Q(x)))
opaque symbol bex_simps2 (A : τ ι) (P : Prop) (Q : τ ι → Prop) :
  π ((Bex A (λ x, P ∧ Q x) ⇔ (P ∧ Bex A (λ x, Q x))) ∧
     ((Bex A (λ x, P ∨ Q x) ⇔ ((A ≠ empty ∧ P) ∨ Bex A (λ x, Q x))) ∧
      (Bex A (λ x, P ⇒ Q x) ⇔ ((A = empty ∨ P) ⇒ Bex A (λ x, Q x))))) ≔
begin
  assume A P Q;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine ∧ᵢ (∧ₑ₁ (∧ₑ₂ hx)) (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ₑ₂ (∧ₑ₂ hx)))) }
    { assume h;
      refine ∃ₑ (∧ₑ₂ h) _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∧ᵢ (∧ₑ₁ h) (∧ₑ₂ hx))) } }
  { refine ∧ᵢ _ _
    { assume h;
      refine ∃ₑ h _; assume x hx;
      refine ∨ₑ (∧ₑ₂ hx) _ _
      { assume hP; refine ∨ᵢ₁ (∧ᵢ (not_emptyI x A (∧ₑ₁ hx)) hP) }
      { assume hQ; refine ∨ᵢ₂ (∃ᵢ x (∧ᵢ (∧ₑ₁ hx) hQ)) } }
    { assume h;
      refine ∨ₑ h _ _
      { assume hAP;
        refine not_emptyE A _ (∧ₑ₁ hAP) _; assume x hx;
        refine ∃ᵢ x (∧ᵢ hx (∨ᵢ₁ (∧ₑ₂ hAP))) }
      { assume hex;
        refine ∃ₑ hex _; assume x hx;
        refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) (∨ᵢ₂ (∧ₑ₂ hx))) } } }
  { refine ∧ᵢ _ _
    { assume h hAP;
      refine ∃ₑ h _; assume x hx;
      refine ∨ₑ hAP _ _
      { assume hA; refine ⊥ₑ (equals0D A x hA (∧ₑ₁ hx)) }
      { assume hP; refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) ((∧ₑ₂ hx) hP)) } }
    { assume h;
      refine ∨ₑ (em (A = empty ∨ P)) _ _
      { assume hAP;
        refine ∃ₑ (h hAP) _; assume x hx;
        refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) _);
        assume hP; refine ∧ₑ₂ hx }
      { assume hno;
        refine not_emptyE A _ _ _
        { assume hA; refine hno (∨ᵢ₁ hA) }
        { assume x hx;
          refine ∃ᵢ x (∧ᵢ hx _);
          assume hP; refine ⊥ₑ (hno (∨ᵢ₂ hP)) } } } }
end;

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
// Miniscoping of the Replacement Operator
// ===========================================================================

// Port helper: an equation whose right side is `if Q then a else b`, by
// cases on Q.
private opaque symbol if_eq_h (Q : Prop) (L a b : τ ι) :
  (π Q → π (L = a)) → (π (¬ Q) → π (L = b)) → π (L = If Q a b) ≔
begin
  assume Q L a b h1 h2;
  refine ∨ₑ (em Q) _ _
  { assume hQ; rewrite if_P Q a b hQ; refine h1 hQ }
  { assume hnQ; rewrite if_not_P Q a b hnQ; refine h2 hnQ }
end;

// Rep_simps (six parts, as one conjunction in Isabelle's order; they cover
// both Replace and Collect):
//   {x. y∈0, R(x,y)} = 0
//   {x∈0. P(x)} = 0
//   {x∈A. Q} = (if Q then A else 0)
//   RepFun(0,f) = 0
//   RepFun(succ(i),f) = cons(f(i), RepFun(i,f))
//   RepFun(cons(a,B),f) = cons(f(a), RepFun(B,f))
opaque symbol Rep_simps (R : τ ι → τ ι → Prop) (P : τ ι → Prop) (A : τ ι)
  (Q : Prop) (f : τ ι → τ ι) (i a B : τ ι) :
  π ((Replace empty (λ y x, R x y) = empty) ∧
     ((Collect empty (λ x, P x) = empty) ∧
     ((Collect A (λ x, Q) = If Q A empty) ∧
     ((RepFun empty f = empty) ∧
     ((RepFun (succ i) f = cons (f i) (RepFun i f)) ∧
      (RepFun (cons a B) f = cons (f a) (RepFun B f))))))) ≔
begin
  assume R P A Q f i a B;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _))))
  { refine equals0I _ _; assume z hz;
    refine ReplaceE2 z empty (λ y x, R x y) ⊥ hz _;
    assume y hy hR; refine not_mem_empty y hy }
  { refine equals0I _ _; assume z hz;
    refine not_mem_empty z (CollectD1 z empty (λ x, P x) hz) }
  { refine if_eq_h Q _ A empty _ _
    { assume hQ;
      refine equality_iffI _ _ _; assume z;
      refine ∧ᵢ _ _
      { assume hz; refine CollectD1 z A (λ x, Q) hz }
      { assume hz; refine CollectI z A (λ x, Q) hz hQ } }
    { assume hnQ;
      refine equals0I _ _; assume z hz;
      refine hnQ (CollectD2 z A (λ x, Q) hz) } }
  { refine equals0I _ _; assume z hz;
    refine RepFunE z empty f ⊥ hz _;
    assume x hx hzx; refine not_mem_empty x hx }
  { refine equality_iffI _ _ _; assume z;
    refine ∧ᵢ _ _
    { assume hz;
      refine RepFunE z (succ i) f _ hz _;
      assume x hx hzx; rewrite hzx;
      refine succE x i _ hx _ _
      { assume hxi; rewrite hxi; refine consI1 (f i) (RepFun i f) }
      { assume hxi;
        refine consI2 (f x) (f i) (RepFun i f) (RepFunI x i f hxi) } }
    { assume hz;
      refine consE z (f i) (RepFun i f) _ hz _ _
      { assume hzi; rewrite hzi; refine RepFunI i (succ i) f (succI1 i) }
      { assume hzR;
        refine RepFunE z i f _ hzR _;
        assume x hx hzx; rewrite hzx;
        refine RepFunI x (succ i) f (succI2 x i hx) } } }
  { refine equality_iffI _ _ _; assume z;
    refine ∧ᵢ _ _
    { assume hz;
      refine RepFunE z (cons a B) f _ hz _;
      assume x hx hzx; rewrite hzx;
      refine consE x a B _ hx _ _
      { assume hxa; rewrite hxa; refine consI1 (f a) (RepFun B f) }
      { assume hxB;
        refine consI2 (f x) (f a) (RepFun B f) (RepFunI x B f hxB) } }
    { assume hz;
      refine consE z (f a) (RepFun B f) _ hz _ _
      { assume hza; rewrite hza; refine RepFunI a (cons a B) f (consI1 a B) }
      { assume hzR;
        refine RepFunE z B f _ hzR _;
        assume x hx hzx; rewrite hzx;
        refine RepFunI x (cons a B) f (consI2 x a B hx) } } }
end;

// ===========================================================================
// Miniscoping of Unions
// ===========================================================================

// Port helpers for the miniscoping equations below.

// Read off the else-branch of an `if` equation when ¬Q.
private opaque symbol if_not_eq_h (Q : Prop) (L a b : τ ι) :
  π (¬ Q) → π (L = If Q a b) → π (L = b) ≔
begin
  assume Q L a b hnQ h;
  rewrite h; refine if_not_P Q a b hnQ
end;

// (⋃x∈C. B(x)) = 0 when C = 0.
private opaque symbol UN_0_h (C : τ ι) (B : τ ι → τ ι) :
  π (C = empty) → π (Union (RepFun C B) = empty) ≔
begin
  assume C B hC;
  refine equals0I _ _; assume y hy;
  refine UN_E y C B ⊥ hy _;
  assume x hx hyx; refine equals0D C x hC hx
end;

// A member of ⋂x∈C. B(x) witnesses C ≠ 0.
private opaque symbol INT_ne_h (y C : τ ι) (B : τ ι → τ ι) :
  π (y ∈ Inter (RepFun C B)) → π (C ≠ empty) ≔
begin
  assume y C B hy; refine ∧ₑ₂ (∧ₑ₁ (INT_iff y C B) hy)
end;

// (⋂x∈C. B(x)) = 0 when C = 0.
private opaque symbol INT_0_h (C : τ ι) (B : τ ι → τ ι) :
  π (C = empty) → π (Inter (RepFun C B) = empty) ≔
begin
  assume C B hC;
  refine equals0I _ _; assume y hy;
  refine INT_ne_h y C B hy hC
end;

// y ∉ (⋂x∈C. B(x)) with C ≠ 0 gives some x∈C with y ∉ B(x).
private opaque symbol not_INT_h (y C : τ ι) (B : τ ι → τ ι) :
  π (C ≠ empty) → π (y ∉ Inter (RepFun C B)) → π (Bex C (λ x, y ∉ B x)) ≔
begin
  assume y C B hC hn;
  refine ∨ₑ (em (Bex C (λ x, y ∉ B x))) _ _
  { assume h; refine h }
  { assume hno;
    refine ⊥ₑ (hn (INT_I y C B _ hC));
    assume x hx;
    refine ∨ₑ (em (y ∈ B x)) _ _
    { assume h; refine h }
    { assume h; refine ⊥ₑ (hno (∃ᵢ x (∧ᵢ hx h))) } }
end;

// 0 ∪ A = A, A ∪ 0 = A, A - 0 = A (misc_simps parts, needed early).
private opaque symbol Un_0_left_h (A : τ ι) : π (Un empty A = A) ≔
begin
  assume A;
  refine equality_iffI _ _ _; assume y;
  refine ∧ᵢ _ _
  { assume hy;
    refine UnE y empty A _ hy _ _
    { assume h; refine ⊥ₑ (not_mem_empty y h) }
    { assume h; refine h } }
  { assume hy; refine UnI2 y empty A hy }
end;

private opaque symbol Un_0_right_h (A : τ ι) : π (Un A empty = A) ≔
begin
  assume A;
  refine equality_iffI _ _ _; assume y;
  refine ∧ᵢ _ _
  { assume hy;
    refine UnE y A empty _ hy _ _
    { assume h; refine h }
    { assume h; refine ⊥ₑ (not_mem_empty y h) } }
  { assume hy; refine UnI1 y A empty hy }
end;

private opaque symbol Diff_0_right_h (A : τ ι) : π (Diff A empty = A) ≔
begin
  assume A;
  refine equality_iffI _ _ _; assume y;
  refine ∧ᵢ _ _
  { assume hy; refine DiffD1 y A empty hy }
  { assume hy; refine DiffI y A empty hy (not_mem_empty y) }
end;

// UN_simps1 (seven parts, as one conjunction in Isabelle's order):
//   (⋃x∈C. cons(a, B(x))) = (if C=0 then 0 else cons(a, ⋃x∈C. B(x)))
//   (⋃x∈C. A(x) ∪ B')   = (if C=0 then 0 else (⋃x∈C. A(x)) ∪ B')
//   (⋃x∈C. A' ∪ B(x))   = (if C=0 then 0 else A' ∪ (⋃x∈C. B(x)))
//   (⋃x∈C. A(x) ∩ B')  = ((⋃x∈C. A(x)) ∩ B')
//   (⋃x∈C. A' ∩ B(x))  = (A' ∩ (⋃x∈C. B(x)))
//   (⋃x∈C. A(x) - B')    = ((⋃x∈C. A(x)) - B')
//   (⋃x∈C. A' - B(x))    = (if C=0 then 0 else A' - (⋂x∈C. B(x)))
opaque symbol UN_simps1 (C a : τ ι) (B A : τ ι → τ ι) (B' A' : τ ι) :
  π ((Union (RepFun C (λ x, cons a (B x)))
        = If (C = empty) empty (cons a (Union (RepFun C (λ x, B x))))) ∧
     ((Union (RepFun C (λ x, Un (A x) B'))
        = If (C = empty) empty (Un (Union (RepFun C (λ x, A x))) B')) ∧
     ((Union (RepFun C (λ x, Un A' (B x)))
        = If (C = empty) empty (Un A' (Union (RepFun C (λ x, B x))))) ∧
     ((Union (RepFun C (λ x, Int (A x) B'))
        = Int (Union (RepFun C (λ x, A x))) B') ∧
     ((Union (RepFun C (λ x, Int A' (B x)))
        = Int A' (Union (RepFun C (λ x, B x)))) ∧
     ((Union (RepFun C (λ x, Diff (A x) B'))
        = Diff (Union (RepFun C (λ x, A x))) B') ∧
      (Union (RepFun C (λ x, Diff A' (B x)))
        = If (C = empty) empty (Diff A' (Inter (RepFun C (λ x, B x))))))))))) ≔
begin
  assume C a B A B' A';
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _)))))
  { refine if_eq_h (C = empty) _ _ _ (UN_0_h C (λ x, cons a (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, cons a (B x)) _ hy _;
      assume x hx hyx;
      refine consE y a (B x) _ hyx _ _
      { assume hya; rewrite hya; refine consI1 a (Union (RepFun C (λ x, B x))) }
      { assume hyB;
        refine consI2 y a (Union (RepFun C (λ x, B x)))
                 (UN_I x y C (λ x, B x) hx hyB) } }
    { assume hy;
      refine consE y a (Union (RepFun C (λ x, B x))) _ hy _ _
      { assume hya;
        refine not_emptyE C _ hC _; assume x hx;
        refine UN_I x y C (λ x, cons a (B x)) hx _;
        rewrite hya; refine consI1 a (B x) }
      { assume hyU;
        refine UN_E y C (λ x, B x) _ hyU _; assume x hx hyx;
        refine UN_I x y C (λ x, cons a (B x)) hx (consI2 y a (B x) hyx) } } }
  { refine if_eq_h (C = empty) _ _ _ (UN_0_h C (λ x, Un (A x) B')) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Un (A x) B') _ hy _;
      assume x hx hyx;
      refine UnE y (A x) B' _ hyx _ _
      { assume hyA;
        refine UnI1 y (Union (RepFun C (λ x, A x))) B'
                 (UN_I x y C (λ x, A x) hx hyA) }
      { assume hyB; refine UnI2 y (Union (RepFun C (λ x, A x))) B' hyB } }
    { assume hy;
      refine UnE y (Union (RepFun C (λ x, A x))) B' _ hy _ _
      { assume hyU;
        refine UN_E y C (λ x, A x) _ hyU _; assume x hx hyx;
        refine UN_I x y C (λ x, Un (A x) B') hx (UnI1 y (A x) B' hyx) }
      { assume hyB;
        refine not_emptyE C _ hC _; assume x hx;
        refine UN_I x y C (λ x, Un (A x) B') hx (UnI2 y (A x) B' hyB) } } }
  { refine if_eq_h (C = empty) _ _ _ (UN_0_h C (λ x, Un A' (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Un A' (B x)) _ hy _;
      assume x hx hyx;
      refine UnE y A' (B x) _ hyx _ _
      { assume hyA; refine UnI1 y A' (Union (RepFun C (λ x, B x))) hyA }
      { assume hyB;
        refine UnI2 y A' (Union (RepFun C (λ x, B x)))
                 (UN_I x y C (λ x, B x) hx hyB) } }
    { assume hy;
      refine UnE y A' (Union (RepFun C (λ x, B x))) _ hy _ _
      { assume hyA;
        refine not_emptyE C _ hC _; assume x hx;
        refine UN_I x y C (λ x, Un A' (B x)) hx (UnI1 y A' (B x) hyA) }
      { assume hyU;
        refine UN_E y C (λ x, B x) _ hyU _; assume x hx hyx;
        refine UN_I x y C (λ x, Un A' (B x)) hx (UnI2 y A' (B x) hyx) } } }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Int (A x) B') _ hy _;
      assume x hx hyx;
      refine IntE y (A x) B' _ hyx _;
      assume hyA hyB;
      refine IntI y (Union (RepFun C (λ x, A x))) B'
               (UN_I x y C (λ x, A x) hx hyA) hyB }
    { assume hy;
      refine IntE y (Union (RepFun C (λ x, A x))) B' _ hy _;
      assume hyU hyB;
      refine UN_E y C (λ x, A x) _ hyU _; assume x hx hyx;
      refine UN_I x y C (λ x, Int (A x) B') hx (IntI y (A x) B' hyx hyB) } }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Int A' (B x)) _ hy _;
      assume x hx hyx;
      refine IntE y A' (B x) _ hyx _;
      assume hyA hyB;
      refine IntI y A' (Union (RepFun C (λ x, B x))) hyA
               (UN_I x y C (λ x, B x) hx hyB) }
    { assume hy;
      refine IntE y A' (Union (RepFun C (λ x, B x))) _ hy _;
      assume hyA hyU;
      refine UN_E y C (λ x, B x) _ hyU _; assume x hx hyx;
      refine UN_I x y C (λ x, Int A' (B x)) hx (IntI y A' (B x) hyA hyx) } }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Diff (A x) B') _ hy _;
      assume x hx hyx;
      refine DiffE y (A x) B' _ hyx _;
      assume hyA hnB;
      refine DiffI y (Union (RepFun C (λ x, A x))) B'
               (UN_I x y C (λ x, A x) hx hyA) hnB }
    { assume hy;
      refine DiffE y (Union (RepFun C (λ x, A x))) B' _ hy _;
      assume hyU hnB;
      refine UN_E y C (λ x, A x) _ hyU _; assume x hx hyx;
      refine UN_I x y C (λ x, Diff (A x) B') hx (DiffI y (A x) B' hyx hnB) } }
  { refine if_eq_h (C = empty) _ _ _ (UN_0_h C (λ x, Diff A' (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UN_E y C (λ x, Diff A' (B x)) _ hy _;
      assume x hx hyx;
      refine DiffE y A' (B x) _ hyx _;
      assume hyA hnB;
      refine DiffI y A' (Inter (RepFun C (λ x, B x))) hyA _;
      assume hI; refine hnB (INT_E y x C (λ x, B x) hI hx) }
    { assume hy;
      refine DiffE y A' (Inter (RepFun C (λ x, B x))) _ hy _;
      assume hyA hnI;
      refine ∃ₑ (not_INT_h y C (λ x, B x) hC hnI) _; assume x hx;
      refine UN_I x y C (λ x, Diff A' (B x)) (∧ₑ₁ hx)
               (DiffI y A' (B x) hyA (∧ₑ₂ hx)) } }
end;

// UN_simps2 (three parts, as one conjunction in Isabelle's order):
//   (⋃x∈⋃(A). B(x)) = (⋃y∈A. ⋃x∈y. B(x))
//   (⋃z∈(⋃x∈A. B(x)). C(z)) = (⋃x∈A. ⋃z∈B(x). C(z))
//   (⋃x∈RepFun(A,f). B(x)) = (⋃a∈A. B(f(a)))
opaque symbol UN_simps2 (A : τ ι) (B C f : τ ι → τ ι) :
  π ((Union (RepFun (Union A) (λ x, B x))
        = Union (RepFun A (λ y, Union (RepFun y (λ x, B x))))) ∧
     ((Union (RepFun (Union (RepFun A (λ x, B x))) (λ z, C z))
        = Union (RepFun A (λ x, Union (RepFun (B x) (λ z, C z))))) ∧
      (Union (RepFun (RepFun A f) (λ x, B x))
        = Union (RepFun A (λ a, B (f a)))))) ≔
begin
  assume A B C f;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine equality_iffI _ _ _; assume w;
    refine ∧ᵢ _ _
    { assume hw;
      refine UN_E w (Union A) (λ x, B x) _ hw _;
      assume x hx hwx;
      refine ∃ₑ (UnionE_bex x A hx) _; assume y hy;
      refine UN_I y w A (λ y, Union (RepFun y (λ x, B x))) (∧ₑ₁ hy) _;
      refine UN_I x w y (λ x, B x) (∧ₑ₂ hy) hwx }
    { assume hw;
      refine UN_E w A (λ y, Union (RepFun y (λ x, B x))) _ hw _;
      assume y hy hwy;
      refine UN_E w y (λ x, B x) _ hwy _;
      assume x hx hwx;
      refine UN_I x w (Union A) (λ x, B x) (UnionI x y A hx hy) hwx } }
  { refine equality_iffI _ _ _; assume w;
    refine ∧ᵢ _ _
    { assume hw;
      refine UN_E w (Union (RepFun A (λ x, B x))) (λ z, C z) _ hw _;
      assume z hz hwz;
      refine UN_E z A (λ x, B x) _ hz _;
      assume x hx hzx;
      refine UN_I x w A (λ x, Union (RepFun (B x) (λ z, C z))) hx _;
      refine UN_I z w (B x) (λ z, C z) hzx hwz }
    { assume hw;
      refine UN_E w A (λ x, Union (RepFun (B x) (λ z, C z))) _ hw _;
      assume x hx hwx;
      refine UN_E w (B x) (λ z, C z) _ hwx _;
      assume z hz hwz;
      refine UN_I z w (Union (RepFun A (λ x, B x))) (λ z, C z) _ hwz;
      refine UN_I x z A (λ x, B x) hx hz } }
  { refine equality_iffI _ _ _; assume w;
    refine ∧ᵢ _ _
    { assume hw;
      refine UN_E w (RepFun A f) (λ x, B x) _ hw _;
      assume x hx hwx;
      refine RepFunE x A f _ hx _;
      assume a ha hxa;
      refine UN_I a w A (λ a, B (f a)) ha _;
      refine ind_eq (eq_sym hxa) (λ t, w ∈ B t) hwx }
    { assume hw;
      refine UN_E w A (λ a, B (f a)) _ hw _;
      assume a ha hwa;
      refine UN_I (f a) w (RepFun A f) (λ x, B x) (RepFunI a A f ha) hwa } }
end;

// Opposite of miniscoping: pull the operator out.

// UN_extend_simps1 (three parts, as one conjunction in Isabelle's order):
//   (⋃x∈C. A(x)) ∪ B   = (if C=0 then B else (⋃x∈C. A(x) ∪ B))
//   ((⋃x∈C. A(x)) ∩ B) = (⋃x∈C. A(x) ∩ B)
//   ((⋃x∈C. A(x)) - B) = (⋃x∈C. A(x) - B)
opaque symbol UN_extend_simps1 (C : τ ι) (A : τ ι → τ ι) (B : τ ι) :
  π ((Un (Union (RepFun C (λ x, A x))) B
        = If (C = empty) B (Union (RepFun C (λ x, Un (A x) B)))) ∧
     ((Int (Union (RepFun C (λ x, A x))) B
        = Union (RepFun C (λ x, Int (A x) B))) ∧
      (Diff (Union (RepFun C (λ x, A x))) B
        = Union (RepFun C (λ x, Diff (A x) B))))) ≔
begin
  assume C A B;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite UN_0_h C (λ x, A x) hC; refine Un_0_left_h B }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₁ (∧ₑ₂ (UN_simps1 C B A A B B)))) } }
  { refine eq_sym (∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (UN_simps1 C B A A B B))))) }
  { refine eq_sym
      (∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (UN_simps1 C B A A B B))))))) }
end;

// UN_extend_simps2 (six parts, as one conjunction in Isabelle's order):
//   cons(a, ⋃x∈C. B(x)) = (if C=0 then {a} else (⋃x∈C. cons(a, B(x))))
//   A ∪ (⋃x∈C. B(x))   = (if C=0 then A else (⋃x∈C. A ∪ B(x)))
//   (A ∩ (⋃x∈C. B(x))) = (⋃x∈C. A ∩ B(x))
//   A - (⋂x∈C. B(x))    = (if C=0 then A else (⋃x∈C. A - B(x)))
//   (⋃y∈A. ⋃x∈y. B(x)) = (⋃x∈⋃(A). B(x))
//   (⋃a∈A. B(f(a))) = (⋃x∈RepFun(A,f). B(x))
opaque symbol UN_extend_simps2 (a C : τ ι) (B : τ ι → τ ι) (A : τ ι)
  (f : τ ι → τ ι) :
  π ((cons a (Union (RepFun C (λ x, B x)))
        = If (C = empty) (singleton a) (Union (RepFun C (λ x, cons a (B x))))) ∧
     ((Un A (Union (RepFun C (λ x, B x)))
        = If (C = empty) A (Union (RepFun C (λ x, Un A (B x))))) ∧
     ((Int A (Union (RepFun C (λ x, B x)))
        = Union (RepFun C (λ x, Int A (B x)))) ∧
     ((Diff A (Inter (RepFun C (λ x, B x)))
        = If (C = empty) A (Union (RepFun C (λ x, Diff A (B x))))) ∧
     ((Union (RepFun A (λ y, Union (RepFun y (λ x, B x))))
        = Union (RepFun (Union A) (λ x, B x))) ∧
      (Union (RepFun A (λ a, B (f a)))
        = Union (RepFun (RepFun A f) (λ x, B x)))))))) ≔
begin
  assume a C B A f;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _))))
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite UN_0_h C (λ x, B x) hC; reflexivity }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₁ (UN_simps1 C a B B A A))) } }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite UN_0_h C (λ x, B x) hC; refine Un_0_right_h A }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (UN_simps1 C a B B A A))))) } }
  { refine eq_sym (∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (UN_simps1 C a B B A A)))))) }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite INT_0_h C (λ x, B x) hC; refine Diff_0_right_h A }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
               (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (UN_simps1 C a B B A A)))))))) } }
  { refine eq_sym (∧ₑ₁ (UN_simps2 A B B f)) }
  { refine eq_sym (∧ₑ₂ (∧ₑ₂ (UN_simps2 A B B f))) }
end;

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
// Miniscoping of Intersections
// ===========================================================================

// INT_simps1 (three parts, as one conjunction in Isabelle's order):
//   (⋂x∈C. A(x) ∩ B) = (⋂x∈C. A(x)) ∩ B
//   (⋂x∈C. A(x) - B)   = (⋂x∈C. A(x)) - B
//   (⋂x∈C. A(x) ∪ B)  = (if C=0 then 0 else (⋂x∈C. A(x)) ∪ B)
opaque symbol INT_simps1 (C : τ ι) (A : τ ι → τ ι) (B : τ ι) :
  π ((Inter (RepFun C (λ x, Int (A x) B))
        = Int (Inter (RepFun C (λ x, A x))) B) ∧
     ((Inter (RepFun C (λ x, Diff (A x) B))
        = Diff (Inter (RepFun C (λ x, A x))) B) ∧
      (Inter (RepFun C (λ x, Un (A x) B))
        = If (C = empty) empty (Un (Inter (RepFun C (λ x, A x))) B)))) ≔
begin
  assume C A B;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      have hC : π (C ≠ empty) { refine INT_ne_h y C (λ x, Int (A x) B) hy };
      refine IntI y (Inter (RepFun C (λ x, A x))) B _ _
      { refine INT_I y C (λ x, A x) _ hC;
        assume x hx;
        refine IntD1 y (A x) B (INT_E y x C (λ x, Int (A x) B) hy hx) }
      { refine not_emptyE C _ hC _; assume x hx;
        refine IntD2 y (A x) B (INT_E y x C (λ x, Int (A x) B) hy hx) } }
    { assume hy;
      refine IntE y (Inter (RepFun C (λ x, A x))) B _ hy _;
      assume hyI hyB;
      refine INT_I y C (λ x, Int (A x) B) _ (INT_ne_h y C (λ x, A x) hyI);
      assume x hx;
      refine IntI y (A x) B (INT_E y x C (λ x, A x) hyI hx) hyB } }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      have hC : π (C ≠ empty) { refine INT_ne_h y C (λ x, Diff (A x) B) hy };
      refine DiffI y (Inter (RepFun C (λ x, A x))) B _ _
      { refine INT_I y C (λ x, A x) _ hC;
        assume x hx;
        refine DiffD1 y (A x) B (INT_E y x C (λ x, Diff (A x) B) hy hx) }
      { refine not_emptyE C _ hC _; assume x hx;
        refine DiffD2 y (A x) B (INT_E y x C (λ x, Diff (A x) B) hy hx) } }
    { assume hy;
      refine DiffE y (Inter (RepFun C (λ x, A x))) B _ hy _;
      assume hyI hnB;
      refine INT_I y C (λ x, Diff (A x) B) _ (INT_ne_h y C (λ x, A x) hyI);
      assume x hx;
      refine DiffI y (A x) B (INT_E y x C (λ x, A x) hyI hx) hnB } }
  { refine if_eq_h (C = empty) _ _ _ (INT_0_h C (λ x, Un (A x) B)) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine UnCI y B (Inter (RepFun C (λ x, A x))) _;
      assume hnB;
      refine INT_I y C (λ x, A x) _ hC;
      assume x hx;
      refine UnE y (A x) B _ (INT_E y x C (λ x, Un (A x) B) hy hx) _ _
      { assume h; refine h }
      { assume hyB; refine ⊥ₑ (hnB hyB) } }
    { assume hy;
      refine INT_I y C (λ x, Un (A x) B) _ hC;
      assume x hx;
      refine UnE y (Inter (RepFun C (λ x, A x))) B _ hy _ _
      { assume hyI; refine UnI1 y (A x) B (INT_E y x C (λ x, A x) hyI hx) }
      { assume hyB; refine UnI2 y (A x) B hyB } } }
end;

// INT_simps2 (four parts, as one conjunction in Isabelle's order):
//   (⋂x∈C. A ∩ B(x)) = A ∩ (⋂x∈C. B(x))
//   (⋂x∈C. A - B(x))   = (if C=0 then 0 else A - (⋃x∈C. B(x)))
//   (⋂x∈C. cons(a, B(x))) = (if C=0 then 0 else cons(a, ⋂x∈C. B(x)))
//   (⋂x∈C. A ∪ B(x))  = (if C=0 then 0 else A ∪ (⋂x∈C. B(x)))
opaque symbol INT_simps2 (C A : τ ι) (B : τ ι → τ ι) (a : τ ι) :
  π ((Inter (RepFun C (λ x, Int A (B x)))
        = Int A (Inter (RepFun C (λ x, B x)))) ∧
     ((Inter (RepFun C (λ x, Diff A (B x)))
        = If (C = empty) empty (Diff A (Union (RepFun C (λ x, B x))))) ∧
     ((Inter (RepFun C (λ x, cons a (B x)))
        = If (C = empty) empty (cons a (Inter (RepFun C (λ x, B x))))) ∧
      (Inter (RepFun C (λ x, Un A (B x)))
        = If (C = empty) empty (Un A (Inter (RepFun C (λ x, B x)))))))) ≔
begin
  assume C A B a;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _))
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      have hC : π (C ≠ empty) { refine INT_ne_h y C (λ x, Int A (B x)) hy };
      refine IntI y A (Inter (RepFun C (λ x, B x))) _ _
      { refine not_emptyE C _ hC _; assume x hx;
        refine IntD1 y A (B x) (INT_E y x C (λ x, Int A (B x)) hy hx) }
      { refine INT_I y C (λ x, B x) _ hC;
        assume x hx;
        refine IntD2 y A (B x) (INT_E y x C (λ x, Int A (B x)) hy hx) } }
    { assume hy;
      refine IntE y A (Inter (RepFun C (λ x, B x))) _ hy _;
      assume hyA hyI;
      refine INT_I y C (λ x, Int A (B x)) _ (INT_ne_h y C (λ x, B x) hyI);
      assume x hx;
      refine IntI y A (B x) hyA (INT_E y x C (λ x, B x) hyI hx) } }
  { refine if_eq_h (C = empty) _ _ _ (INT_0_h C (λ x, Diff A (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine DiffI y A (Union (RepFun C (λ x, B x))) _ _
      { refine not_emptyE C _ hC _; assume x hx;
        refine DiffD1 y A (B x) (INT_E y x C (λ x, Diff A (B x)) hy hx) }
      { assume hU;
        refine UN_E y C (λ x, B x) ⊥ hU _;
        assume x hx hyB;
        refine DiffD2 y A (B x) (INT_E y x C (λ x, Diff A (B x)) hy hx) hyB } }
    { assume hy;
      refine DiffE y A (Union (RepFun C (λ x, B x))) _ hy _;
      assume hyA hnU;
      refine INT_I y C (λ x, Diff A (B x)) _ hC;
      assume x hx;
      refine DiffI y A (B x) hyA _;
      assume hyB; refine hnU (UN_I x y C (λ x, B x) hx hyB) } }
  { refine if_eq_h (C = empty) _ _ _ (INT_0_h C (λ x, cons a (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine ∨ₑ (em (y = a)) _ _
      { assume hya; rewrite hya; refine consI1 a (Inter (RepFun C (λ x, B x))) }
      { assume hne;
        refine consI2 y a (Inter (RepFun C (λ x, B x))) _;
        refine INT_I y C (λ x, B x) _ hC;
        assume x hx;
        refine consE y a (B x) _ (INT_E y x C (λ x, cons a (B x)) hy hx) _ _
        { assume hya; refine ⊥ₑ (hne hya) }
        { assume h; refine h } } }
    { assume hy;
      refine INT_I y C (λ x, cons a (B x)) _ hC;
      assume x hx;
      refine consE y a (Inter (RepFun C (λ x, B x))) _ hy _ _
      { assume hya; rewrite hya; refine consI1 a (B x) }
      { assume hyI;
        refine consI2 y a (B x) (INT_E y x C (λ x, B x) hyI hx) } } }
  { refine if_eq_h (C = empty) _ _ _ (INT_0_h C (λ x, Un A (B x))) _;
    assume hC;
    refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine ∨ₑ (em (y ∈ A)) _ _
      { assume hyA; refine UnI1 y A (Inter (RepFun C (λ x, B x))) hyA }
      { assume hnA;
        refine UnI2 y A (Inter (RepFun C (λ x, B x))) _;
        refine INT_I y C (λ x, B x) _ hC;
        assume x hx;
        refine UnE y A (B x) _ (INT_E y x C (λ x, Un A (B x)) hy hx) _ _
        { assume hyA; refine ⊥ₑ (hnA hyA) }
        { assume h; refine h } } }
    { assume hy;
      refine INT_I y C (λ x, Un A (B x)) _ hC;
      assume x hx;
      refine UnE y A (Inter (RepFun C (λ x, B x))) _ hy _ _
      { assume hyA; refine UnI1 y A (B x) hyA }
      { assume hyI;
        refine UnI2 y A (B x) (INT_E y x C (λ x, B x) hyI hx) } } }
end;

// Opposite of miniscoping: pull the operator out.

// INT_extend_simps1 (three parts, as one conjunction in Isabelle's order):
//   (⋂x∈C. A(x)) ∩ B = (⋂x∈C. A(x) ∩ B)
//   (⋂x∈C. A(x)) - B = (⋂x∈C. A(x) - B)
//   (⋂x∈C. A(x)) ∪ B  = (if C=0 then B else (⋂x∈C. A(x) ∪ B))
opaque symbol INT_extend_simps1 (C : τ ι) (A : τ ι → τ ι) (B : τ ι) :
  π ((Int (Inter (RepFun C (λ x, A x))) B
        = Inter (RepFun C (λ x, Int (A x) B))) ∧
     ((Diff (Inter (RepFun C (λ x, A x))) B
        = Inter (RepFun C (λ x, Diff (A x) B))) ∧
      (Un (Inter (RepFun C (λ x, A x))) B
        = If (C = empty) B (Inter (RepFun C (λ x, Un (A x) B)))))) ≔
begin
  assume C A B;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { refine eq_sym (∧ₑ₁ (INT_simps1 C A B)) }
  { refine eq_sym (∧ₑ₁ (∧ₑ₂ (INT_simps1 C A B))) }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite INT_0_h C (λ x, A x) hC; refine Un_0_left_h B }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₂ (∧ₑ₂ (INT_simps1 C A B)))) } }
end;

// INT_extend_simps2 (four parts, as one conjunction in Isabelle's order):
//   A ∩ (⋂x∈C. B(x)) = (⋂x∈C. A ∩ B(x))
//   A - (⋃x∈C. B(x))   = (if C=0 then A else (⋂x∈C. A - B(x)))
//   cons(a, ⋂x∈C. B(x)) = (if C=0 then {a} else (⋂x∈C. cons(a, B(x))))
//   A ∪ (⋂x∈C. B(x))  = (if C=0 then A else (⋂x∈C. A ∪ B(x)))
opaque symbol INT_extend_simps2 (A C : τ ι) (B : τ ι → τ ι) (a : τ ι) :
  π ((Int A (Inter (RepFun C (λ x, B x)))
        = Inter (RepFun C (λ x, Int A (B x)))) ∧
     ((Diff A (Union (RepFun C (λ x, B x)))
        = If (C = empty) A (Inter (RepFun C (λ x, Diff A (B x))))) ∧
     ((cons a (Inter (RepFun C (λ x, B x)))
        = If (C = empty) (singleton a) (Inter (RepFun C (λ x, cons a (B x))))) ∧
      (Un A (Inter (RepFun C (λ x, B x)))
        = If (C = empty) A (Inter (RepFun C (λ x, Un A (B x)))))))) ≔
begin
  assume A C B a;
  refine ∧ᵢ _ (∧ᵢ _ (∧ᵢ _ _))
  { refine eq_sym (∧ₑ₁ (INT_simps2 C A B a)) }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite UN_0_h C (λ x, B x) hC; refine Diff_0_right_h A }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₁ (∧ₑ₂ (INT_simps2 C A B a)))) } }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite INT_0_h C (λ x, B x) hC; reflexivity }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (INT_simps2 C A B a))))) } }
  { refine if_eq_h (C = empty) _ _ _ _ _
    { assume hC; rewrite INT_0_h C (λ x, B x) hC; refine Un_0_right_h A }
    { assume hC;
      refine eq_sym (if_not_eq_h (C = empty) _ empty _ hC
                      (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (INT_simps2 C A B a))))) } }
end;

// ===========================================================================
// Other simprules
// ===========================================================================

// misc_simps (nine parts, as one conjunction in Isabelle's order):
//   0 ∪ A = A;  A ∪ 0 = A;  0 ∩ A = 0;  A ∩ 0 = 0;  0 - A = 0;  A - 0 = A;
//   ⋃(0) = 0;  ⋃(cons(b,A)) = b ∪ ⋃(A);  ⋂({b}) = b
opaque symbol misc_simps (A b : τ ι) :
  π ((Un empty A = A) ∧
     ((Un A empty = A) ∧
     ((Int empty A = empty) ∧
     ((Int A empty = empty) ∧
     ((Diff empty A = empty) ∧
     ((Diff A empty = A) ∧
     ((Union empty = empty) ∧
     ((Union (cons b A) = Un b (Union A)) ∧
      (Inter (singleton b) = b))))))))) ≔
begin
  assume A b;
  refine ∧ᵢ (Un_0_left_h A) (∧ᵢ (Un_0_right_h A) (∧ᵢ _ (∧ᵢ _ (∧ᵢ _
           (∧ᵢ (Diff_0_right_h A) (∧ᵢ _ (∧ᵢ _ _)))))))
  { refine equals0I _ _; assume y hy;
    refine not_mem_empty y (IntD1 y empty A hy) }
  { refine equals0I _ _; assume y hy;
    refine not_mem_empty y (IntD2 y A empty hy) }
  { refine equals0I _ _; assume y hy;
    refine not_mem_empty y (DiffD1 y empty A hy) }
  { refine equals0I _ _; assume y hy;
    refine ∃ₑ (UnionE_bex y empty hy) _; assume z hz;
    refine not_mem_empty z (∧ₑ₁ hz) }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy;
      refine ∃ₑ (UnionE_bex y (cons b A) hy) _; assume z hz;
      refine consE z b A _ (∧ₑ₁ hz) _ _
      { assume hzb;
        refine UnI1 y b (Union A) _;
        refine ind_eq (eq_sym hzb) (λ t, y ∈ t) (∧ₑ₂ hz) }
      { assume hzA; refine UnI2 y b (Union A) (UnionI y z A (∧ₑ₂ hz) hzA) } }
    { assume hy;
      refine UnE y b (Union A) _ hy _ _
      { assume hyb; refine UnionI y b (cons b A) hyb (consI1 b A) }
      { assume hyU;
        refine ∃ₑ (UnionE_bex y A hyU) _; assume z hz;
        refine UnionI y z (cons b A) (∧ₑ₂ hz) (consI2 z b A (∧ₑ₁ hz)) } } }
  { refine equality_iffI _ _ _; assume y;
    refine ∧ᵢ _ _
    { assume hy; refine InterD y b (singleton b) hy (singletonI b) }
    { assume hy;
      refine InterI y (singleton b) _ (cons_not_0 b empty);
      assume x hx;
      refine ind_eq (∧ₑ₁ (singleton_iff x b) hx) (λ t, y ∈ t) hy } }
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
