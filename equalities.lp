// equalities: Basic set algebra identities for ZF set theory
//
// Isabelle source: equalities.thy
// Proves: commutativity, associativity, absorption, identity, distributivity
//         for union and intersection; difference identities; subset relationships

require open ZF.ZF_Base ZF.upair ZF.pair;

// ===========================================================================
// Union identities
// ===========================================================================

// A ∪ B = B ∪ A
opaque symbol Un_commute (A B : τ ι) : π (Un A B = Un B A) ≔
begin
  assume A B;
  refine equality_iffI (Un A B) (Un B A) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ B) { refine UnE x A B h };
    refine ∨ₑ hdisj _ _
    { assume hA; refine UnI2 x B A hA }
    { assume hB; refine UnI1 x B A hB } }
  { assume h;
    have hdisj : π (x ∈ B ∨ x ∈ A) { refine UnE x B A h };
    refine ∨ₑ hdisj _ _
    { assume hB; refine UnI2 x A B hB }
    { assume hA; refine UnI1 x A B hA } }
end;

// (A ∪ B) ∪ C = A ∪ (B ∪ C)
opaque symbol Un_assoc (A B C : τ ι) : π (Un (Un A B) C = Un A (Un B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Un (Un A B) C) (Un A (Un B C)) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have h1 : π (x ∈ Un A B ∨ x ∈ C) { refine UnE x (Un A B) C h };
    refine ∨ₑ h1 _ _
    { assume hAB;
      have h2 : π (x ∈ A ∨ x ∈ B) { refine UnE x A B hAB };
      refine ∨ₑ h2 _ _
      { assume hA; refine UnI1 x A (Un B C) hA }
      { assume hB; refine UnI2 x A (Un B C) (UnI1 x B C hB) } }
    { assume hC; refine UnI2 x A (Un B C) (UnI2 x B C hC) } }
  { assume h;
    have h1 : π (x ∈ A ∨ x ∈ Un B C) { refine UnE x A (Un B C) h };
    refine ∨ₑ h1 _ _
    { assume hA; refine UnI1 x (Un A B) C (UnI1 x A B hA) }
    { assume hBC;
      have h2 : π (x ∈ B ∨ x ∈ C) { refine UnE x B C hBC };
      refine ∨ₑ h2 _ _
      { assume hB; refine UnI1 x (Un A B) C (UnI2 x A B hB) }
      { assume hC; refine UnI2 x (Un A B) C hC } } }
end;

// A ∪ A = A
opaque symbol Un_absorb (A : τ ι) : π (Un A A = A) ≔
begin
  assume A;
  refine equality_iffI (Un A A) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ A) { refine UnE x A A h };
    refine ∨ₑ hdisj _ _
    { assume hA; apply hA }
    { assume hA; apply hA } }
  { assume h; refine UnI1 x A A h }
end;

// empty ∪ A = A
opaque symbol Un_empty_left (A : τ ι) : π (Un empty A = A) ≔
begin
  assume A;
  refine equality_iffI (Un empty A) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ empty ∨ x ∈ A) { refine UnE x empty A h };
    refine ∨ₑ hdisj _ _
    { assume he; refine ⊥ₑ (emptyE x he) }
    { assume hA; apply hA } }
  { assume h; refine UnI2 x empty A h }
end;

// A ∪ empty = A
opaque symbol Un_empty_right (A : τ ι) : π (Un A empty = A) ≔
begin
  assume A;
  refine equality_iffI (Un A empty) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ empty) { refine UnE x A empty h };
    refine ∨ₑ hdisj _ _
    { assume hA; apply hA }
    { assume he; refine ⊥ₑ (emptyE x he) } }
  { assume h; refine UnI1 x A empty h }
end;

// ===========================================================================
// Intersection identities
// ===========================================================================

// A ∩ B = B ∩ A
opaque symbol Int_commute (A B : τ ι) : π (Int A B = Int B A) ≔
begin
  assume A B;
  refine equality_iffI (Int A B) (Int B A) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hA : π (x ∈ A) { refine IntD1 x A B h };
    have hB : π (x ∈ B) { refine IntD2 x A B h };
    refine IntI x B A hB hA }
  { assume h;
    have hB : π (x ∈ B) { refine IntD1 x B A h };
    have hA : π (x ∈ A) { refine IntD2 x B A h };
    refine IntI x A B hA hB }
end;

// (A ∩ B) ∩ C = A ∩ (B ∩ C)
opaque symbol Int_assoc (A B C : τ ι) : π (Int (Int A B) C = Int A (Int B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Int (Int A B) C) (Int A (Int B C)) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hAB : π (x ∈ Int A B) { refine IntD1 x (Int A B) C h };
    have hC : π (x ∈ C) { refine IntD2 x (Int A B) C h };
    have hA : π (x ∈ A) { refine IntD1 x A B hAB };
    have hB : π (x ∈ B) { refine IntD2 x A B hAB };
    refine IntI x A (Int B C) hA (IntI x B C hB hC) }
  { assume h;
    have hA : π (x ∈ A) { refine IntD1 x A (Int B C) h };
    have hBC : π (x ∈ Int B C) { refine IntD2 x A (Int B C) h };
    have hB : π (x ∈ B) { refine IntD1 x B C hBC };
    have hC : π (x ∈ C) { refine IntD2 x B C hBC };
    refine IntI x (Int A B) C (IntI x A B hA hB) hC }
end;

// A ∩ A = A
opaque symbol Int_absorb (A : τ ι) : π (Int A A = A) ≔
begin
  assume A;
  refine equality_iffI (Int A A) A _;
  assume x;
  apply ∧ᵢ
  { assume h; refine IntD1 x A A h }
  { assume h; refine IntI x A A h h }
end;

// A ∩ (B ∪ C) = (A ∩ B) ∪ (A ∩ C)
opaque symbol Int_Un_distrib (A B C : τ ι) :
  π (Int A (Un B C) = Un (Int A B) (Int A C)) ≔
begin
  assume A B C;
  refine equality_iffI (Int A (Un B C)) (Un (Int A B) (Int A C)) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hA : π (x ∈ A) { refine IntD1 x A (Un B C) h };
    have hBC : π (x ∈ Un B C) { refine IntD2 x A (Un B C) h };
    have hdisj : π (x ∈ B ∨ x ∈ C) { refine UnE x B C hBC };
    refine ∨ₑ hdisj _ _
    { assume hB; refine UnI1 x (Int A B) (Int A C) (IntI x A B hA hB) }
    { assume hC; refine UnI2 x (Int A B) (Int A C) (IntI x A C hA hC) } }
  { assume h;
    have hdisj : π (x ∈ Int A B ∨ x ∈ Int A C) { refine UnE x (Int A B) (Int A C) h };
    refine ∨ₑ hdisj _ _
    { assume hAB;
      have hA : π (x ∈ A) { refine IntD1 x A B hAB };
      have hB : π (x ∈ B) { refine IntD2 x A B hAB };
      refine IntI x A (Un B C) hA (UnI1 x B C hB) }
    { assume hAC;
      have hA : π (x ∈ A) { refine IntD1 x A C hAC };
      have hC : π (x ∈ C) { refine IntD2 x A C hAC };
      refine IntI x A (Un B C) hA (UnI2 x B C hC) } }
end;

// ===========================================================================
// Difference identities
// ===========================================================================

// A \ A = empty
opaque symbol Diff_cancel (A : τ ι) : π (Diff A A = empty) ≔
begin
  assume A;
  refine subset_antisym (Diff A A) empty _ (empty_subset (Diff A A));
  assume x hx;
  have hA : π (x ∈ A) { refine DiffD1 x A A hx };
  have hnA : π (x ∉ A) { refine DiffD2 x A A hx };
  refine ⊥ₑ (hnA hA)
end;

// A \ empty = A
opaque symbol Diff_empty (A : τ ι) : π (Diff A empty = A) ≔
begin
  assume A;
  refine equality_iffI (Diff A empty) A _;
  assume x;
  apply ∧ᵢ
  { assume h; refine DiffD1 x A empty h }
  { assume h; refine DiffI x A empty h (emptyE x) }
end;

// ===========================================================================
// Subset and union/intersection
// ===========================================================================

// A ⊆ A ∪ B
opaque symbol Un_upper1 (A B : τ ι) : π (A ⊆ Un A B) ≔
begin
  assume A B x hx;
  refine UnI1 x A B hx
end;

// B ⊆ A ∪ B
opaque symbol Un_upper2 (A B : τ ι) : π (B ⊆ Un A B) ≔
begin
  assume A B x hx;
  refine UnI2 x A B hx
end;

// A ∩ B ⊆ A
opaque symbol Int_lower1 (A B : τ ι) : π (Int A B ⊆ A) ≔
begin
  assume A B x hx;
  refine IntD1 x A B hx
end;

// A ∩ B ⊆ B
opaque symbol Int_lower2 (A B : τ ι) : π (Int A B ⊆ B) ≔
begin
  assume A B x hx;
  refine IntD2 x A B hx
end;

// A ⊆ C → B ⊆ C → A ∪ B ⊆ C
opaque symbol Un_least (A B C : τ ι) :
  π (A ⊆ C) → π (B ⊆ C) → π (Un A B ⊆ C) ≔
begin
  assume A B C hAC hBC x hx;
  have hdisj : π (x ∈ A ∨ x ∈ B) { refine UnE x A B hx };
  refine ∨ₑ hdisj _ _
  { assume hA; refine hAC x hA }
  { assume hB; refine hBC x hB }
end;

// C ⊆ A → C ⊆ B → C ⊆ A ∩ B
opaque symbol Int_greatest (A B C : τ ι) :
  π (C ⊆ A) → π (C ⊆ B) → π (C ⊆ Int A B) ≔
begin
  assume A B C hCA hCB x hx;
  refine IntI x A B (hCA x hx) (hCB x hx)
end;

// Pow_mono: A ⊆ B → Pow(A) ⊆ Pow(B)   (Isabelle equalities.thy, Pow_mono)
opaque symbol Pow_mono (A B : τ ι) :
  π (A ⊆ B) → π (Pow A ⊆ Pow B) ≔
begin
  assume A B hAB X hX;
  refine PowI X B (subset_trans X A B (PowD X A hX) hAB)
end;

// ===========================================================================
// Equality transitivity
// (equalities-level helpers; used by Epsilon/rank and OrderArith/wfrank)
// ===========================================================================

// Transitivity of equality (not provided by Stdlib.Eq).
opaque symbol eq_trans [a] [x y z : τ a] :
  π (x = y) → π (y = z) → π (x = z) ≔
begin
  assume a x y z hxy hyz;
  rewrite hxy; apply hyz
end;

// ===========================================================================
// cons / Union interaction (used by Finite's Fin operator)
// ===========================================================================

// cons_Un_distrib: cons(x,y) ∪ c = cons(x, y ∪ c)
opaque symbol cons_Un_distrib (x y c : τ ι) :
  π (Un (cons x y) c = cons x (Un y c)) ≔
begin
  assume x y c;
  refine equality_iffI (Un (cons x y) c) (cons x (Un y c)) _;
  assume w;
  apply ∧ᵢ
  { assume hw;
    refine ∨ₑ (UnE w (cons x y) c hw) _ _
    { assume hcons;
      refine ∨ₑ (∧ₑ₁ (cons_iff w x y) hcons) _ _
      { assume hwx; rewrite hwx; refine consI1 x (Un y c) }
      { assume hwy; refine consI2 w x (Un y c) (UnI1 w y c hwy) } }
    { assume hwc; refine consI2 w x (Un y c) (UnI2 w y c hwc) } }
  { assume hw;
    refine ∨ₑ (∧ₑ₁ (cons_iff w x (Un y c)) hw) _ _
    { assume hwx; rewrite hwx; refine UnI1 x (cons x y) c (consI1 x y) }
    { assume hwUn;
      refine ∨ₑ (UnE w y c hwUn) _ _
      { assume hwy; refine UnI1 w (cons x y) c (consI2 w x y hwy) }
      { assume hwc; refine UnI2 w (cons x y) c hwc } } }
end;

// Diff_mono: A ⊆ C → D ⊆ B → A-B ⊆ C-D   (equalities.thy)
opaque symbol Diff_mono (A B C D : τ ι) :
  π (A ⊆ C) → π (D ⊆ B) → π (Diff A B ⊆ Diff C D) ≔
begin
  assume A B C D hAC hDB x hx;
  have hxA : π (x ∈ A) { refine DiffD1 x A B hx };
  have hxnB : π (x ∉ B) { refine DiffD2 x A B hx };
  refine DiffI x C D (hAC x hxA) _;
  assume hxD; refine hxnB (hDB x hxD)
end;

// double_complement: A ⊆ B → B ⊆ C → B - (C - A) = A   (equalities.thy)
opaque symbol double_complement (A B C : τ ι) :
  π (A ⊆ B) → π (B ⊆ C) → π (Diff B (Diff C A) = A) ≔
begin
  assume A B C hAB hBC;
  refine equality_iffI (Diff B (Diff C A)) A _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    have hxB : π (x ∈ B) { refine DiffD1 x B (Diff C A) hx };
    have hxn : π (x ∉ Diff C A) { refine DiffD2 x B (Diff C A) hx };
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume h; refine h }
    { assume hnA; refine ⊥ₑ (hxn (DiffI x C A (hBC x hxB) hnA)) } }
  { assume hxA;
    refine DiffI x B (Diff C A) (hAB x hxA) _;
    assume hxCA; refine DiffD2 x C A hxCA hxA }
end;

// ===========================================================================
// Relations: converse, domain, range, field, image, vimage  (equalities.thy)
// The constants are defined in ZF_Base.lp exactly as in Isabelle.
// ===========================================================================

opaque symbol converseI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (Pair b a ∈ converse r) ≔
begin
  assume a b r hab;
  rewrite converse_def;
  refine ReplaceI (Pair a b) (Pair b a) r
    (λ w z, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ z = Pair y x)
    (∃ᵢ a (∃ᵢ b (∧ᵢ (eq_refl (Pair a b)) (eq_refl (Pair b a))))) hab _;
  assume z hz;
  refine ∃ₑ hz _; assume x hx; refine ∃ₑ hx _; assume y hy;
  have hax : π (a = x) { refine Pair_inject1 a b x y (∧ₑ₁ hy) };
  have hby : π (b = y) { refine Pair_inject2 a b x y (∧ₑ₁ hy) };
  rewrite (∧ₑ₂ hy); rewrite hax; rewrite hby; reflexivity
end;

// NOTE: Isabelle's converseE is an elimination rule; this ∃-valued form is
// the port's historical shape (statement-shape pass pending).
opaque symbol converseE (z r : τ ι) :
  π (z ∈ converse r) →
  π (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y ∧ Pair y x ∈ r) ≔
begin
  assume z r h;
  refine ReplaceE2 z r
    (λ w z, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ z = Pair y x)
    (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y ∧ Pair y x ∈ r)
    (ind_eq (eq_sym (converse_def r)) (λ s, z ∈ s) h) _;
  assume w hw hQ;
  refine ∃ₑ hQ _; assume x hx; refine ∃ₑ hx _; assume y hy;
  refine ∃ᵢ y (∃ᵢ x (∧ᵢ (∧ₑ₂ hy) (ind_eq (eq_sym (∧ₑ₁ hy)) (λ s, s ∈ r) hw)))
end;

opaque symbol converseD (a b r : τ ι) :
  π (Pair a b ∈ converse r) → π (Pair b a ∈ r) ≔
begin
  assume a b r h;
  refine ∃ₑ (converseE (Pair a b) r h) _; assume x hx;
  refine ∃ₑ hx _; assume y hy;
  have hax : π (a = x) { refine Pair_inject1 a b x y (∧ₑ₁ hy) };
  have hby : π (b = y) { refine Pair_inject2 a b x y (∧ₑ₁ hy) };
  rewrite hax; rewrite hby; refine ∧ₑ₂ hy
end;

opaque symbol converse_iff (a b r : τ ι) :
  π (Pair a b ∈ converse r ⇔ Pair b a ∈ r) ≔
begin
  assume a b r;
  refine ∧ᵢ (converseD a b r) (converseI b a r)
end;

opaque symbol domain_iff (a r : τ ι) :
  π (a ∈ domain r ⇔ (`∃ (y : τ ι), Pair a y ∈ r)) ≔
begin
  assume a r;
  rewrite domain_def;
  apply ∧ᵢ
  { assume ha;
    refine ReplaceE2 a r (λ w x, `∃ (y : τ ι), w = Pair x y)
      (`∃ (y : τ ι), Pair a y ∈ r) ha _;
    assume w hw hQ;
    refine ∃ₑ hQ _; assume y hy;
    refine ∃ᵢ y (ind_eq (eq_sym hy) (λ s, s ∈ r) hw) }
  { assume h;
    refine ∃ₑ h _; assume y hy;
    refine ReplaceI (Pair a y) a r (λ w x, `∃ (y : τ ι), w = Pair x y)
      (∃ᵢ y (eq_refl (Pair a y))) hy _;
    assume x hx;
    refine ∃ₑ hx _; assume y' hy';
    refine eq_sym (Pair_inject1 a y x y' hy') }
end;

opaque symbol domainI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (a ∈ domain r) ≔
begin
  assume a b r h;
  refine ∧ₑ₂ (domain_iff a r) (∃ᵢ b h)
end;

// NOTE: Isabelle's domainE is an elimination rule; ∃-valued port shape
// (statement-shape pass pending).
opaque symbol domainE (a r : τ ι) :
  π (a ∈ domain r) → π (`∃ (b : τ ι), Pair a b ∈ r) ≔
begin
  assume a r h;
  refine ∧ₑ₁ (domain_iff a r) h
end;

opaque symbol rangeI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ range r) ≔
begin
  assume a b r h;
  rewrite range_def;
  refine domainI b a (converse r) (converseI a b r h)
end;

// NOTE: Isabelle's rangeE is an elimination rule; ∃-valued port shape
// (statement-shape pass pending).
opaque symbol rangeE (b r : τ ι) :
  π (b ∈ range r) → π (`∃ a : τ ι, Pair a b ∈ r) ≔
begin
  assume b r h;
  have hd : π (b ∈ domain (converse r))
    { refine ind_eq (eq_sym (range_def r)) (λ s, b ∈ s) h };
  refine ∃ₑ (domainE b (converse r) hd) _;
  assume a ha;
  refine ∃ᵢ a (converseD b a r ha)
end;

opaque symbol image_iff (b r A : τ ι) :
  π (b ∈ Image r A ⇔ Bex A (λ x, Pair x b ∈ r)) ≔
begin
  assume b r A;
  rewrite Image_def;
  apply ∧ᵢ
  { assume hb; refine CollectD2 b (range r) (λ y, Bex A (λ x, Pair x y ∈ r)) hb }
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine CollectI b (range r) (λ y, Bex A (λ x, Pair x y ∈ r))
      (rangeI x b r (∧ₑ₂ hx)) h }
end;

opaque symbol image_singleton_iff (b a r : τ ι) :
  π (b ∈ Image r (singleton a) ⇔ Pair a b ∈ r) ≔
begin
  assume b a r;
  apply ∧ᵢ
  { assume hb;
    refine ∃ₑ (∧ₑ₁ (image_iff b r (singleton a)) hb) _; assume x hx;
    rewrite left (∧ₑ₁ (singleton_iff x a) (∧ₑ₁ hx)); refine ∧ₑ₂ hx }
  { assume h;
    refine ∧ₑ₂ (image_iff b r (singleton a)) (∃ᵢ a (∧ᵢ (singletonI a) h)) }
end;

opaque symbol imageI (a b r A : τ ι) :
  π (Pair a b ∈ r) → π (a ∈ A) → π (b ∈ Image r A) ≔
begin
  assume a b r A hab ha;
  refine ∧ₑ₂ (image_iff b r A) (∃ᵢ a (∧ᵢ ha hab))
end;

opaque symbol imageE (b r A : τ ι) (P : Prop) :
  π (b ∈ Image r A) → (Π (x : τ ι), π (Pair x b ∈ r) → π (x ∈ A) → π P) → π P ≔
begin
  assume b r A P hb hP;
  refine ∃ₑ (∧ₑ₁ (image_iff b r A) hb) _; assume x hx;
  refine hP x (∧ₑ₂ hx) (∧ₑ₁ hx)
end;

opaque symbol vimage_iff (a r B : τ ι) :
  π (a ∈ vimage r B ⇔ Bex B (λ y, Pair a y ∈ r)) ≔
begin
  assume a r B;
  rewrite vimage_def;
  apply ∧ᵢ
  { assume ha;
    refine ∃ₑ (∧ₑ₁ (image_iff a (converse r) B) ha) _; assume y hy;
    refine ∃ᵢ y (∧ᵢ (∧ₑ₁ hy) (converseD y a r (∧ₑ₂ hy))) }
  { assume h;
    refine ∃ₑ h _; assume y hy;
    refine ∧ₑ₂ (image_iff a (converse r) B)
      (∃ᵢ y (∧ᵢ (∧ₑ₁ hy) (converseI a y r (∧ₑ₂ hy)))) }
end;

opaque symbol vimage_singleton_iff (a b r : τ ι) :
  π (a ∈ vimage r (singleton b) ⇔ Pair a b ∈ r) ≔
begin
  assume a b r;
  apply ∧ᵢ
  { assume ha;
    refine ∃ₑ (∧ₑ₁ (vimage_iff a r (singleton b)) ha) _; assume y hy;
    rewrite left (∧ₑ₁ (singleton_iff y b) (∧ₑ₁ hy)); refine ∧ₑ₂ hy }
  { assume h;
    refine ∧ₑ₂ (vimage_iff a r (singleton b)) (∃ᵢ b (∧ᵢ (singletonI b) h)) }
end;

opaque symbol vimageI (a b r B : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ B) → π (a ∈ vimage r B) ≔
begin
  assume a b r B hab hb;
  refine ∧ₑ₂ (vimage_iff a r B) (∃ᵢ b (∧ᵢ hb hab))
end;

opaque symbol vimageE (a r B : τ ι) (P : Prop) :
  π (a ∈ vimage r B) → (Π (x : τ ι), π (Pair a x ∈ r) → π (x ∈ B) → π P) → π P ≔
begin
  assume a r B P ha hP;
  refine ∃ₑ (∧ₑ₁ (vimage_iff a r B) ha) _; assume x hx;
  refine hP x (∧ₑ₂ hx) (∧ₑ₁ hx)
end;

// ---------------------------------------------------------------------------
// Port helpers: transparent names for Isabelle's r-``{a}, r``{a}, r-``X
// (their unfolding IS the Isabelle term, so statements using them are
// verbatim), relational composition, identity relation.
// ---------------------------------------------------------------------------

symbol vimage_singleton (r a : τ ι) : τ ι ≔ vimage r (singleton a);

opaque symbol vimage_singletonI (x a r : τ ι) :
  π (Pair x a ∈ r) → π (x ∈ vimage_singleton r a) ≔
begin
  assume x a r h;
  refine ∧ₑ₂ (vimage_singleton_iff x a r) h
end;

opaque symbol vimage_singletonD (x a r : τ ι) :
  π (x ∈ vimage_singleton r a) → π (Pair x a ∈ r) ≔
begin
  assume x a r h;
  refine ∧ₑ₁ (vimage_singleton_iff x a r) h
end;

symbol rel_image_sing (r a : τ ι) : τ ι ≔ Image r (singleton a);

opaque symbol rel_image_singI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ rel_image_sing r a) ≔
begin
  assume a b r hab;
  refine ∧ₑ₂ (image_singleton_iff b a r) hab
end;

opaque symbol rel_image_singD (a b r : τ ι) :
  π (b ∈ rel_image_sing r a) → π (Pair a b ∈ r) ≔
begin
  assume a b r h;
  refine ∧ₑ₁ (image_singleton_iff b a r) h
end;

symbol rel_vimage (r X : τ ι) : τ ι ≔ vimage r X;

opaque symbol rel_vimageI (x y r X : τ ι) :
  π (Pair x y ∈ r) → π (y ∈ X) → π (x ∈ rel_vimage r X) ≔
begin
  assume x y r X hxy hyX;
  refine vimageI x y r X hxy hyX
end;

opaque symbol rel_vimageD (x r X : τ ι) :
  π (x ∈ rel_vimage r X) → π (Bex X (λ y, Pair x y ∈ r)) ≔
begin
  assume x r X h;
  refine ∧ₑ₁ (vimage_iff x r X) h
end;

// rcomp(r, s) = { Pair(x,z) | ∃y. Pair(x,y) ∈ s ∧ Pair(y,z) ∈ r }
// (Isabelle's `comp`/`r O s` is defined in Perm.thy; pending move.)
constant symbol rcomp (r s : τ ι) : τ ι;
constant symbol rcomp_def (r s : τ ι) :
  π (rcomp r s = Collect (Sigma (domain s) (λ _, range r))
    (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r));

// id_rel(A) = { Pair(x,x) | x ∈ A }
symbol id_rel (A : τ ι) : τ ι ≔ RepFun A (λ x, Pair x x);

// ===========================================================================
// field_rel_subset: r ⊆ A*A → field(r) ⊆ A   (from Order.thy / WF infra)
//   field(r) = domain(r) ∪ range(r); both project into A when r ⊆ A*A.
// ===========================================================================
opaque symbol field_rel_subset (r A : τ ι) :
  π (r ⊆ Sigma A (λ _, A)) → π (field r ⊆ A) ≔
begin
  assume r A hsub x hx;
  // hx : x ∈ field r = Un (domain r) (range r)
  have hx' : π (x ∈ Un (domain r) (range r))
    { refine ind_eq (eq_sym (field_def r)) (λ s, x ∈ s) hx };
  have hor : π (x ∈ domain r ∨ x ∈ range r)
    { refine UnE x (domain r) (range r) hx' };
  refine ∨ₑ hor _ _
  { // x ∈ domain r : ∃b. Pair x b ∈ r ⊆ A*A, so fst = x ∈ A
    assume hdom;
    refine ∃ₑ (domainE x r hdom) _;
    assume b hb;
    have hS : π (Pair x b ∈ Sigma A (λ _, A)) { refine hsub (Pair x b) hb };
    refine ind_eq (eq_sym (fst_conv x b)) (λ w, w ∈ A)
      (SigmaD1 (Pair x b) A (λ _, A) hS) }
  { // x ∈ range r : ∃a. Pair a x ∈ r ⊆ A*A, so snd = x ∈ A
    assume hran;
    refine ∃ₑ (rangeE x r hran) _;
    assume a ha;
    have hS : π (Pair a x ∈ Sigma A (λ _, A)) { refine hsub (Pair a x) ha };
    refine ind_eq (eq_sym (snd_conv a x)) (λ w, w ∈ A)
      (SigmaD2 (Pair a x) A (λ _, A) hS) }
end;
