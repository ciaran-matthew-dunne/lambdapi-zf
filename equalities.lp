// equalities: Basic Equalities and Inclusions
//
// Isabelle source: equalities.thy (theory equalities imports pair)
// These cover union, intersection, converse, domain, range, etc.
// Sections follow equalities.thy in order.

require open ZF.ZF_Base ZF.upair ZF.pair;

// ===========================================================================
// Private proof helpers
// Isabelle-shaped elimination rules for facts whose upstream port has a
// different shape (or is missing upstream), plus the Sigma membership
// characterisation on pairs.  All private (`_h`): they never mask a census
// entry.
// ===========================================================================

// upair.thy UnD:  ⟦c ∈ A ∪ B; c ∈ A ⟹ P; c ∈ B ⟹ P⟧ ⟹ P
private opaque symbol UnE_h (c A B : τ ι) (P : Prop) :
  π (c ∈ Un A B) → (π (c ∈ A) → π P) → (π (c ∈ B) → π P) → π P ≔
begin
  assume c A B P;
  refine λ h h1 h2, ∨ₑ (∧ₑ₁ (Un_iff c A B) h) h1 h2
end;

// upair.thy consE:  ⟦a ∈ cons(b,A); a=b ⟹ P; a ∈ A ⟹ P⟧ ⟹ P
private opaque symbol consE_h (a b A : τ ι) (P : Prop) :
  π (a ∈ cons b A) → (π (a = b) → π P) → (π (a ∈ A) → π P) → π P ≔
begin
  assume a b A P;
  refine λ h h1 h2, ∨ₑ (∧ₑ₁ (cons_iff a b A) h) h1 h2
end;

// ZF_Base.thy UnionE_bex:  ⟦A ∈ ⋃(C); ⋀B.⟦A ∈ B; B ∈ C⟧ ⟹ R⟧ ⟹ R
private opaque symbol UnionE_h (A C : τ ι) (R : Prop) :
  π (A ∈ Union C) → (Π (B : τ ι), π (A ∈ B) → π (B ∈ C) → π R) → π R ≔
begin
  assume A C R;
  refine λ h k, ∃ₑ (∧ₑ₁ (Union_iff A C) h) (λ B hB, k B (∧ₑ₂ hB) (∧ₑ₁ hB))
end;

// pair.thy Sigma_iff:  ⟨a,b⟩ ∈ Sigma(A,B) ⟷ a ∈ A ∧ b ∈ B(a)
private opaque symbol Sigma_iff_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B ⇔ (a ∈ A ∧ b ∈ B a)) ≔
begin
  assume a b A B;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ (∧ₑ₁ (Sigma_mem_iff (Pair a b) A B) h) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    have hax : π (a = x) { refine Pair_inject1 a b x y (∧ₑ₂ hy) };
    have hby : π (b = y) { refine Pair_inject2 a b x y (∧ₑ₂ hy) };
    rewrite hax; rewrite hby;
    refine ∧ᵢ (∧ₑ₁ hx) (∧ₑ₁ hy) }
  { assume h; refine SigmaI a b A B (∧ₑ₁ h) (∧ₑ₂ h) }
end;

// pair.thy SigmaD:
//   ⟦c ∈ Sigma(A,B); ⋀x y.⟦x ∈ A; y ∈ B(x); c=⟨x,y⟩⟧ ⟹ P⟧ ⟹ P
private opaque symbol SigmaE_h (c A : τ ι) (B : τ ι → τ ι) (P : Prop) :
  π (c ∈ Sigma A B) →
  (Π (x y : τ ι), π (x ∈ A) → π (y ∈ B x) → π (c = Pair x y) → π P) → π P ≔
begin
  assume c A B P;
  refine λ h k, ∃ₑ (∧ₑ₁ (Sigma_mem_iff c A B) h)
      (λ x hx, ∃ₑ (∧ₑ₂ hx) (λ y hy, k x y (∧ₑ₁ hx) (∧ₑ₁ hy) (∧ₑ₂ hy)))
end;

// succ(i) = cons(i,i), extensionally (avoids unfolding succ_def)
private opaque symbol succ_eq_cons_h (i : τ ι) : π (succ i = cons i i) ≔
begin
  assume i;
  refine equality_iffI (succ i) (cons i i) (λ x,
      ∧ᵢ (λ h, ∧ₑ₂ (cons_iff x i i) (∧ₑ₁ (succ_iff x i) h))
         (λ h, ∧ₑ₂ (succ_iff x i) (∧ₑ₁ (cons_iff x i i) h)))
end;

// Transitivity of equality (not provided by Stdlib.Eq); port helper reused
// by Epsilon/rank and OrderArith/wfrank.
opaque symbol eq_trans [a] [x y z : τ a] :
  π (x = y) → π (y = z) → π (x = z) ≔
begin
  assume a x y z hxy hyz;
  rewrite hxy; apply hyz
end;

// ===========================================================================
// (top of equalities.thy)
// ===========================================================================

opaque symbol in_mono (A B x : τ ι) : π (A ⊆ B) → π (x ∈ A ⇒ x ∈ B) ≔
begin
  assume A B x;
  refine λ h hx, h x hx
end;

opaque symbol the_eq_0 : π (The (λ _, ⊥) = empty) ≔
begin
  refine the_0 (λ _, ⊥) (λ h, ∃ₑ h (λ x hx, ∧ₑ₁ hx))
end;

// ===========================================================================
// Bounded Quantifiers
// ===========================================================================

opaque symbol ball_Un (A B : τ ι) (P : τ ι → Prop) :
  π (Ball (Un A B) P ⇔ (Ball A P ∧ Ball B P)) ≔
begin
  assume A B P;
  refine ∧ᵢ (λ h, ∧ᵢ (λ x hx, h x (UnI1 x A B hx)) (λ x hx, h x (UnI2 x A B hx)))
       (λ h x hx, UnE_h x A B (P x) hx (λ h1, ∧ₑ₁ h x h1) (λ h2, ∧ₑ₂ h x h2))
end;

opaque symbol bex_Un (A B : τ ι) (P : τ ι → Prop) :
  π (Bex (Un A B) P ⇔ (Bex A P ∨ Bex B P)) ≔
begin
  assume A B P;
  refine ∧ᵢ (λ h, ∃ₑ h (λ x hx, UnE_h x A B (Bex A P ∨ Bex B P) (∧ₑ₁ hx)
                     (λ h1, ∨ᵢ₁ (bexI A P x (∧ₑ₂ hx) h1))
                     (λ h2, ∨ᵢ₂ (bexI B P x (∧ₑ₂ hx) h2))))
       (λ h, ∨ₑ h (λ h1, ∃ₑ h1 (λ x hx, bexI (Un A B) P x (∧ₑ₂ hx) (UnI1 x A B (∧ₑ₁ hx))))
                  (λ h2, ∃ₑ h2 (λ x hx, bexI (Un A B) P x (∧ₑ₂ hx) (UnI2 x A B (∧ₑ₁ hx)))))
end;

opaque symbol ball_UN (A : τ ι) (B : τ ι → τ ι) (P : τ ι → Prop) :
  π (Ball (Union (RepFun A B)) P ⇔ Ball A (λ x, Ball (B x) P)) ≔
begin
  assume A B P;
  refine ∧ᵢ (λ h x hx z hz, h z (UN_I x z A B hx hz))
       (λ h z hz, UN_E z A B (P z) hz (λ x hx hzx, h x hx z hzx))
end;

opaque symbol bex_UN (A : τ ι) (B : τ ι → τ ι) (P : τ ι → Prop) :
  π (Bex (Union (RepFun A B)) P ⇔ Bex A (λ x, Bex (B x) P)) ≔
begin
  assume A B P;
  refine ∧ᵢ (λ h, ∃ₑ h (λ z hz, UN_E z A B (Bex A (λ x, Bex (B x) P)) (∧ₑ₁ hz)
                     (λ x hx hzx, bexI A (λ x, Bex (B x) P) x (bexI (B x) P z (∧ₑ₂ hz) hzx) hx)))
       (λ h, ∃ₑ h (λ x hx, ∃ₑ (∧ₑ₂ hx) (λ z hz,
                     bexI (Union (RepFun A B)) P z (∧ₑ₂ hz) (UN_I x z A B (∧ₑ₁ hx) (∧ₑ₁ hz)))))
end;

// ===========================================================================
// Converse of a Relation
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

// NOTE: Isabelle's converseE_ex is an elimination rule; this ∃-valued form is
// the port's historical shape (used by many modules).  The Isabelle-shaped
// rule is the private converseE_h below.
opaque symbol converseE_ex (z r : τ ι) :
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

opaque symbol converseE (yx r : τ ι) (P : Prop) :
  π (yx ∈ converse r) →
  (Π (x y : τ ι), π (yx = Pair y x) → π (Pair x y ∈ r) → π P) → π P ≔
begin
  assume yx r P h hP;
  refine ∃ₑ (converseE_ex yx r h) _; assume y hy;
  refine ∃ₑ hy _; assume x hx;
  refine hP x y (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

// Isabelle converseE_ex:  ⟦yx ∈ converse(r); ⋀x y.⟦yx=⟨y,x⟩; ⟨x,y⟩∈r⟧ ⟹ P⟧ ⟹ P
private opaque symbol converseE_h (yx r : τ ι) (P : Prop) :
  π (yx ∈ converse r) →
  (Π (x y : τ ι), π (yx = Pair y x) → π (Pair x y ∈ r) → π P) → π P ≔
begin
  assume yx r P;
  refine λ h k, ∃ₑ (converseE_ex yx r h) (λ y hy, ∃ₑ hy (λ x hx, k x y (∧ₑ₁ hx) (∧ₑ₂ hx)))
end;

opaque symbol converseD (a b r : τ ι) :
  π (Pair a b ∈ converse r) → π (Pair b a ∈ r) ≔
begin
  assume a b r h;
  refine ∃ₑ (converseE_ex (Pair a b) r h) _; assume x hx;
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

opaque symbol converse_type (r A B : τ ι) :
  π (r ⊆ cart_prod A B) → π (converse r ⊆ cart_prod B A) ≔
begin
  assume r A B h z hz;
  refine converseE_h z r _ hz _;
  assume x y he hxy;
  have hS : π (x ∈ A ∧ y ∈ B) { refine ∧ₑ₁ (Sigma_iff_h x y A (λ _, B)) (h (Pair x y) hxy) };
  rewrite he;
  refine SigmaI y x B (λ _, A) (∧ₑ₂ hS) (∧ₑ₁ hS)
end;

opaque symbol converse_prod (A B : τ ι) :
  π (converse (cart_prod A B) = cart_prod B A) ≔
begin
  assume A B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { refine converse_type (cart_prod A B) A B (subset_refl (cart_prod A B)) z }
  { assume hz;
    refine SigmaE_h z B (λ _, A) _ hz _;
    assume x y hx hy he;
    rewrite he;
    refine converseI y x (cart_prod A B) (SigmaI y x A (λ _, B) hy hx) }
end;

opaque symbol converse_empty : π (converse empty = empty) ≔
begin
  refine equals0I (converse empty)
      (λ z hz, converseE_h z empty ⊥ hz (λ x y _ hxy, not_mem_empty (Pair x y) hxy))
end;

opaque symbol converse_subset_iff (A X : τ ι) (Y : τ ι → τ ι) (B : τ ι) :
  π (A ⊆ Sigma X Y) → π ((converse A ⊆ converse B) ⇔ (A ⊆ B)) ≔
begin
  assume A X Y B hA;
  apply ∧ᵢ
  { assume hc z hz;
    refine SigmaE_h z X Y _ (hA z hz) _;
    assume x y hx hy he;
    have hxy : π (Pair x y ∈ A) { refine ind_eq (eq_sym he) (λ w, w ∈ A) hz };
    rewrite he;
    refine converseD y x B (hc (Pair y x) (converseI x y A hxy)) }
  { assume hAB z hz;
    refine converseE_h z A _ hz _;
    assume x y he hxy;
    rewrite he;
    refine converseI x y B (hAB (Pair x y) hxy) }
end;

// ===========================================================================
// Finite Set Constructions Using cons
// ===========================================================================

opaque symbol cons_subsetI (a C B : τ ι) :
  π (a ∈ C) → π (B ⊆ C) → π (cons a B ⊆ C) ≔
begin
  assume a C B;
  refine λ ha hB x hx, consE_h x a B (x ∈ C) hx (λ e, ind_eq e (λ w, w ∈ C) ha) (λ h, hB x h)
end;

opaque symbol subset_consI (B a : τ ι) : π (B ⊆ cons a B) ≔
begin
  assume B a;
  refine λ x hx, consI2 x a B hx
end;

opaque symbol cons_subset_iff (a B C : τ ι) :
  π ((cons a B ⊆ C) ⇔ (a ∈ C ∧ B ⊆ C)) ≔
begin
  assume a B C;
  refine ∧ᵢ (λ h, ∧ᵢ (h a (consI1 a B)) (λ x hx, h x (consI2 x a B hx)))
       (λ h, cons_subsetI a C B (∧ₑ₁ h) (∧ₑ₂ h))
end;

// lemmas cons_subsetE = cons_subset_iff [THEN iffD1, THEN conjE]
//   ⟦cons(a,B) ⊆ C; ⟦a ∈ C; B ⊆ C⟧ ⟹ R⟧ ⟹ R
opaque symbol cons_subsetE (a B C : τ ι) (R : Prop) :
  π (cons a B ⊆ C) → (π (a ∈ C) → π (B ⊆ C) → π R) → π R ≔
begin
  assume a B C R;
  refine λ h k, k (h a (consI1 a B)) (λ x hx, h x (consI2 x a B hx))
end;

opaque symbol subset_empty_iff (A : τ ι) : π ((A ⊆ empty) ⇔ (A = empty)) ≔
begin
  assume A;
  refine ∧ᵢ (subset_empty A) (λ e, ind_eq e (λ w, w ⊆ empty) (subset_refl empty))
end;

opaque symbol subset_cons_iff (C a B : τ ι) :
  π ((C ⊆ cons a B) ⇔ (C ⊆ B ∨ (a ∈ C ∧ Diff C (singleton a) ⊆ B))) ≔
begin
  assume C a B;
  apply ∧ᵢ
  { assume h;
    refine ∨ₑ (em (a ∈ C)) _ _
    { assume ha;
      refine ∨ᵢ₂ (∧ᵢ ha _);
      assume x hx;
      refine consE_h x a B _ (h x (DiffD1 x C (singleton a) hx)) _ (λ hb, hb);
      assume e;
      refine ⊥ₑ (DiffD2 x C (singleton a) hx (∧ₑ₂ (singleton_iff x a) e)) }
    { assume hna;
      refine ∨ᵢ₁ _;
      assume x hx;
      refine consE_h x a B _ (h x hx) _ (λ hb, hb);
      assume e;
      refine ⊥ₑ (hna (ind_eq (eq_sym e) (λ w, w ∈ C) hx)) } }
  { assume h x hx;
    refine ∨ₑ h _ _
    { assume hCB; refine consI2 x a B (hCB x hx) }
    { assume h2;
      refine ∨ₑ (em (x = a)) _ _
      { assume e; rewrite e; refine consI1 a B }
      { assume hne;
        refine consI2 x a B (∧ₑ₂ h2 x (DiffI x C (singleton a) hx _));
        assume hs; refine hne (singletonD x a hs) } } }
end;

opaque symbol cons_eq (a B : τ ι) : π (Un (singleton a) B = cons a B) ≔
begin
  assume a B;
  refine equality_iffI (Un (singleton a) B) (cons a B) (λ x,
      ∧ᵢ (λ h, UnE_h x (singleton a) B (x ∈ cons a B) h
              (λ h1, ind_eq (singletonD x a h1) (λ w, w ∈ cons a B) (consI1 a B))
              (λ h2, consI2 x a B h2))
         (λ h, consE_h x a B (x ∈ Un (singleton a) B) h
              (λ e, UnI1 x (singleton a) B (ind_eq e (λ w, w ∈ singleton a) (singletonI a)))
              (λ h2, UnI2 x (singleton a) B h2)))
end;

opaque symbol cons_commute (a b C : τ ι) :
  π (cons a (cons b C) = cons b (cons a C)) ≔
begin
  assume a b C;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume h;
    refine consE_h x a (cons b C) _ h _ _
    { assume e; rewrite e; refine consI2 a b (cons a C) (consI1 a C) }
    { assume h2;
      refine consE_h x b C _ h2 _ _
      { assume e; rewrite e; refine consI1 b (cons a C) }
      { assume h3; refine consI2 x b (cons a C) (consI2 x a C h3) } } }
  { assume h;
    refine consE_h x b (cons a C) _ h _ _
    { assume e; rewrite e; refine consI2 b a (cons b C) (consI1 b C) }
    { assume h2;
      refine consE_h x a C _ h2 _ _
      { assume e; rewrite e; refine consI1 a (cons b C) }
      { assume h3; refine consI2 x a (cons b C) (consI2 x b C h3) } } }
end;

opaque symbol cons_absorb (a B : τ ι) : π (a ∈ B) → π (cons a B = B) ≔
begin
  assume a B;
  refine λ ha, equality_iffI (cons a B) B (λ x,
      ∧ᵢ (λ h, consE_h x a B (x ∈ B) h (λ e, ind_eq e (λ w, w ∈ B) ha) (λ h2, h2))
         (λ h, consI2 x a B h))
end;

opaque symbol cons_Diff (a B : τ ι) :
  π (a ∈ B) → π (cons a (Diff B (singleton a)) = B) ≔
begin
  assume a B ha;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume h;
    refine consE_h x a (Diff B (singleton a)) _ h _ _
    { assume e; rewrite e; refine ha }
    { assume h2; refine DiffD1 x B (singleton a) h2 } }
  { assume h;
    refine ∨ₑ (em (x = a)) _ _
    { assume e; rewrite e; refine consI1 a (Diff B (singleton a)) }
    { assume hne;
      refine consI2 x a (Diff B (singleton a)) (DiffI x B (singleton a) h _);
      assume hs; refine hne (singletonD x a hs) } }
end;

opaque symbol Diff_cons_eq (a B C : τ ι) :
  π (Diff (cons a B) C = If (a ∈ C) (Diff B C) (cons a (Diff B C))) ≔
begin
  assume a B C;
  refine ∨ₑ (em (a ∈ C)) _ _
  { assume ha;
    rewrite (if_P (a ∈ C) (Diff B C) (cons a (Diff B C)) ha);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h;
      refine consE_h x a B _ (DiffD1 x (cons a B) C h) _ _
      { assume e; refine ⊥ₑ (DiffD2 x (cons a B) C h (ind_eq e (λ w, w ∈ C) ha)) }
      { assume hB; refine DiffI x B C hB (DiffD2 x (cons a B) C h) } }
    { assume h;
      refine DiffI x (cons a B) C (consI2 x a B (DiffD1 x B C h)) (DiffD2 x B C h) } }
  { assume hna;
    rewrite (if_not_P (a ∈ C) (Diff B C) (cons a (Diff B C)) hna);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h;
      refine consE_h x a B _ (DiffD1 x (cons a B) C h) _ _
      { assume e; rewrite e; refine consI1 a (Diff B C) }
      { assume hB; refine consI2 x a (Diff B C) (DiffI x B C hB (DiffD2 x (cons a B) C h)) } }
    { assume h;
      refine consE_h x a (Diff B C) _ h _ _
      { assume e; rewrite e; refine DiffI a (cons a B) C (consI1 a B) hna }
      { assume h2;
        refine DiffI x (cons a B) C (consI2 x a B (DiffD1 x B C h2)) (DiffD2 x B C h2) } } }
end;

opaque symbol equal_singleton (a C b : τ ι) :
  π (a ∈ C) → (Π (y : τ ι), π (y ∈ C) → π (y = b)) → π (C = singleton b) ≔
begin
  assume a C b;
  refine λ ha h, equality_iffI C (singleton b) (λ x,
      ∧ᵢ (λ hx, ∧ₑ₂ (singleton_iff x b) (h x hx))
         (λ hx, ind_eq (singletonD x b hx) (λ w, w ∈ C)
                  (ind_eq (eq_sym (h a ha)) (λ w, w ∈ C) ha)))
end;

// isa: @111
opaque symbol cons_idem (a B : τ ι) : π (cons a (cons a B) = cons a B) ≔
begin
  assume a B;
  refine cons_absorb a (cons a B) (consI1 a B)
end;

// (singletons)

opaque symbol singleton_subsetD (a C : τ ι) : π (singleton a ⊆ C) → π (a ∈ C) ≔
begin
  assume a C;
  refine λ h, h a (singletonI a)
end;

// (succ)

opaque symbol subset_succI (i : τ ι) : π (i ⊆ succ i) ≔
begin
  assume i;
  refine λ x hx, succI2 x i hx
end;

opaque symbol succ_subsetI (i j : τ ι) :
  π (i ∈ j) → π (i ⊆ j) → π (succ i ⊆ j) ≔
begin
  assume i j;
  refine λ hi hsub x hx, ∨ₑ (∧ₑ₁ (succ_iff x i) hx)
      (λ e, ind_eq e (λ w, w ∈ j) hi) (λ h, hsub x h)
end;

opaque symbol succ_subsetE (i j : τ ι) (P : Prop) :
  π (succ i ⊆ j) → (π (i ∈ j) → π (i ⊆ j) → π P) → π P ≔
begin
  assume i j P;
  refine λ h k, k (h i (succI1 i)) (λ x hx, h x (succI2 x i hx))
end;

opaque symbol succ_subset_iff (a B : τ ι) :
  π ((succ a ⊆ B) ⇔ (a ⊆ B ∧ a ∈ B)) ≔
begin
  assume a B;
  refine ∧ᵢ (λ h, ∧ᵢ (λ x hx, h x (succI2 x a hx)) (h a (succI1 a)))
       (λ h, succ_subsetI a B (∧ₑ₂ h) (∧ₑ₁ h))
end;

// ===========================================================================
// Binary Intersection
// ===========================================================================

// (Intersection is the greatest lower bound of two sets)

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

// C ⊆ A → C ⊆ B → C ⊆ A ∩ B
opaque symbol Int_greatest (A B C : τ ι) :
  π (C ⊆ A) → π (C ⊆ B) → π (C ⊆ Int A B) ≔
begin
  assume A B C hCA hCB x hx;
  refine IntI x A B (hCA x hx) (hCB x hx)
end;

opaque symbol Int_subset_iff (C A B : τ ι) :
  π ((C ⊆ Int A B) ⇔ (C ⊆ A ∧ C ⊆ B)) ≔
begin
  assume C A B;
  refine ∧ᵢ (λ h, ∧ᵢ (λ x hx, IntD1 x A B (h x hx)) (λ x hx, IntD2 x A B (h x hx)))
       (λ h, Int_greatest A B C (∧ₑ₁ h) (∧ₑ₂ h))
end;

opaque symbol Int_cons (a B C : τ ι) : π (Int (cons a B) C ⊆ cons a (Int B C)) ≔
begin
  assume a B C;
  refine λ x hx, consE_h x a B (x ∈ cons a (Int B C)) (IntD1 x (cons a B) C hx)
      (λ e, ind_eq e (λ w, w ∈ cons a (Int B C)) (consI1 a (Int B C)))
      (λ hB, consI2 x a (Int B C) (IntI x B C hB (IntD2 x (cons a B) C hx)))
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

opaque symbol Int_left_absorb (A B : τ ι) : π (Int A (Int A B) = Int A B) ≔
begin
  assume A B;
  refine equality_iffI (Int A (Int A B)) (Int A B) (λ x,
      ∧ᵢ (λ h, IntD2 x A (Int A B) h)
         (λ h, IntI x A (Int A B) (IntD1 x A B h) h))
end;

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

opaque symbol Int_left_commute (A B C : τ ι) :
  π (Int A (Int B C) = Int B (Int A C)) ≔
begin
  assume A B C;
  refine equality_iffI (Int A (Int B C)) (Int B (Int A C)) (λ x,
      ∧ᵢ (λ h, IntI x B (Int A C) (IntD1 x B C (IntD2 x A (Int B C) h))
                 (IntI x A C (IntD1 x A (Int B C) h) (IntD2 x B C (IntD2 x A (Int B C) h))))
         (λ h, IntI x A (Int B C) (IntD1 x A C (IntD2 x B (Int A C) h))
                 (IntI x B C (IntD1 x B (Int A C) h) (IntD2 x A C (IntD2 x B (Int A C) h)))))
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

opaque symbol Int_absorb1 (B A : τ ι) : π (B ⊆ A) → π (Int A B = B) ≔
begin
  assume B A;
  refine λ h, equality_iffI (Int A B) B (λ x,
      ∧ᵢ (λ hx, IntD2 x A B hx) (λ hx, IntI x A B (h x hx) hx))
end;

opaque symbol Int_absorb2 (A B : τ ι) : π (A ⊆ B) → π (Int A B = A) ≔
begin
  assume A B;
  refine λ h, equality_iffI (Int A B) A (λ x,
      ∧ᵢ (λ hx, IntD1 x A B hx) (λ hx, IntI x A B hx (h x hx)))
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
    have hdisj : π (x ∈ B ∨ x ∈ C) { refine UnD x B C hBC };
    refine ∨ₑ hdisj _ _
    { assume hB; refine UnI1 x (Int A B) (Int A C) (IntI x A B hA hB) }
    { assume hC; refine UnI2 x (Int A B) (Int A C) (IntI x A C hA hC) } }
  { assume h;
    have hdisj : π (x ∈ Int A B ∨ x ∈ Int A C) { refine UnD x (Int A B) (Int A C) h };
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

opaque symbol Int_Un_distrib2 (B C A : τ ι) :
  π (Int (Un B C) A = Un (Int B A) (Int C A)) ≔
begin
  assume B C A;
  refine equality_iffI (Int (Un B C) A) (Un (Int B A) (Int C A)) (λ x,
      ∧ᵢ (λ h, UnE_h x B C (x ∈ Un (Int B A) (Int C A)) (IntD1 x (Un B C) A h)
                 (λ hB, UnI1 x (Int B A) (Int C A) (IntI x B A hB (IntD2 x (Un B C) A h)))
                 (λ hC, UnI2 x (Int B A) (Int C A) (IntI x C A hC (IntD2 x (Un B C) A h))))
         (λ h, UnE_h x (Int B A) (Int C A) (x ∈ Int (Un B C) A) h
                 (λ h1, IntI x (Un B C) A (UnI1 x B C (IntD1 x B A h1)) (IntD2 x B A h1))
                 (λ h2, IntI x (Un B C) A (UnI2 x B C (IntD1 x C A h2)) (IntD2 x C A h2))))
end;

opaque symbol subset_Int_iff (A B : τ ι) : π ((A ⊆ B) ⇔ (Int A B = A)) ≔
begin
  assume A B;
  refine ∧ᵢ (Int_absorb2 A B)
       (λ e x hx, IntD2 x A B (ind_eq e (λ w, x ∈ w) hx))
end;

opaque symbol subset_Int_iff2 (A B : τ ι) : π ((A ⊆ B) ⇔ (Int B A = A)) ≔
begin
  assume A B;
  refine ∧ᵢ (Int_absorb1 A B)
       (λ e x hx, IntD1 x B A (ind_eq e (λ w, x ∈ w) hx))
end;

opaque symbol Int_Diff_eq (C A B : τ ι) :
  π (C ⊆ A) → π (Int (Diff A B) C = Diff C B) ≔
begin
  assume C A B;
  refine λ h, equality_iffI (Int (Diff A B) C) (Diff C B) (λ x,
      ∧ᵢ (λ hx, DiffI x C B (IntD2 x (Diff A B) C hx) (DiffD2 x A B (IntD1 x (Diff A B) C hx)))
         (λ hx, IntI x (Diff A B) C (DiffI x A B (h x (DiffD1 x C B hx)) (DiffD2 x C B hx))
                  (DiffD1 x C B hx)))
end;

opaque symbol Int_cons_left (a A B : τ ι) :
  π (Int (cons a A) B = If (a ∈ B) (cons a (Int A B)) (Int A B)) ≔
begin
  assume a A B;
  refine ∨ₑ (em (a ∈ B)) _ _
  { assume ha;
    rewrite (if_P (a ∈ B) (cons a (Int A B)) (Int A B) ha);
    refine equality_iffI _ _ (λ x, ∧ᵢ (Int_cons a A B x) _);
    assume h;
    refine consE_h x a (Int A B) _ h _ _
    { assume e; rewrite e; refine IntI a (cons a A) B (consI1 a A) ha }
    { assume h2; refine IntI x (cons a A) B (consI2 x a A (IntD1 x A B h2)) (IntD2 x A B h2) } }
  { assume hna;
    rewrite (if_not_P (a ∈ B) (cons a (Int A B)) (Int A B) hna);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h;
      refine consE_h x a A _ (IntD1 x (cons a A) B h) _ _
      { assume e; refine ⊥ₑ (hna (ind_eq (eq_sym e) (λ w, w ∈ B) (IntD2 x (cons a A) B h))) }
      { assume hA; refine IntI x A B hA (IntD2 x (cons a A) B h) } }
    { assume h; refine IntI x (cons a A) B (consI2 x a A (IntD1 x A B h)) (IntD2 x A B h) } }
end;

opaque symbol Int_cons_right (A a B : τ ι) :
  π (Int A (cons a B) = If (a ∈ A) (cons a (Int A B)) (Int A B)) ≔
begin
  assume A a B;
  rewrite (Int_commute A (cons a B));
  rewrite (Int_cons_left a B A);
  rewrite (Int_commute B A);
  reflexivity
end;

opaque symbol cons_Int_distrib (x A B : τ ι) :
  π (cons x (Int A B) = Int (cons x A) (cons x B)) ≔
begin
  assume x A B;
  refine equality_iffI _ _ (λ w, ∧ᵢ _ _)
  { assume h;
    refine consE_h w x (Int A B) _ h _ _
    { assume e; rewrite e; refine IntI x (cons x A) (cons x B) (consI1 x A) (consI1 x B) }
    { assume h2;
      refine IntI w (cons x A) (cons x B) (consI2 w x A (IntD1 w A B h2))
        (consI2 w x B (IntD2 w A B h2)) } }
  { assume h;
    refine consE_h w x A _ (IntD1 w (cons x A) (cons x B) h) _ _
    { assume e; rewrite e; refine consI1 x (Int A B) }
    { assume hA;
      refine consE_h w x B _ (IntD2 w (cons x A) (cons x B) h) _ _
      { assume e; rewrite e; refine consI1 x (Int A B) }
      { assume hB; refine consI2 w x (Int A B) (IntI w A B hA hB) } } }
end;

// ===========================================================================
// Binary Union
// ===========================================================================

// (Union is the least upper bound of two sets)

opaque symbol Un_subset_iff (A B C : τ ι) :
  π ((Un A B ⊆ C) ⇔ (A ⊆ C ∧ B ⊆ C)) ≔
begin
  assume A B C;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ (λ x hx, h x (UnI1 x A B hx)) (λ x hx, h x (UnI2 x A B hx)) }
  { assume h x hx;
    refine UnE_h x A B _ hx (λ hA, ∧ₑ₁ h x hA) (λ hB, ∧ₑ₂ h x hB) }
end;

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

// A ⊆ C → B ⊆ C → A ∪ B ⊆ C
opaque symbol Un_least (A B C : τ ι) :
  π (A ⊆ C) → π (B ⊆ C) → π (Un A B ⊆ C) ≔
begin
  assume A B C hAC hBC x hx;
  have hdisj : π (x ∈ A ∨ x ∈ B) { refine UnD x A B hx };
  refine ∨ₑ hdisj _ _
  { assume hA; refine hAC x hA }
  { assume hB; refine hBC x hB }
end;

// cons_Un_distrib: cons(x,y) ∪ c = cons(x, y ∪ c)   (port name; = Un_cons)
opaque symbol cons_Un_distrib (x y c : τ ι) :
  π (Un (cons x y) c = cons x (Un y c)) ≔
begin
  assume x y c;
  refine equality_iffI (Un (cons x y) c) (cons x (Un y c)) _;
  assume w;
  apply ∧ᵢ
  { assume hw;
    refine ∨ₑ (UnD w (cons x y) c hw) _ _
    { assume hcons;
      refine ∨ₑ (∧ₑ₁ (cons_iff w x y) hcons) _ _
      { assume hwx; rewrite hwx; refine consI1 x (Un y c) }
      { assume hwy; refine consI2 w x (Un y c) (UnI1 w y c hwy) } }
    { assume hwc; refine consI2 w x (Un y c) (UnI2 w y c hwc) } }
  { assume hw;
    refine ∨ₑ (∧ₑ₁ (cons_iff w x (Un y c)) hw) _ _
    { assume hwx; rewrite hwx; refine UnI1 x (cons x y) c (consI1 x y) }
    { assume hwUn;
      refine ∨ₑ (UnD w y c hwUn) _ _
      { assume hwy; refine UnI1 w (cons x y) c (consI2 w x y hwy) }
      { assume hwc; refine UnI2 w (cons x y) c hwc } } }
end;

opaque symbol Un_cons (a B C : τ ι) : π (Un (cons a B) C = cons a (Un B C)) ≔
begin
  assume a B C;
  refine cons_Un_distrib a B C
end;

// A ∪ A = A
opaque symbol Un_absorb (A : τ ι) : π (Un A A = A) ≔
begin
  assume A;
  refine equality_iffI (Un A A) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ A) { refine UnD x A A h };
    refine ∨ₑ hdisj _ _
    { assume hA; apply hA }
    { assume hA; apply hA } }
  { assume h; refine UnI1 x A A h }
end;

opaque symbol Un_left_absorb (A B : τ ι) : π (Un A (Un A B) = Un A B) ≔
begin
  assume A B;
  refine equality_iffI (Un A (Un A B)) (Un A B) (λ x,
      ∧ᵢ (λ h, UnE_h x A (Un A B) (x ∈ Un A B) h (λ hA, UnI1 x A B hA) (λ h2, h2))
         (λ h, UnI2 x A (Un A B) h))
end;

// A ∪ B = B ∪ A
opaque symbol Un_commute (A B : τ ι) : π (Un A B = Un B A) ≔
begin
  assume A B;
  refine equality_iffI (Un A B) (Un B A) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ B) { refine UnD x A B h };
    refine ∨ₑ hdisj _ _
    { assume hA; refine UnI2 x B A hA }
    { assume hB; refine UnI1 x B A hB } }
  { assume h;
    have hdisj : π (x ∈ B ∨ x ∈ A) { refine UnD x B A h };
    refine ∨ₑ hdisj _ _
    { assume hB; refine UnI2 x A B hB }
    { assume hA; refine UnI1 x A B hA } }
end;

opaque symbol Un_left_commute (A B C : τ ι) :
  π (Un A (Un B C) = Un B (Un A C)) ≔
begin
  assume A B C;
  refine equality_iffI (Un A (Un B C)) (Un B (Un A C)) (λ x,
      ∧ᵢ (λ h, UnE_h x A (Un B C) (x ∈ Un B (Un A C)) h
                 (λ hA, UnI2 x B (Un A C) (UnI1 x A C hA))
                 (λ h2, UnE_h x B C (x ∈ Un B (Un A C)) h2
                          (λ hB, UnI1 x B (Un A C) hB)
                          (λ hC, UnI2 x B (Un A C) (UnI2 x A C hC))))
         (λ h, UnE_h x B (Un A C) (x ∈ Un A (Un B C)) h
                 (λ hB, UnI2 x A (Un B C) (UnI1 x B C hB))
                 (λ h2, UnE_h x A C (x ∈ Un A (Un B C)) h2
                          (λ hA, UnI1 x A (Un B C) hA)
                          (λ hC, UnI2 x A (Un B C) (UnI2 x B C hC)))))
end;

// (A ∪ B) ∪ C = A ∪ (B ∪ C)
opaque symbol Un_assoc (A B C : τ ι) : π (Un (Un A B) C = Un A (Un B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Un (Un A B) C) (Un A (Un B C)) _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have h1 : π (x ∈ Un A B ∨ x ∈ C) { refine UnD x (Un A B) C h };
    refine ∨ₑ h1 _ _
    { assume hAB;
      have h2 : π (x ∈ A ∨ x ∈ B) { refine UnD x A B hAB };
      refine ∨ₑ h2 _ _
      { assume hA; refine UnI1 x A (Un B C) hA }
      { assume hB; refine UnI2 x A (Un B C) (UnI1 x B C hB) } }
    { assume hC; refine UnI2 x A (Un B C) (UnI2 x B C hC) } }
  { assume h;
    have h1 : π (x ∈ A ∨ x ∈ Un B C) { refine UnD x A (Un B C) h };
    refine ∨ₑ h1 _ _
    { assume hA; refine UnI1 x (Un A B) C (UnI1 x A B hA) }
    { assume hBC;
      have h2 : π (x ∈ B ∨ x ∈ C) { refine UnD x B C hBC };
      refine ∨ₑ h2 _ _
      { assume hB; refine UnI1 x (Un A B) C (UnI2 x A B hB) }
      { assume hC; refine UnI2 x (Un A B) C hC } } }
end;

opaque symbol Un_absorb1 (A B : τ ι) : π (A ⊆ B) → π (Un A B = B) ≔
begin
  assume A B;
  refine λ h, equality_iffI (Un A B) B (λ x,
      ∧ᵢ (λ hx, UnE_h x A B (x ∈ B) hx (λ hA, h x hA) (λ hB, hB))
         (λ hx, UnI2 x A B hx))
end;

opaque symbol Un_absorb2 (B A : τ ι) : π (B ⊆ A) → π (Un A B = A) ≔
begin
  assume B A;
  refine λ h, equality_iffI (Un A B) A (λ x,
      ∧ᵢ (λ hx, UnE_h x A B (x ∈ A) hx (λ hA, hA) (λ hB, h x hB))
         (λ hx, UnI1 x A B hx))
end;

opaque symbol Un_Int_distrib (A B C : τ ι) :
  π (Un (Int A B) C = Int (Un A C) (Un B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Un (Int A B) C) (Int (Un A C) (Un B C)) (λ x,
      ∧ᵢ (λ h, UnE_h x (Int A B) C (x ∈ Int (Un A C) (Un B C)) h
                 (λ h1, IntI x (Un A C) (Un B C) (UnI1 x A C (IntD1 x A B h1))
                          (UnI1 x B C (IntD2 x A B h1)))
                 (λ hC, IntI x (Un A C) (Un B C) (UnI2 x A C hC) (UnI2 x B C hC)))
         (λ h, UnE_h x A C (x ∈ Un (Int A B) C) (IntD1 x (Un A C) (Un B C) h)
                 (λ hA, UnE_h x B C (x ∈ Un (Int A B) C) (IntD2 x (Un A C) (Un B C) h)
                          (λ hB, UnI1 x (Int A B) C (IntI x A B hA hB))
                          (λ hC, UnI2 x (Int A B) C hC))
                 (λ hC, UnI2 x (Int A B) C hC)))
end;

opaque symbol subset_Un_iff (A B : τ ι) : π ((A ⊆ B) ⇔ (Un A B = B)) ≔
begin
  assume A B;
  refine ∧ᵢ (Un_absorb1 A B)
       (λ e x hx, ind_eq (eq_sym e) (λ w, x ∈ w) (UnI1 x A B hx))
end;

opaque symbol subset_Un_iff2 (A B : τ ι) : π ((A ⊆ B) ⇔ (Un B A = B)) ≔
begin
  assume A B;
  refine ∧ᵢ (Un_absorb2 A B)
       (λ e x hx, ind_eq (eq_sym e) (λ w, x ∈ w) (UnI2 x B A hx))
end;

// empty ∪ A = A   (port helper)
opaque symbol Un_empty_left (A : τ ι) : π (Un empty A = A) ≔
begin
  assume A;
  refine equality_iffI (Un empty A) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ empty ∨ x ∈ A) { refine UnD x empty A h };
    refine ∨ₑ hdisj _ _
    { assume he; refine ⊥ₑ (not_mem_empty x he) }
    { assume hA; apply hA } }
  { assume h; refine UnI2 x empty A h }
end;

// A ∪ empty = A   (port helper)
opaque symbol Un_empty_right (A : τ ι) : π (Un A empty = A) ≔
begin
  assume A;
  refine equality_iffI (Un A empty) A _;
  assume x;
  apply ∧ᵢ
  { assume h;
    have hdisj : π (x ∈ A ∨ x ∈ empty) { refine UnD x A empty h };
    refine ∨ₑ hdisj _ _
    { assume hA; apply hA }
    { assume he; refine ⊥ₑ (not_mem_empty x he) } }
  { assume h; refine UnI1 x A empty h }
end;

opaque symbol Un_empty (A B : τ ι) :
  π ((Un A B = empty) ⇔ (A = empty ∧ B = empty)) ≔
begin
  assume A B;
  refine ∧ᵢ (λ e, ∧ᵢ (equals0I A (λ y hy, not_mem_empty y (ind_eq (eq_sym e) (λ w, y ∈ w) (UnI1 y A B hy))))
                (equals0I B (λ y hy, not_mem_empty y (ind_eq (eq_sym e) (λ w, y ∈ w) (UnI2 y A B hy)))))
       (λ h, ind_eq (∧ₑ₁ h) (λ w, Un w B = empty)
               (ind_eq (∧ₑ₂ h) (λ w, Un empty w = empty) (Un_absorb empty)))
end;

opaque symbol Un_eq_Union (A B : τ ι) : π (Un A B = Union (cons A (singleton B))) ≔
begin
  assume A B;
  refine equality_iffI (Un A B) (Union (cons A (singleton B))) (λ x,
      ∧ᵢ (λ h, UnE_h x A B (x ∈ Union (cons A (singleton B))) h
                 (λ hA, UnionI x A (cons A (singleton B)) hA (consI1 A (singleton B)))
                 (λ hB, UnionI x B (cons A (singleton B)) hB
                          (consI2 B A (singleton B) (singletonI B))))
         (λ h, UnionE_h x (cons A (singleton B)) (x ∈ Un A B) h
                 (λ C hxC hC, consE_h C A (singleton B) (x ∈ Un A B) hC
                    (λ e, UnI1 x A B (ind_eq (eq_sym e) (λ w, x ∈ w) hxC))
                    (λ hCB, UnI2 x A B (ind_eq (eq_sym (singletonD C B hCB)) (λ w, x ∈ w) hxC)))))
end;

// ===========================================================================
// Set Difference
// ===========================================================================

opaque symbol Diff_subset (A B : τ ι) : π (Diff A B ⊆ A) ≔
begin
  assume A B;
  refine λ x hx, DiffD1 x A B hx
end;

opaque symbol Diff_contains (C A B : τ ι) :
  π (C ⊆ A) → π (Int C B = empty) → π (C ⊆ Diff A B) ≔
begin
  assume C A B;
  refine λ h1 h2 x hx, DiffI x A B (h1 x hx) (λ hB, equals0D (Int C B) x h2 (IntI x C B hx hB))
end;

opaque symbol subset_Diff_cons_iff (B A c C : τ ι) :
  π ((B ⊆ Diff A (cons c C)) ⇔ (B ⊆ Diff A C ∧ c ∉ B)) ≔
begin
  assume B A c C;
  refine ∧ᵢ (λ h, ∧ᵢ (λ x hx, DiffI x A C (DiffD1 x A (cons c C) (h x hx))
                           (λ hC, DiffD2 x A (cons c C) (h x hx) (consI2 x c C hC)))
                (λ hc, DiffD2 c A (cons c C) (h c hc) (consI1 c C)))
       (λ h x hx, DiffI x A (cons c C) (DiffD1 x A C (∧ₑ₁ h x hx))
                    (λ hcons, consE_h x c C ⊥ hcons
                       (λ e, ∧ₑ₂ h (ind_eq (eq_sym e) (λ w, w ∈ B) hx))
                       (λ hC, DiffD2 x A C (∧ₑ₁ h x hx) hC)))
end;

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

opaque symbol Diff_triv (A B : τ ι) : π (Int A B = empty) → π (Diff A B = A) ≔
begin
  assume A B;
  refine λ h, equality_iffI (Diff A B) A (λ x,
      ∧ᵢ (λ hx, DiffD1 x A B hx)
         (λ hx, DiffI x A B hx (λ hB, equals0D (Int A B) x h (IntI x A B hx hB))))
end;

opaque symbol empty_Diff (A : τ ι) : π (Diff empty A = empty) ≔
begin
  assume A;
  refine equals0I (Diff empty A) (λ y hy, not_mem_empty y (DiffD1 y empty A hy))
end;

// A \ empty = A   (port name; = Diff_0)
opaque symbol Diff_empty (A : τ ι) : π (Diff A empty = A) ≔
begin
  assume A;
  refine equality_iffI (Diff A empty) A _;
  assume x;
  apply ∧ᵢ
  { assume h; refine DiffD1 x A empty h }
  { assume h; refine DiffI x A empty h (not_mem_empty x) }
end;

opaque symbol Diff_0 (A : τ ι) : π (Diff A empty = A) ≔
begin
  assume A;
  refine Diff_empty A
end;

opaque symbol Diff_eq_0_iff (A B : τ ι) : π ((Diff A B = empty) ⇔ (A ⊆ B)) ≔
begin
  assume A B;
  refine ∧ᵢ (λ e x hx, ∨ₑ (em (x ∈ B)) (λ h, h)
                    (λ hn, ⊥ₑ (equals0D (Diff A B) x e (DiffI x A B hx hn))))
       (λ h, equals0I (Diff A B) (λ y hy, DiffD2 y A B hy (h y (DiffD1 y A B hy))))
end;

opaque symbol Diff_cons (A a B : τ ι) :
  π (Diff A (cons a B) = Diff (Diff A B) (singleton a)) ≔
begin
  assume A a B;
  refine equality_iffI (Diff A (cons a B)) (Diff (Diff A B) (singleton a)) (λ x,
      ∧ᵢ (λ h, DiffI x (Diff A B) (singleton a)
                 (DiffI x A B (DiffD1 x A (cons a B) h)
                    (λ hB, DiffD2 x A (cons a B) h (consI2 x a B hB)))
                 (λ hs, DiffD2 x A (cons a B) h
                    (ind_eq (singletonD x a hs) (λ w, w ∈ cons a B) (consI1 a B))))
         (λ h, DiffI x A (cons a B) (DiffD1 x A B (DiffD1 x (Diff A B) (singleton a) h))
                 (λ hc, consE_h x a B ⊥ hc
                    (λ e, DiffD2 x (Diff A B) (singleton a) h
                            (ind_eq e (λ w, w ∈ singleton a) (singletonI a)))
                    (λ hB, DiffD2 x A B (DiffD1 x (Diff A B) (singleton a) h) hB))))
end;

opaque symbol Diff_cons2 (A a B : τ ι) :
  π (Diff A (cons a B) = Diff (Diff A (singleton a)) B) ≔
begin
  assume A a B;
  refine equality_iffI (Diff A (cons a B)) (Diff (Diff A (singleton a)) B) (λ x,
      ∧ᵢ (λ h, DiffI x (Diff A (singleton a)) B
                 (DiffI x A (singleton a) (DiffD1 x A (cons a B) h)
                    (λ hs, DiffD2 x A (cons a B) h
                       (ind_eq (singletonD x a hs) (λ w, w ∈ cons a B) (consI1 a B))))
                 (λ hB, DiffD2 x A (cons a B) h (consI2 x a B hB)))
         (λ h, DiffI x A (cons a B) (DiffD1 x A (singleton a) (DiffD1 x (Diff A (singleton a)) B h))
                 (λ hc, consE_h x a B ⊥ hc
                    (λ e, DiffD2 x A (singleton a) (DiffD1 x (Diff A (singleton a)) B h)
                            (ind_eq e (λ w, w ∈ singleton a) (singletonI a)))
                    (λ hB, DiffD2 x (Diff A (singleton a)) B h hB))))
end;

opaque symbol Diff_disjoint (A B : τ ι) : π (Int A (Diff B A) = empty) ≔
begin
  assume A B;
  refine equals0I (Int A (Diff B A))
      (λ y hy, DiffD2 y B A (IntD2 y A (Diff B A) hy) (IntD1 y A (Diff B A) hy))
end;

opaque symbol Diff_partition (A B : τ ι) : π (A ⊆ B) → π (Un A (Diff B A) = B) ≔
begin
  assume A B;
  refine λ h, equality_iffI (Un A (Diff B A)) B (λ x,
      ∧ᵢ (λ hx, UnE_h x A (Diff B A) (x ∈ B) hx (λ hA, h x hA) (λ hD, DiffD1 x B A hD))
         (λ hx, ∨ₑ (em (x ∈ A)) (λ hA, UnI1 x A (Diff B A) hA)
                  (λ hn, UnI2 x A (Diff B A) (DiffI x B A hx hn))))
end;

opaque symbol subset_Un_Diff (A B : τ ι) : π (A ⊆ Un B (Diff A B)) ≔
begin
  assume A B;
  refine λ x hx, ∨ₑ (em (x ∈ B)) (λ h, UnI1 x B (Diff A B) h)
              (λ hn, UnI2 x B (Diff A B) (DiffI x A B hx hn))
end;

// Diff_mono: A ⊆ C → D ⊆ B → A-B ⊆ C-D   (Isabelle func.thy)
opaque symbol Diff_mono (A B C D : τ ι) :
  π (A ⊆ C) → π (D ⊆ B) → π (Diff A B ⊆ Diff C D) ≔
begin
  assume A B C D hAC hDB x hx;
  have hxA : π (x ∈ A) { refine DiffD1 x A B hx };
  have hxnB : π (x ∉ B) { refine DiffD2 x A B hx };
  refine DiffI x C D (hAC x hxA) _;
  assume hxD; refine hxnB (hDB x hxD)
end;

// double_complement: A ⊆ B → B ⊆ C → B - (C - A) = A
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

opaque symbol double_complement_Un (A B : τ ι) : π (Diff (Un A B) (Diff B A) = A) ≔
begin
  assume A B;
  refine equality_iffI (Diff (Un A B) (Diff B A)) A (λ x,
      ∧ᵢ (λ h, UnE_h x A B (x ∈ A) (DiffD1 x (Un A B) (Diff B A) h) (λ hA, hA)
                 (λ hB, ∨ₑ (em (x ∈ A)) (λ hA, hA)
                          (λ hn, ⊥ₑ (DiffD2 x (Un A B) (Diff B A) h (DiffI x B A hB hn)))))
         (λ hA, DiffI x (Un A B) (Diff B A) (UnI1 x A B hA) (λ hd, DiffD2 x B A hd hA)))
end;

opaque symbol Un_Int_crazy (A B C : τ ι) :
  π (Un (Un (Int A B) (Int B C)) (Int C A) =
     Int (Int (Un A B) (Un B C)) (Un C A)) ≔
begin
  assume A B C;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume h;
    refine UnE_h x (Un (Int A B) (Int B C)) (Int C A) _ h _ _
    { assume h1;
      refine UnE_h x (Int A B) (Int B C) _ h1 _ _
      { assume hAB;
        have ha : π (x ∈ A) { refine IntD1 x A B hAB };
        have hb : π (x ∈ B) { refine IntD2 x A B hAB };
        refine IntI x (Int (Un A B) (Un B C)) (Un C A)
          (IntI x (Un A B) (Un B C) (UnI1 x A B ha) (UnI1 x B C hb)) (UnI2 x C A ha) }
      { assume hBC;
        have hb : π (x ∈ B) { refine IntD1 x B C hBC };
        have hc : π (x ∈ C) { refine IntD2 x B C hBC };
        refine IntI x (Int (Un A B) (Un B C)) (Un C A)
          (IntI x (Un A B) (Un B C) (UnI2 x A B hb) (UnI1 x B C hb)) (UnI1 x C A hc) } }
    { assume hCA;
      have hc : π (x ∈ C) { refine IntD1 x C A hCA };
      have ha : π (x ∈ A) { refine IntD2 x C A hCA };
      refine IntI x (Int (Un A B) (Un B C)) (Un C A)
        (IntI x (Un A B) (Un B C) (UnI1 x A B ha) (UnI2 x B C hc)) (UnI1 x C A hc) } }
  { assume h;
    have hAB : π (x ∈ Un A B)
      { refine IntD1 x (Un A B) (Un B C) (IntD1 x (Int (Un A B) (Un B C)) (Un C A) h) };
    have hBC : π (x ∈ Un B C)
      { refine IntD2 x (Un A B) (Un B C) (IntD1 x (Int (Un A B) (Un B C)) (Un C A) h) };
    have hCA : π (x ∈ Un C A) { refine IntD2 x (Int (Un A B) (Un B C)) (Un C A) h };
    refine UnE_h x A B _ hAB _ _
    { assume ha;
      refine ∨ₑ (em (x ∈ B)) _ _
      { assume hb;
        refine UnI1 x (Un (Int A B) (Int B C)) (Int C A)
          (UnI1 x (Int A B) (Int B C) (IntI x A B ha hb)) }
      { assume hnb;
        refine UnE_h x B C _ hBC _ _
        { assume hb; refine ⊥ₑ (hnb hb) }
        { assume hc; refine UnI2 x (Un (Int A B) (Int B C)) (Int C A) (IntI x C A hc ha) } } }
    { assume hb;
      refine UnE_h x C A _ hCA _ _
      { assume hc;
        refine UnI1 x (Un (Int A B) (Int B C)) (Int C A)
          (UnI2 x (Int A B) (Int B C) (IntI x B C hb hc)) }
      { assume ha;
        refine UnI1 x (Un (Int A B) (Int B C)) (Int C A)
          (UnI1 x (Int A B) (Int B C) (IntI x A B ha hb)) } } }
end;

opaque symbol Diff_Un (A B C : τ ι) :
  π (Diff A (Un B C) = Int (Diff A B) (Diff A C)) ≔
begin
  assume A B C;
  refine equality_iffI (Diff A (Un B C)) (Int (Diff A B) (Diff A C)) (λ x,
      ∧ᵢ (λ h, IntI x (Diff A B) (Diff A C)
                 (DiffI x A B (DiffD1 x A (Un B C) h) (λ hB, DiffD2 x A (Un B C) h (UnI1 x B C hB)))
                 (DiffI x A C (DiffD1 x A (Un B C) h) (λ hC, DiffD2 x A (Un B C) h (UnI2 x B C hC))))
         (λ h, DiffI x A (Un B C) (DiffD1 x A B (IntD1 x (Diff A B) (Diff A C) h))
                 (λ hu, UnE_h x B C ⊥ hu
                    (λ hB, DiffD2 x A B (IntD1 x (Diff A B) (Diff A C) h) hB)
                    (λ hC, DiffD2 x A C (IntD2 x (Diff A B) (Diff A C) h) hC))))
end;

opaque symbol Diff_Int (A B C : τ ι) :
  π (Diff A (Int B C) = Un (Diff A B) (Diff A C)) ≔
begin
  assume A B C;
  refine equality_iffI (Diff A (Int B C)) (Un (Diff A B) (Diff A C)) (λ x,
      ∧ᵢ (λ h, ∨ₑ (em (x ∈ B))
                 (λ hB, ∨ₑ (em (x ∈ C))
                          (λ hC, ⊥ₑ (DiffD2 x A (Int B C) h (IntI x B C hB hC)))
                          (λ hnC, UnI2 x (Diff A B) (Diff A C) (DiffI x A C (DiffD1 x A (Int B C) h) hnC)))
                 (λ hnB, UnI1 x (Diff A B) (Diff A C) (DiffI x A B (DiffD1 x A (Int B C) h) hnB)))
         (λ h, UnE_h x (Diff A B) (Diff A C) (x ∈ Diff A (Int B C)) h
                 (λ h1, DiffI x A (Int B C) (DiffD1 x A B h1) (λ hi, DiffD2 x A B h1 (IntD1 x B C hi)))
                 (λ h2, DiffI x A (Int B C) (DiffD1 x A C h2) (λ hi, DiffD2 x A C h2 (IntD2 x B C hi)))))
end;

opaque symbol Un_Diff (A B C : τ ι) :
  π (Diff (Un A B) C = Un (Diff A C) (Diff B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Diff (Un A B) C) (Un (Diff A C) (Diff B C)) (λ x,
      ∧ᵢ (λ h, UnE_h x A B (x ∈ Un (Diff A C) (Diff B C)) (DiffD1 x (Un A B) C h)
                 (λ hA, UnI1 x (Diff A C) (Diff B C) (DiffI x A C hA (DiffD2 x (Un A B) C h)))
                 (λ hB, UnI2 x (Diff A C) (Diff B C) (DiffI x B C hB (DiffD2 x (Un A B) C h))))
         (λ h, UnE_h x (Diff A C) (Diff B C) (x ∈ Diff (Un A B) C) h
                 (λ h1, DiffI x (Un A B) C (UnI1 x A B (DiffD1 x A C h1)) (DiffD2 x A C h1))
                 (λ h2, DiffI x (Un A B) C (UnI2 x A B (DiffD1 x B C h2)) (DiffD2 x B C h2))))
end;

opaque symbol Int_Diff (A B C : τ ι) :
  π (Diff (Int A B) C = Int A (Diff B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Diff (Int A B) C) (Int A (Diff B C)) (λ x,
      ∧ᵢ (λ h, IntI x A (Diff B C) (IntD1 x A B (DiffD1 x (Int A B) C h))
                 (DiffI x B C (IntD2 x A B (DiffD1 x (Int A B) C h)) (DiffD2 x (Int A B) C h)))
         (λ h, DiffI x (Int A B) C
                 (IntI x A B (IntD1 x A (Diff B C) h) (DiffD1 x B C (IntD2 x A (Diff B C) h)))
                 (DiffD2 x B C (IntD2 x A (Diff B C) h))))
end;

opaque symbol Diff_Int_distrib (C A B : τ ι) :
  π (Int C (Diff A B) = Diff (Int C A) (Int C B)) ≔
begin
  assume C A B;
  refine equality_iffI (Int C (Diff A B)) (Diff (Int C A) (Int C B)) (λ x,
      ∧ᵢ (λ h, DiffI x (Int C A) (Int C B)
                 (IntI x C A (IntD1 x C (Diff A B) h) (DiffD1 x A B (IntD2 x C (Diff A B) h)))
                 (λ hCB, DiffD2 x A B (IntD2 x C (Diff A B) h) (IntD2 x C B hCB)))
         (λ h, IntI x C (Diff A B) (IntD1 x C A (DiffD1 x (Int C A) (Int C B) h))
                 (DiffI x A B (IntD2 x C A (DiffD1 x (Int C A) (Int C B) h))
                    (λ hB, DiffD2 x (Int C A) (Int C B) h
                             (IntI x C B (IntD1 x C A (DiffD1 x (Int C A) (Int C B) h)) hB)))))
end;

opaque symbol Diff_Int_distrib2 (A B C : τ ι) :
  π (Int (Diff A B) C = Diff (Int A C) (Int B C)) ≔
begin
  assume A B C;
  refine equality_iffI (Int (Diff A B) C) (Diff (Int A C) (Int B C)) (λ x,
      ∧ᵢ (λ h, DiffI x (Int A C) (Int B C)
                 (IntI x A C (DiffD1 x A B (IntD1 x (Diff A B) C h)) (IntD2 x (Diff A B) C h))
                 (λ hBC, DiffD2 x A B (IntD1 x (Diff A B) C h) (IntD1 x B C hBC)))
         (λ h, IntI x (Diff A B) C
                 (DiffI x A B (IntD1 x A C (DiffD1 x (Int A C) (Int B C) h))
                    (λ hB, DiffD2 x (Int A C) (Int B C) h
                             (IntI x B C hB (IntD2 x A C (DiffD1 x (Int A C) (Int B C) h)))))
                 (IntD2 x A C (DiffD1 x (Int A C) (Int B C) h))))
end;

opaque symbol Un_Int_assoc_iff (A B C : τ ι) :
  π ((Un (Int A B) C = Int A (Un B C)) ⇔ (C ⊆ A)) ≔
begin
  assume A B C;
  refine ∧ᵢ (λ e x hx, IntD1 x A (Un B C) (ind_eq (eq_sym e) (λ w, x ∈ w) (UnI2 x (Int A B) C hx)))
       (λ h, equality_iffI (Un (Int A B) C) (Int A (Un B C)) (λ x,
         ∧ᵢ (λ hx, UnE_h x (Int A B) C (x ∈ Int A (Un B C)) hx
                     (λ h1, IntI x A (Un B C) (IntD1 x A B h1) (UnI1 x B C (IntD2 x A B h1)))
                     (λ hC, IntI x A (Un B C) (h x hC) (UnI2 x B C hC)))
            (λ hx, UnE_h x B C (x ∈ Un (Int A B) C) (IntD2 x A (Un B C) hx)
                     (λ hB, UnI1 x (Int A B) C (IntI x A B (IntD1 x A (Un B C) hx) hB))
                     (λ hC, UnI2 x (Int A B) C hC))))
end;

// ===========================================================================
// Big Union and Intersection
// ===========================================================================

// (Big Union is the least upper bound of a set)

opaque symbol Union_subset_iff (A C : τ ι) :
  π ((Union A ⊆ C) ⇔ Ball A (λ x, x ⊆ C)) ≔
begin
  assume A C;
  refine ∧ᵢ (λ h x hx y hy, h y (UnionI y x A hy hx))
       (λ h y hy, UnionE_h y A (y ∈ C) hy (λ B hyB hB, h B hB y hyB))
end;

opaque symbol Union_upper (B A : τ ι) : π (B ∈ A) → π (B ⊆ Union A) ≔
begin
  assume B A;
  refine λ h x hx, UnionI x B A hx h
end;

opaque symbol Union_least (A C : τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (x ⊆ C)) → π (Union A ⊆ C) ≔
begin
  assume A C;
  refine λ h y hy, UnionE_h y A (y ∈ C) hy (λ B hyB hB, h B hB y hyB)
end;

opaque symbol Union_cons (a B : τ ι) : π (Union (cons a B) = Un a (Union B)) ≔
begin
  assume a B;
  refine equality_iffI (Union (cons a B)) (Un a (Union B)) (λ x,
      ∧ᵢ (λ h, UnionE_h x (cons a B) (x ∈ Un a (Union B)) h
                 (λ D hxD hD, consE_h D a B (x ∈ Un a (Union B)) hD
                    (λ e, UnI1 x a (Union B) (ind_eq (eq_sym e) (λ w, x ∈ w) hxD))
                    (λ hDB, UnI2 x a (Union B) (UnionI x D B hxD hDB))))
         (λ h, UnE_h x a (Union B) (x ∈ Union (cons a B)) h
                 (λ ha, UnionI x a (cons a B) ha (consI1 a B))
                 (λ hU, UnionE_h x B (x ∈ Union (cons a B)) hU
                          (λ D hxD hD, UnionI x D (cons a B) hxD (consI2 D a B hD)))))
end;

opaque symbol Union_Un_distrib (A B : τ ι) :
  π (Union (Un A B) = Un (Union A) (Union B)) ≔
begin
  assume A B;
  refine equality_iffI (Union (Un A B)) (Un (Union A) (Union B)) (λ x,
      ∧ᵢ (λ h, UnionE_h x (Un A B) (x ∈ Un (Union A) (Union B)) h
                 (λ D hxD hD, UnE_h D A B (x ∈ Un (Union A) (Union B)) hD
                    (λ hA, UnI1 x (Union A) (Union B) (UnionI x D A hxD hA))
                    (λ hB, UnI2 x (Union A) (Union B) (UnionI x D B hxD hB))))
         (λ h, UnE_h x (Union A) (Union B) (x ∈ Union (Un A B)) h
                 (λ h1, UnionE_h x A (x ∈ Union (Un A B)) h1
                          (λ D hxD hD, UnionI x D (Un A B) hxD (UnI1 D A B hD)))
                 (λ h2, UnionE_h x B (x ∈ Union (Un A B)) h2
                          (λ D hxD hD, UnionI x D (Un A B) hxD (UnI2 D A B hD)))))
end;

opaque symbol Union_Int_subset (A B : τ ι) :
  π (Union (Int A B) ⊆ Int (Union A) (Union B)) ≔
begin
  assume A B;
  refine λ x hx, UnionE_h x (Int A B) (x ∈ Int (Union A) (Union B)) hx
      (λ D hxD hD, IntI x (Union A) (Union B) (UnionI x D A hxD (IntD1 D A B hD))
                     (UnionI x D B hxD (IntD2 D A B hD)))
end;

opaque symbol Union_disjoint (C A : τ ι) :
  π ((Int (Union C) A = empty) ⇔ Ball C (λ B, Int B A = empty)) ≔
begin
  assume C A;
  refine ∧ᵢ (λ e B hB, equals0I (Int B A) (λ y hy, equals0D (Int (Union C) A) y e
                     (IntI y (Union C) A (UnionI y B C (IntD1 y B A hy) hB) (IntD2 y B A hy))))
       (λ h, equals0I (Int (Union C) A) (λ y hy, UnionE_h y C ⊥ (IntD1 y (Union C) A hy)
                (λ B hyB hB, equals0D (Int B A) y (h B hB) (IntI y B A hyB (IntD2 y (Union C) A hy)))))
end;

opaque symbol Union_empty_iff (A : τ ι) :
  π ((Union A = empty) ⇔ Ball A (λ B, B = empty)) ≔
begin
  assume A;
  refine ∧ᵢ (λ e B hB, equals0I B (λ y hy, equals0D (Union A) y e (UnionI y B A hy hB)))
       (λ h, equals0I (Union A) (λ y hy, UnionE_h y A ⊥ hy
                (λ B hyB hB, equals0D B y (h B hB) hyB)))
end;

opaque symbol Int_Union2 (B A : τ ι) :
  π (Int (Union B) A = Union (RepFun B (λ C, Int C A))) ≔
begin
  assume B A;
  refine equality_iffI (Int (Union B) A) (Union (RepFun B (λ C, Int C A))) (λ x,
      ∧ᵢ (λ h, UnionE_h x B (x ∈ Union (RepFun B (λ C, Int C A))) (IntD1 x (Union B) A h)
                 (λ C hxC hC, UN_I C x B (λ C, Int C A) hC (IntI x C A hxC (IntD2 x (Union B) A h))))
         (λ h, UN_E x B (λ C, Int C A) (x ∈ Int (Union B) A) h
                 (λ C hC hxC, IntI x (Union B) A (UnionI x C B (IntD1 x C A hxC) hC)
                                (IntD2 x C A hxC))))
end;

// (Big Intersection is the greatest lower bound of a nonempty set)

opaque symbol Inter_subset_iff (A C : τ ι) :
  π (A ≠ empty) → π ((C ⊆ Inter A) ⇔ Ball A (λ x, C ⊆ x)) ≔
begin
  assume A C;
  refine λ hne, ∧ᵢ (λ h x hx y hy, InterD y x A (h y hy) hx)
              (λ h y hy, InterI y A (λ x hx, h x hx y hy) hne)
end;

opaque symbol Inter_lower (B A : τ ι) : π (B ∈ A) → π (Inter A ⊆ B) ≔
begin
  assume B A;
  refine λ h x hx, InterD x B A hx h
end;

opaque symbol Inter_greatest (A C : τ ι) :
  π (A ≠ empty) → (Π (x : τ ι), π (x ∈ A) → π (C ⊆ x)) → π (C ⊆ Inter A) ≔
begin
  assume A C;
  refine λ hne h y hy, InterI y A (λ x hx, h x hx y hy) hne
end;

// (Intersection of a family of sets)

opaque symbol INT_lower (x A : τ ι) (B : τ ι → τ ι) :
  π (x ∈ A) → π (Inter (RepFun A B) ⊆ B x) ≔
begin
  assume x A B;
  refine λ h y hy, INT_E y x A B hy h
end;

opaque symbol INT_greatest (A C : τ ι) (B : τ ι → τ ι) :
  π (A ≠ empty) → (Π (x : τ ι), π (x ∈ A) → π (C ⊆ B x)) →
  π (C ⊆ Inter (RepFun A B)) ≔
begin
  assume A C B;
  refine λ hne h y hy, INT_I y A B (λ x hx, h x hx y hy) hne
end;

opaque symbol Inter_0 : π (Inter empty = empty) ≔
begin
  refine equals0I (Inter empty) (λ y hy, ∧ₑ₂ (∧ₑ₁ (Inter_iff y empty) hy) (eq_refl empty))
end;

opaque symbol Inter_Un_subset (z A B : τ ι) :
  π (z ∈ A) → π (z ∈ B) → π (Un (Inter A) (Inter B) ⊆ Inter (Int A B)) ≔
begin
  assume z A B;
  refine λ hzA hzB x hx, InterI x (Int A B)
      (λ D hD, UnE_h x (Inter A) (Inter B) (x ∈ D) hx
                 (λ h1, InterD x D A h1 (IntD1 D A B hD))
                 (λ h2, InterD x D B h2 (IntD2 D A B hD)))
      (not_emptyI z (Int A B) (IntI z A B hzA hzB))
end;

opaque symbol Inter_Un_distrib (A B : τ ι) :
  π (A ≠ empty) → π (B ≠ empty) → π (Inter (Un A B) = Int (Inter A) (Inter B)) ≔
begin
  assume A B;
  refine λ hA hB, equality_iffI (Inter (Un A B)) (Int (Inter A) (Inter B)) (λ x,
      ∧ᵢ (λ hx, IntI x (Inter A) (Inter B)
                  (InterI x A (λ D hD, InterD x D (Un A B) hx (UnI1 D A B hD)) hA)
                  (InterI x B (λ D hD, InterD x D (Un A B) hx (UnI2 D A B hD)) hB))
         (λ hx, InterI x (Un A B)
                  (λ D hD, UnE_h D A B (x ∈ D) hD
                             (λ h1, InterD x D A (IntD1 x (Inter A) (Inter B) hx) h1)
                             (λ h2, InterD x D B (IntD2 x (Inter A) (Inter B) hx) h2))
                  (not_emptyE A (Un A B ≠ empty) hA (λ a ha, not_emptyI a (Un A B) (UnI1 a A B ha)))))
end;

opaque symbol Union_singleton (b : τ ι) : π (Union (singleton b) = b) ≔
begin
  assume b;
  refine equality_iffI (Union (singleton b)) b (λ x,
      ∧ᵢ (λ h, UnionE_h x (singleton b) (x ∈ b) h
                 (λ D hxD hD, ind_eq (eq_sym (singletonD D b hD)) (λ w, x ∈ w) hxD))
         (λ h, UnionI x b (singleton b) h (singletonI b)))
end;

opaque symbol Inter_singleton (b : τ ι) : π (Inter (singleton b) = b) ≔
begin
  assume b;
  refine equality_iffI (Inter (singleton b)) b (λ x,
      ∧ᵢ (λ h, InterD x b (singleton b) h (singletonI b))
         (λ h, InterI x (singleton b)
                 (λ D hD, ind_eq (singletonD D b hD) (λ w, x ∈ w) h)
                 (not_emptyI b (singleton b) (singletonI b))))
end;

opaque symbol Inter_cons (a B : τ ι) :
  π (Inter (cons a B) = If (B = empty) a (Int a (Inter B))) ≔
begin
  assume a B;
  refine ∨ₑ (em (B = empty)) _ _
  { assume e;
    rewrite (if_P (B = empty) a (Int a (Inter B)) e);
    rewrite e;
    refine Inter_singleton a }
  { assume hne;
    rewrite (if_not_P (B = empty) a (Int a (Inter B)) hne);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h;
      refine IntI x a (Inter B) (InterD x a (cons a B) h (consI1 a B)) _;
      refine InterI x B (λ D hD, InterD x D (cons a B) h (consI2 D a B hD)) hne }
    { assume h;
      refine InterI x (cons a B) _ (cons_not_0 a B);
      assume D hD;
      refine consE_h D a B _ hD _ _
      { assume e; rewrite e; refine IntD1 x a (Inter B) h }
      { assume hDB; refine InterD x D B (IntD2 x a (Inter B) h) hDB } } }
end;

// ===========================================================================
// Unions and Intersections of Families
// ===========================================================================

opaque symbol subset_UN_iff_eq (A I : τ ι) (B : τ ι → τ ι) :
  π ((A ⊆ Union (RepFun I B)) ⇔ (A = Union (RepFun I (λ i, Int A (B i))))) ≔
begin
  assume A I B;
  refine ∧ᵢ (λ h, equality_iffI A (Union (RepFun I (λ i, Int A (B i)))) (λ x,
               ∧ᵢ (λ hx, UN_E x I B (x ∈ Union (RepFun I (λ i, Int A (B i)))) (h x hx)
                           (λ i hi hxi, UN_I i x I (λ i, Int A (B i)) hi (IntI x A (B i) hx hxi)))
                  (λ hx, UN_E x I (λ i, Int A (B i)) (x ∈ A) hx
                           (λ i _ hxi, IntD1 x A (B i) hxi))))
       (λ e x hx, UN_E x I (λ i, Int A (B i)) (x ∈ Union (RepFun I B))
                    (ind_eq (eq_sym e) (λ w, x ∈ w) hx)
                    (λ i hi hxi, UN_I i x I B hi (IntD2 x A (B i) hxi)))
end;

opaque symbol UN_subset_iff (A : τ ι) (B : τ ι → τ ι) (C : τ ι) :
  π ((Union (RepFun A B) ⊆ C) ⇔ Ball A (λ x, B x ⊆ C)) ≔
begin
  assume A B C;
  refine ∧ᵢ (λ h x hx y hy, h y (UN_I x y A B hx hy))
       (λ h y hy, UN_E y A B (y ∈ C) hy (λ x hx hyx, h x hx y hyx))
end;

opaque symbol Union_eq_UN (A : τ ι) : π (Union A = Union (RepFun A (λ x, x))) ≔
begin
  assume A;
  refine eq_sym (feq Union (triv_RepFun A))
end;

opaque symbol Inter_eq_INT (A : τ ι) : π (Inter A = Inter (RepFun A (λ x, x))) ≔
begin
  assume A;
  refine eq_sym (feq Inter (triv_RepFun A))
end;

opaque symbol UN_0 (A : τ ι → τ ι) : π (Union (RepFun empty A) = empty) ≔
begin
  assume A;
  refine equals0I (Union (RepFun empty A)) (λ y hy, UN_E y empty A ⊥ hy (λ x hx _, not_mem_empty x hx))
end;

opaque symbol UN_singleton (A : τ ι) : π (Union (RepFun A (λ x, singleton x)) = A) ≔
begin
  assume A;
  refine equality_iffI (Union (RepFun A (λ x, singleton x))) A (λ y,
      ∧ᵢ (λ h, UN_E y A (λ x, singleton x) (y ∈ A) h
                 (λ x hx hyx, ind_eq (singletonD y x hyx) (λ w, w ∈ A) hx))
         (λ h, UN_I y y A (λ x, singleton x) h (singletonI y)))
end;

opaque symbol UN_Un (A B : τ ι) (C : τ ι → τ ι) :
  π (Union (RepFun (Un A B) C) = Un (Union (RepFun A C)) (Union (RepFun B C))) ≔
begin
  assume A B C;
  refine equality_iffI (Union (RepFun (Un A B) C)) (Un (Union (RepFun A C)) (Union (RepFun B C))) (λ x,
      ∧ᵢ (λ h, UN_E x (Un A B) C (x ∈ Un (Union (RepFun A C)) (Union (RepFun B C))) h
                 (λ i hi hxi, UnE_h i A B (x ∈ Un (Union (RepFun A C)) (Union (RepFun B C))) hi
                    (λ hA, UnI1 x (Union (RepFun A C)) (Union (RepFun B C)) (UN_I i x A C hA hxi))
                    (λ hB, UnI2 x (Union (RepFun A C)) (Union (RepFun B C)) (UN_I i x B C hB hxi))))
         (λ h, UnE_h x (Union (RepFun A C)) (Union (RepFun B C)) (x ∈ Union (RepFun (Un A B) C)) h
                 (λ h1, UN_E x A C (x ∈ Union (RepFun (Un A B) C)) h1
                          (λ i hi hxi, UN_I i x (Un A B) C (UnI1 i A B hi) hxi))
                 (λ h2, UN_E x B C (x ∈ Union (RepFun (Un A B) C)) h2
                          (λ i hi hxi, UN_I i x (Un A B) C (UnI2 i A B hi) hxi))))
end;

opaque symbol INT_Un (I J : τ ι) (A : τ ι → τ ι) :
  π (Inter (RepFun (Un I J) A) =
     If (I = empty) (Inter (RepFun J A))
       (If (J = empty) (Inter (RepFun I A))
          (Int (Inter (RepFun I A)) (Inter (RepFun J A))))) ≔
begin
  assume I J A;
  refine ∨ₑ (em (I = empty)) _ _
  { assume eI;
    rewrite (if_P (I = empty) (Inter (RepFun J A))
               (If (J = empty) (Inter (RepFun I A))
                  (Int (Inter (RepFun I A)) (Inter (RepFun J A)))) eI);
    rewrite eI; rewrite (Un_empty_left J); reflexivity }
  { assume hI;
    rewrite (if_not_P (I = empty) (Inter (RepFun J A))
               (If (J = empty) (Inter (RepFun I A))
                  (Int (Inter (RepFun I A)) (Inter (RepFun J A)))) hI);
    refine ∨ₑ (em (J = empty)) _ _
    { assume eJ;
      rewrite (if_P (J = empty) (Inter (RepFun I A))
                 (Int (Inter (RepFun I A)) (Inter (RepFun J A))) eJ);
      rewrite eJ; rewrite (Un_empty_right I); reflexivity }
    { assume hJ;
      rewrite (if_not_P (J = empty) (Inter (RepFun I A))
                 (Int (Inter (RepFun I A)) (Inter (RepFun J A))) hJ);
      refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
      { assume hx;
        refine IntI x (Inter (RepFun I A)) (Inter (RepFun J A)) _ _
        { refine INT_I x I A (λ i hi, INT_E x i (Un I J) A hx (UnI1 i I J hi)) hI }
        { refine INT_I x J A (λ j hj, INT_E x j (Un I J) A hx (UnI2 j I J hj)) hJ } }
      { assume hx;
        refine INT_I x (Un I J) A _
          (not_emptyE I (Un I J ≠ empty) hI (λ a ha, not_emptyI a (Un I J) (UnI1 a I J ha)));
        assume i hi;
        refine UnE_h i I J _ hi _ _
        { assume h1; refine INT_E x i I A (IntD1 x (Inter (RepFun I A)) (Inter (RepFun J A)) hx) h1 }
        { assume h2; refine INT_E x i J A (IntD2 x (Inter (RepFun I A)) (Inter (RepFun J A)) hx) h2 } } } }
end;

opaque symbol UN_UN_flatten (A : τ ι) (B C : τ ι → τ ι) :
  π (Union (RepFun (Union (RepFun A B)) C) =
     Union (RepFun A (λ y, Union (RepFun (B y) C)))) ≔
begin
  assume A B C;
  refine equality_iffI (Union (RepFun (Union (RepFun A B)) C))
      (Union (RepFun A (λ y, Union (RepFun (B y) C)))) (λ z,
      ∧ᵢ (λ h, UN_E z (Union (RepFun A B)) C (z ∈ Union (RepFun A (λ y, Union (RepFun (B y) C)))) h
                 (λ x hx hz, UN_E x A B (z ∈ Union (RepFun A (λ y, Union (RepFun (B y) C)))) hx
                    (λ y hy hxy, UN_I y z A (λ y, Union (RepFun (B y) C)) hy
                                   (UN_I x z (B y) C hxy hz))))
         (λ h, UN_E z A (λ y, Union (RepFun (B y) C)) (z ∈ Union (RepFun (Union (RepFun A B)) C)) h
                 (λ y hy hzy, UN_E z (B y) C (z ∈ Union (RepFun (Union (RepFun A B)) C)) hzy
                    (λ x hx hz, UN_I x z (Union (RepFun A B)) C (UN_I y x A B hy hx) hz))))
end;

opaque symbol Int_UN_distrib (B I : τ ι) (A : τ ι → τ ι) :
  π (Int B (Union (RepFun I A)) = Union (RepFun I (λ i, Int B (A i)))) ≔
begin
  assume B I A;
  refine equality_iffI (Int B (Union (RepFun I A))) (Union (RepFun I (λ i, Int B (A i)))) (λ x,
      ∧ᵢ (λ h, UN_E x I A (x ∈ Union (RepFun I (λ i, Int B (A i)))) (IntD2 x B (Union (RepFun I A)) h)
                 (λ i hi hxi, UN_I i x I (λ i, Int B (A i)) hi
                                (IntI x B (A i) (IntD1 x B (Union (RepFun I A)) h) hxi)))
         (λ h, UN_E x I (λ i, Int B (A i)) (x ∈ Int B (Union (RepFun I A))) h
                 (λ i hi hxi, IntI x B (Union (RepFun I A)) (IntD1 x B (A i) hxi)
                                (UN_I i x I A hi (IntD2 x B (A i) hxi)))))
end;

opaque symbol Un_INT_distrib (I B : τ ι) (A : τ ι → τ ι) :
  π (I ≠ empty) → π (Un B (Inter (RepFun I A)) = Inter (RepFun I (λ i, Un B (A i)))) ≔
begin
  assume I B A;
  refine λ hne, equality_iffI (Un B (Inter (RepFun I A))) (Inter (RepFun I (λ i, Un B (A i)))) (λ x,
      ∧ᵢ (λ h, UnE_h x B (Inter (RepFun I A)) (x ∈ Inter (RepFun I (λ i, Un B (A i)))) h
                 (λ hB, INT_I x I (λ i, Un B (A i)) (λ i _, UnI1 x B (A i) hB) hne)
                 (λ hI, INT_I x I (λ i, Un B (A i))
                          (λ i hi, UnI2 x B (A i) (INT_E x i I A hI hi)) hne))
         (λ h, ∨ₑ (em (x ∈ B)) (λ hB, UnI1 x B (Inter (RepFun I A)) hB)
                 (λ hn, UnI2 x B (Inter (RepFun I A))
                          (INT_I x I A (λ i hi, UnE_h x B (A i) (x ∈ A i)
                                                  (INT_E x i I (λ i, Un B (A i)) h hi)
                                                  (λ hB, ⊥ₑ (hn hB)) (λ ha, ha)) hne))))
end;

opaque symbol Int_UN_distrib2 (I : τ ι) (A : τ ι → τ ι) (J : τ ι) (B : τ ι → τ ι) :
  π (Int (Union (RepFun I A)) (Union (RepFun J B)) =
     Union (RepFun I (λ i, Union (RepFun J (λ j, Int (A i) (B j)))))) ≔
begin
  assume I A J B;
  refine equality_iffI (Int (Union (RepFun I A)) (Union (RepFun J B)))
      (Union (RepFun I (λ i, Union (RepFun J (λ j, Int (A i) (B j)))))) (λ x,
      ∧ᵢ (λ h, UN_E x I A (x ∈ Union (RepFun I (λ i, Union (RepFun J (λ j, Int (A i) (B j))))))
                 (IntD1 x (Union (RepFun I A)) (Union (RepFun J B)) h)
                 (λ i hi hxi, UN_E x J B
                    (x ∈ Union (RepFun I (λ i, Union (RepFun J (λ j, Int (A i) (B j))))))
                    (IntD2 x (Union (RepFun I A)) (Union (RepFun J B)) h)
                    (λ j hj hxj, UN_I i x I (λ i, Union (RepFun J (λ j, Int (A i) (B j)))) hi
                                   (UN_I j x J (λ j, Int (A i) (B j)) hj (IntI x (A i) (B j) hxi hxj)))))
         (λ h, UN_E x I (λ i, Union (RepFun J (λ j, Int (A i) (B j))))
                 (x ∈ Int (Union (RepFun I A)) (Union (RepFun J B))) h
                 (λ i hi hx1, UN_E x J (λ j, Int (A i) (B j))
                    (x ∈ Int (Union (RepFun I A)) (Union (RepFun J B))) hx1
                    (λ j hj hx2, IntI x (Union (RepFun I A)) (Union (RepFun J B))
                                   (UN_I i x I A hi (IntD1 x (A i) (B j) hx2))
                                   (UN_I j x J B hj (IntD2 x (A i) (B j) hx2))))))
end;

opaque symbol Un_INT_distrib2 (I J : τ ι) (A B : τ ι → τ ι) :
  π (I ≠ empty) → π (J ≠ empty) →
  π (Un (Inter (RepFun I A)) (Inter (RepFun J B)) =
     Inter (RepFun I (λ i, Inter (RepFun J (λ j, Un (A i) (B j)))))) ≔
begin
  assume I J A B hI hJ;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume h;
    refine UnE_h x (Inter (RepFun I A)) (Inter (RepFun J B)) _ h _ _
    { assume h1;
      refine INT_I x I (λ i, Inter (RepFun J (λ j, Un (A i) (B j)))) _ hI;
      assume i hi;
      refine INT_I x J (λ j, Un (A i) (B j)) (λ j _, UnI1 x (A i) (B j) (INT_E x i I A h1 hi)) hJ }
    { assume h2;
      refine INT_I x I (λ i, Inter (RepFun J (λ j, Un (A i) (B j)))) _ hI;
      assume i hi;
      refine INT_I x J (λ j, Un (A i) (B j)) (λ j hj, UnI2 x (A i) (B j) (INT_E x j J B h2 hj)) hJ } }
  { assume h;
    refine ∨ₑ (em (x ∈ Inter (RepFun I A))) _ _
    { assume h1; refine UnI1 x (Inter (RepFun I A)) (Inter (RepFun J B)) h1 }
    { assume hn;
      refine UnI2 x (Inter (RepFun I A)) (Inter (RepFun J B)) _;
      refine INT_I x J B _ hJ;
      assume j hj;
      refine ∨ₑ (em (x ∈ B j)) (λ hb, hb) _;
      assume hnb;
      refine ⊥ₑ (hn (INT_I x I A _ hI));
      assume i hi;
      refine UnE_h x (A i) (B j) _
        (INT_E x j J (λ j, Un (A i) (B j))
           (INT_E x i I (λ i, Inter (RepFun J (λ j, Un (A i) (B j)))) h hi) hj)
        (λ ha, ha) (λ hb, ⊥ₑ (hnb hb)) } }
end;

opaque symbol UN_constant (A c : τ ι) :
  π (Union (RepFun A (λ _, c)) = If (A = empty) empty c) ≔
begin
  assume A c;
  refine ∨ₑ (em (A = empty)) _ _
  { assume e;
    rewrite (if_P (A = empty) empty c e);
    rewrite e; refine UN_0 (λ _, c) }
  { assume hne;
    rewrite (if_not_P (A = empty) empty c hne);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h; refine UN_E x A (λ _, c) (x ∈ c) h (λ _ _ hx, hx) }
    { assume h; refine not_emptyE A _ hne (λ a ha, UN_I a x A (λ _, c) ha h) } }
end;

opaque symbol INT_constant (A c : τ ι) :
  π (Inter (RepFun A (λ _, c)) = If (A = empty) empty c) ≔
begin
  assume A c;
  refine ∨ₑ (em (A = empty)) _ _
  { assume e;
    rewrite (if_P (A = empty) empty c e);
    rewrite e;
    refine equals0I (Inter (RepFun empty (λ _, c)))
      (λ y hy, ∧ₑ₂ (∧ₑ₁ (INT_iff y empty (λ _, c)) hy) (eq_refl empty)) }
  { assume hne;
    rewrite (if_not_P (A = empty) empty c hne);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume h; refine not_emptyE A _ hne (λ a ha, INT_E x a A (λ _, c) h ha) }
    { assume h; refine INT_I x A (λ _, c) (λ _ _, h) hne } }
end;

opaque symbol UN_RepFun (A : τ ι) (f B : τ ι → τ ι) :
  π (Union (RepFun (RepFun A f) B) = Union (RepFun A (λ x, B (f x)))) ≔
begin
  assume A f B;
  refine equality_iffI (Union (RepFun (RepFun A f) B)) (Union (RepFun A (λ x, B (f x)))) (λ z,
      ∧ᵢ (λ h, UN_E z (RepFun A f) B (z ∈ Union (RepFun A (λ x, B (f x)))) h
                 (λ y hy hz, RepFunE y A f (z ∈ Union (RepFun A (λ x, B (f x)))) hy
                    (λ x hx e, UN_I x z A (λ x, B (f x)) hx (ind_eq (eq_sym e) (λ w, z ∈ B w) hz))))
         (λ h, UN_E z A (λ x, B (f x)) (z ∈ Union (RepFun (RepFun A f) B)) h
                 (λ x hx hz, UN_I (f x) z (RepFun A f) B (RepFunI x A f hx) hz)))
end;

opaque symbol INT_RepFun (A : τ ι) (f B : τ ι → τ ι) :
  π (Inter (RepFun (RepFun A f) B) = Inter (RepFun A (λ a, B (f a)))) ≔
begin
  assume A f B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    have hne : π (RepFun A f ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z (RepFun A f) B) h) };
    refine INT_I z A (λ a, B (f a)) (λ a ha, INT_E z (f a) (RepFun A f) B h (RepFunI a A f ha)) _;
    refine not_emptyE (RepFun A f) _ hne _;
    assume y hy;
    refine RepFunE y A f _ hy (λ x hx _, not_emptyI x A hx) }
  { assume h;
    have hne : π (A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z A (λ a, B (f a))) h) };
    refine INT_I z (RepFun A f) B _ _
    { assume y hy;
      refine RepFunE y A f _ hy _;
      assume x hx e;
      rewrite e;
      refine INT_E z x A (λ a, B (f a)) h hx }
    { refine not_emptyE A _ hne (λ a ha, not_emptyI (f a) (RepFun A f) (RepFunI a A f ha)) } }
end;

opaque symbol INT_Union_eq (A : τ ι) (B : τ ι → τ ι) :
  π (empty ∉ A) →
  π (Inter (RepFun (Union A) B) = Inter (RepFun A (λ y, Inter (RepFun y B)))) ≔
begin
  assume A B h0;
  have hy0 : Π (y : τ ι), π (y ∈ A) → π (y ≠ empty)
    { assume y hy e; refine h0 (ind_eq (eq_sym e) (λ w, w ∈ A) hy) };
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    have hU : π (Union A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z (Union A) B) h) };
    refine INT_I z A (λ y, Inter (RepFun y B)) _ _
    { assume y hy;
      refine INT_I z y B (λ x hx, INT_E z x (Union A) B h (UnionI x y A hx hy)) (hy0 y hy) }
    { refine not_emptyE (Union A) _ hU _;
      assume x hx;
      refine UnionE_h x A _ hx (λ y _ hy, not_emptyI y A hy) } }
  { assume h;
    have hA : π (A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z A (λ y, Inter (RepFun y B))) h) };
    refine INT_I z (Union A) B _ _
    { assume x hx;
      refine UnionE_h x A _ hx _;
      assume y hxy hy;
      refine INT_E z x y B (INT_E z y A (λ y, Inter (RepFun y B)) h hy) hxy }
    { refine not_emptyE A _ hA _;
      assume y hy;
      refine not_emptyE y _ (hy0 y hy) _;
      assume x hx;
      refine not_emptyI x (Union A) (UnionI x y A hx hy) } }
end;

opaque symbol INT_UN_eq (A : τ ι) (B C : τ ι → τ ι) :
  π (Ball A (λ x, B x ≠ empty)) →
  π (Inter (RepFun (Union (RepFun A B)) C) =
     Inter (RepFun A (λ x, Inter (RepFun (B x) C)))) ≔
begin
  assume A B C hB;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    have hU : π (Union (RepFun A B) ≠ empty)
      { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z (Union (RepFun A B)) C) h) };
    refine INT_I z A (λ x, Inter (RepFun (B x) C)) _ _
    { assume x hx;
      refine INT_I z (B x) C (λ w hw, INT_E z w (Union (RepFun A B)) C h (UN_I x w A B hx hw)) (hB x hx) }
    { refine not_emptyE (Union (RepFun A B)) _ hU _;
      assume w hw;
      refine UN_E w A B _ hw (λ x hx _, not_emptyI x A hx) } }
  { assume h;
    have hA : π (A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z A (λ x, Inter (RepFun (B x) C))) h) };
    refine INT_I z (Union (RepFun A B)) C _ _
    { assume w hw;
      refine UN_E w A B _ hw _;
      assume x hx hwx;
      refine INT_E z w (B x) C (INT_E z x A (λ x, Inter (RepFun (B x) C)) h hx) hwx }
    { refine not_emptyE A _ hA _;
      assume x hx;
      refine not_emptyE (B x) _ (hB x hx) _;
      assume w hw;
      refine not_emptyI w (Union (RepFun A B)) (UN_I x w A B hx hw) } }
end;

opaque symbol UN_Un_distrib (I : τ ι) (A B : τ ι → τ ι) :
  π (Union (RepFun I (λ i, Un (A i) (B i))) = Un (Union (RepFun I A)) (Union (RepFun I B))) ≔
begin
  assume I A B;
  refine equality_iffI (Union (RepFun I (λ i, Un (A i) (B i))))
      (Un (Union (RepFun I A)) (Union (RepFun I B))) (λ x,
      ∧ᵢ (λ h, UN_E x I (λ i, Un (A i) (B i)) (x ∈ Un (Union (RepFun I A)) (Union (RepFun I B))) h
                 (λ i hi hxi, UnE_h x (A i) (B i) (x ∈ Un (Union (RepFun I A)) (Union (RepFun I B))) hxi
                    (λ ha, UnI1 x (Union (RepFun I A)) (Union (RepFun I B)) (UN_I i x I A hi ha))
                    (λ hb, UnI2 x (Union (RepFun I A)) (Union (RepFun I B)) (UN_I i x I B hi hb))))
         (λ h, UnE_h x (Union (RepFun I A)) (Union (RepFun I B))
                 (x ∈ Union (RepFun I (λ i, Un (A i) (B i)))) h
                 (λ h1, UN_E x I A (x ∈ Union (RepFun I (λ i, Un (A i) (B i)))) h1
                          (λ i hi ha, UN_I i x I (λ i, Un (A i) (B i)) hi (UnI1 x (A i) (B i) ha)))
                 (λ h2, UN_E x I B (x ∈ Union (RepFun I (λ i, Un (A i) (B i)))) h2
                          (λ i hi hb, UN_I i x I (λ i, Un (A i) (B i)) hi (UnI2 x (A i) (B i) hb)))))
end;

opaque symbol INT_Int_distrib (I : τ ι) (A B : τ ι → τ ι) :
  π (I ≠ empty) →
  π (Inter (RepFun I (λ i, Int (A i) (B i))) = Int (Inter (RepFun I A)) (Inter (RepFun I B))) ≔
begin
  assume I A B;
  refine λ hne, equality_iffI (Inter (RepFun I (λ i, Int (A i) (B i))))
      (Int (Inter (RepFun I A)) (Inter (RepFun I B))) (λ x,
      ∧ᵢ (λ h, IntI x (Inter (RepFun I A)) (Inter (RepFun I B))
                 (INT_I x I A (λ i hi, IntD1 x (A i) (B i) (INT_E x i I (λ i, Int (A i) (B i)) h hi)) hne)
                 (INT_I x I B (λ i hi, IntD2 x (A i) (B i) (INT_E x i I (λ i, Int (A i) (B i)) h hi)) hne))
         (λ h, INT_I x I (λ i, Int (A i) (B i))
                 (λ i hi, IntI x (A i) (B i)
                            (INT_E x i I A (IntD1 x (Inter (RepFun I A)) (Inter (RepFun I B)) h) hi)
                            (INT_E x i I B (IntD2 x (Inter (RepFun I A)) (Inter (RepFun I B)) h) hi))
                 hne))
end;

opaque symbol UN_Int_subset (I J : τ ι) (A : τ ι → τ ι) :
  π (Union (RepFun (Int I J) A) ⊆ Int (Union (RepFun I A)) (Union (RepFun J A))) ≔
begin
  assume I J A;
  refine λ x hx, UN_E x (Int I J) A (x ∈ Int (Union (RepFun I A)) (Union (RepFun J A))) hx
      (λ i hi hxi, IntI x (Union (RepFun I A)) (Union (RepFun J A))
                     (UN_I i x I A (IntD1 i I J hi) hxi) (UN_I i x J A (IntD2 i I J hi) hxi))
end;

// (Devlin, page 12, exercise 5: Complements)

opaque symbol Diff_UN (I B : τ ι) (A : τ ι → τ ι) :
  π (I ≠ empty) → π (Diff B (Union (RepFun I A)) = Inter (RepFun I (λ i, Diff B (A i)))) ≔
begin
  assume I B A;
  refine λ hne, equality_iffI (Diff B (Union (RepFun I A))) (Inter (RepFun I (λ i, Diff B (A i)))) (λ x,
      ∧ᵢ (λ h, INT_I x I (λ i, Diff B (A i))
                 (λ i hi, DiffI x B (A i) (DiffD1 x B (Union (RepFun I A)) h)
                            (λ ha, DiffD2 x B (Union (RepFun I A)) h (UN_I i x I A hi ha))) hne)
         (λ h, not_emptyE I (x ∈ Diff B (Union (RepFun I A))) hne
                 (λ i0 hi0, DiffI x B (Union (RepFun I A))
                    (DiffD1 x B (A i0) (INT_E x i0 I (λ i, Diff B (A i)) h hi0))
                    (λ hu, UN_E x I A ⊥ hu
                       (λ i hi hxi, DiffD2 x B (A i) (INT_E x i I (λ i, Diff B (A i)) h hi) hxi)))))
end;

opaque symbol Diff_INT (I B : τ ι) (A : τ ι → τ ι) :
  π (I ≠ empty) → π (Diff B (Inter (RepFun I A)) = Union (RepFun I (λ i, Diff B (A i)))) ≔
begin
  assume I B A hne;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume h;
    refine ∨ₑ (em (Bex I (λ i, x ∉ A i))) _ _
    { assume hex;
      refine ∃ₑ hex _; assume i hi;
      refine UN_I i x I (λ i, Diff B (A i)) (∧ₑ₁ hi)
        (DiffI x B (A i) (DiffD1 x B (Inter (RepFun I A)) h) (∧ₑ₂ hi)) }
    { assume hno;
      refine ⊥ₑ (DiffD2 x B (Inter (RepFun I A)) h (INT_I x I A _ hne));
      assume i hi;
      refine ∨ₑ (em (x ∈ A i)) (λ ha, ha) _;
      assume hna;
      refine ⊥ₑ (hno (bexI I (λ i, x ∉ A i) i hna hi)) } }
  { assume h;
    refine UN_E x I (λ i, Diff B (A i)) _ h _;
    assume i hi hxi;
    refine DiffI x B (Inter (RepFun I A)) (DiffD1 x B (A i) hxi) _;
    assume hint; refine DiffD2 x B (A i) hxi (INT_E x i I A hint hi) }
end;

// (Unions and Intersections with General Sum)

opaque symbol Sigma_cons1 (a B : τ ι) (C : τ ι → τ ι) :
  π (Sigma (cons a B) C = Un (cart_prod (singleton a) (C a)) (Sigma B C)) ≔
begin
  assume a B C;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z (cons a B) C _ h _;
    assume x y hx hy e;
    rewrite e;
    refine consE_h x a B _ hx _ _
    { assume ex;
      refine UnI1 (Pair x y) (cart_prod (singleton a) (C a)) (Sigma B C) _;
      refine SigmaI x y (singleton a) (λ _, C a)
        (ind_eq ex (λ w, w ∈ singleton a) (singletonI a))
        (ind_eq (eq_sym ex) (λ w, y ∈ C w) hy) }
    { assume hxB;
      refine UnI2 (Pair x y) (cart_prod (singleton a) (C a)) (Sigma B C) (SigmaI x y B C hxB hy) } }
  { assume h;
    refine UnE_h z (cart_prod (singleton a) (C a)) (Sigma B C) _ h _ _
    { assume h1;
      refine SigmaE_h z (singleton a) (λ _, C a) _ h1 _;
      assume x y hx hy e;
      have ex : π (x = a) { refine singletonD x a hx };
      rewrite e;
      refine SigmaI x y (cons a B) C
        (ind_eq ex (λ w, w ∈ cons a B) (consI1 a B)) (ind_eq ex (λ w, y ∈ C w) hy) }
    { assume h2;
      refine SigmaE_h z B C _ h2 _;
      assume x y hx hy e;
      rewrite e;
      refine SigmaI x y (cons a B) C (consI2 x a B hx) hy } }
end;

opaque symbol Sigma_cons2 (A b B : τ ι) :
  π (cart_prod A (cons b B) = Un (cart_prod A (singleton b)) (cart_prod A B)) ≔
begin
  assume A b B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z A (λ _, cons b B) _ h _;
    assume x y hx hy e;
    rewrite e;
    refine consE_h y b B _ hy _ _
    { assume ey;
      refine UnI1 (Pair x y) (cart_prod A (singleton b)) (cart_prod A B)
        (SigmaI x y A (λ _, singleton b) hx (ind_eq ey (λ w, w ∈ singleton b) (singletonI b))) }
    { assume hyB;
      refine UnI2 (Pair x y) (cart_prod A (singleton b)) (cart_prod A B)
        (SigmaI x y A (λ _, B) hx hyB) } }
  { assume h;
    refine UnE_h z (cart_prod A (singleton b)) (cart_prod A B) _ h _ _
    { assume h1;
      refine SigmaE_h z A (λ _, singleton b) _ h1 _;
      assume x y hx hy e;
      rewrite e;
      refine SigmaI x y A (λ _, cons b B) hx
        (ind_eq (singletonD y b hy) (λ w, w ∈ cons b B) (consI1 b B)) }
    { assume h2;
      refine SigmaE_h z A (λ _, B) _ h2 _;
      assume x y hx hy e;
      rewrite e;
      refine SigmaI x y A (λ _, cons b B) hx (consI2 y b B hy) } }
end;

opaque symbol Sigma_succ1 (A : τ ι) (B : τ ι → τ ι) :
  π (Sigma (succ A) B = Un (cart_prod (singleton A) (B A)) (Sigma A B)) ≔
begin
  assume A B;
  rewrite (succ_eq_cons_h A);
  refine Sigma_cons1 A A B
end;

opaque symbol Sigma_succ2 (A B : τ ι) :
  π (cart_prod A (succ B) = Un (cart_prod A (singleton B)) (cart_prod A B)) ≔
begin
  assume A B;
  rewrite (succ_eq_cons_h B);
  refine Sigma_cons2 A B B
end;

opaque symbol SUM_UN_distrib1 (A : τ ι) (C B : τ ι → τ ι) :
  π (Sigma (Union (RepFun A C)) B = Union (RepFun A (λ y, Sigma (C y) B))) ≔
begin
  assume A C B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z (Union (RepFun A C)) B _ h _;
    assume x y hx hy e;
    refine UN_E x A C _ hx _;
    assume a ha hxa;
    refine UN_I a z A (λ y, Sigma (C y) B) ha _;
    rewrite e; refine SigmaI x y (C a) B hxa hy }
  { assume h;
    refine UN_E z A (λ y, Sigma (C y) B) _ h _;
    assume a ha hza;
    refine SigmaE_h z (C a) B _ hza _;
    assume x y hx hy e;
    rewrite e; refine SigmaI x y (Union (RepFun A C)) B (UN_I a x A C ha hx) hy }
end;

opaque symbol SUM_UN_distrib2 (I J : τ ι) (C : τ ι → τ ι → τ ι) :
  π (Sigma I (λ i, Union (RepFun J (λ j, C i j))) =
     Union (RepFun J (λ j, Sigma I (λ i, C i j)))) ≔
begin
  assume I J C;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z I (λ i, Union (RepFun J (λ j, C i j))) _ h _;
    assume i y hi hy e;
    refine UN_E y J (λ j, C i j) _ hy _;
    assume j hj hyj;
    refine UN_I j z J (λ j, Sigma I (λ i, C i j)) hj _;
    rewrite e; refine SigmaI i y I (λ i, C i j) hi hyj }
  { assume h;
    refine UN_E z J (λ j, Sigma I (λ i, C i j)) _ h _;
    assume j hj hzj;
    refine SigmaE_h z I (λ i, C i j) _ hzj _;
    assume i y hi hy e;
    rewrite e;
    refine SigmaI i y I (λ i, Union (RepFun J (λ j, C i j))) hi (UN_I j y J (λ j, C i j) hj hy) }
end;

opaque symbol SUM_Un_distrib1 (I J : τ ι) (C : τ ι → τ ι) :
  π (Sigma (Un I J) C = Un (Sigma I C) (Sigma J C)) ≔
begin
  assume I J C;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z (Un I J) C _ h _;
    assume x y hx hy e;
    rewrite e;
    refine UnE_h x I J _ hx _ _
    { assume h1; refine UnI1 (Pair x y) (Sigma I C) (Sigma J C) (SigmaI x y I C h1 hy) }
    { assume h2; refine UnI2 (Pair x y) (Sigma I C) (Sigma J C) (SigmaI x y J C h2 hy) } }
  { assume h;
    refine UnE_h z (Sigma I C) (Sigma J C) _ h _ _
    { assume h1;
      refine SigmaE_h z I C _ h1 _;
      assume x y hx hy e;
      rewrite e; refine SigmaI x y (Un I J) C (UnI1 x I J hx) hy }
    { assume h2;
      refine SigmaE_h z J C _ h2 _;
      assume x y hx hy e;
      rewrite e; refine SigmaI x y (Un I J) C (UnI2 x I J hx) hy } }
end;

opaque symbol SUM_Un_distrib2 (I : τ ι) (A B : τ ι → τ ι) :
  π (Sigma I (λ i, Un (A i) (B i)) = Un (Sigma I A) (Sigma I B)) ≔
begin
  assume I A B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z I (λ i, Un (A i) (B i)) _ h _;
    assume x y hx hy e;
    rewrite e;
    refine UnE_h y (A x) (B x) _ hy _ _
    { assume h1; refine UnI1 (Pair x y) (Sigma I A) (Sigma I B) (SigmaI x y I A hx h1) }
    { assume h2; refine UnI2 (Pair x y) (Sigma I A) (Sigma I B) (SigmaI x y I B hx h2) } }
  { assume h;
    refine UnE_h z (Sigma I A) (Sigma I B) _ h _ _
    { assume h1;
      refine SigmaE_h z I A _ h1 _;
      assume x y hx hy e;
      rewrite e; refine SigmaI x y I (λ i, Un (A i) (B i)) hx (UnI1 y (A x) (B x) hy) }
    { assume h2;
      refine SigmaE_h z I B _ h2 _;
      assume x y hx hy e;
      rewrite e; refine SigmaI x y I (λ i, Un (A i) (B i)) hx (UnI2 y (A x) (B x) hy) } }
end;

opaque symbol prod_Un_distrib2 (I A B : τ ι) :
  π (cart_prod I (Un A B) = Un (cart_prod I A) (cart_prod I B)) ≔
begin
  assume I A B;
  refine SUM_Un_distrib2 I (λ _, A) (λ _, B)
end;

opaque symbol SUM_Int_distrib1 (I J : τ ι) (C : τ ι → τ ι) :
  π (Sigma (Int I J) C = Int (Sigma I C) (Sigma J C)) ≔
begin
  assume I J C;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z (Int I J) C _ h _;
    assume x y hx hy e;
    rewrite e;
    refine IntI (Pair x y) (Sigma I C) (Sigma J C)
      (SigmaI x y I C (IntD1 x I J hx) hy) (SigmaI x y J C (IntD2 x I J hx) hy) }
  { assume h;
    refine SigmaE_h z I C _ (IntD1 z (Sigma I C) (Sigma J C) h) _;
    assume x y hx hy e;
    have hJ : π (Pair x y ∈ Sigma J C)
      { refine ind_eq (eq_sym e) (λ w, w ∈ Sigma J C) (IntD2 z (Sigma I C) (Sigma J C) h) };
    rewrite e;
    refine SigmaI x y (Int I J) C (IntI x I J hx (∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x y J C) hJ))) hy }
end;

opaque symbol SUM_Int_distrib2 (I : τ ι) (A B : τ ι → τ ι) :
  π (Sigma I (λ i, Int (A i) (B i)) = Int (Sigma I A) (Sigma I B)) ≔
begin
  assume I A B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z I (λ i, Int (A i) (B i)) _ h _;
    assume x y hx hy e;
    rewrite e;
    refine IntI (Pair x y) (Sigma I A) (Sigma I B)
      (SigmaI x y I A hx (IntD1 y (A x) (B x) hy)) (SigmaI x y I B hx (IntD2 y (A x) (B x) hy)) }
  { assume h;
    refine SigmaE_h z I A _ (IntD1 z (Sigma I A) (Sigma I B) h) _;
    assume x y hx hy e;
    have hB : π (Pair x y ∈ Sigma I B)
      { refine ind_eq (eq_sym e) (λ w, w ∈ Sigma I B) (IntD2 z (Sigma I A) (Sigma I B) h) };
    rewrite e;
    refine SigmaI x y I (λ i, Int (A i) (B i)) hx
      (IntI y (A x) (B x) hy (∧ₑ₂ (∧ₑ₁ (Sigma_iff_h x y I B) hB))) }
end;

opaque symbol prod_Int_distrib2 (I A B : τ ι) :
  π (cart_prod I (Int A B) = Int (cart_prod I A) (cart_prod I B)) ≔
begin
  assume I A B;
  refine SUM_Int_distrib2 I (λ _, A) (λ _, B)
end;

opaque symbol SUM_eq_UN (I : τ ι) (A : τ ι → τ ι) :
  π (Sigma I A = Union (RepFun I (λ i, cart_prod (singleton i) (A i)))) ≔
begin
  assume I A;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z I A _ h _;
    assume x y hx hy e;
    refine UN_I x z I (λ i, cart_prod (singleton i) (A i)) hx _;
    rewrite e; refine SigmaI x y (singleton x) (λ _, A x) (singletonI x) hy }
  { assume h;
    refine UN_E z I (λ i, cart_prod (singleton i) (A i)) _ h _;
    assume i hi hz;
    refine SigmaE_h z (singleton i) (λ _, A i) _ hz _;
    assume x y hx hy e;
    have ex : π (x = i) { refine singletonD x i hx };
    rewrite e;
    refine SigmaI x y I A (ind_eq ex (λ w, w ∈ I) hi) (ind_eq ex (λ w, y ∈ A w) hy) }
end;

opaque symbol times_subset_iff (A' B' A B : τ ι) :
  π ((cart_prod A' B' ⊆ cart_prod A B) ⇔
     (A' = empty ∨ (B' = empty ∨ (A' ⊆ A ∧ B' ⊆ B)))) ≔
begin
  assume A' B' A B;
  apply ∧ᵢ
  { assume h;
    refine ∨ₑ (em (A' = empty)) (λ e, ∨ᵢ₁ e) _;
    assume hA;
    refine ∨ₑ (em (B' = empty)) (λ e, ∨ᵢ₂ (∨ᵢ₁ e)) _;
    assume hB;
    refine ∨ᵢ₂ (∨ᵢ₂ _);
    refine not_emptyE A' _ hA _; assume a ha;
    refine not_emptyE B' _ hB _; assume b hb;
    refine ∧ᵢ _ _
    { assume x hx;
      refine ∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x b A (λ _, B)) (h (Pair x b) (SigmaI x b A' (λ _, B') hx hb))) }
    { assume y hy;
      refine ∧ₑ₂ (∧ₑ₁ (Sigma_iff_h a y A (λ _, B)) (h (Pair a y) (SigmaI a y A' (λ _, B') ha hy))) } }
  { assume h z hz;
    refine SigmaE_h z A' (λ _, B') _ hz _;
    assume x y hx hy e;
    refine ∨ₑ h _ _
    { assume eA; refine ⊥ₑ (not_mem_empty x (ind_eq (eq_sym eA) (λ w, x ∈ w) hx)) }
    { assume h2;
      refine ∨ₑ h2 _ _
      { assume eB; refine ⊥ₑ (not_mem_empty y (ind_eq (eq_sym eB) (λ w, y ∈ w) hy)) }
      { assume h3;
        rewrite e;
        refine SigmaI x y A (λ _, B) (∧ₑ₁ h3 x hx) (∧ₑ₂ h3 y hy) } } }
end;

opaque symbol Int_Sigma_eq (A' : τ ι) (B' : τ ι → τ ι) (A : τ ι) (B : τ ι → τ ι) :
  π (Int (Sigma A' B') (Sigma A B) = Sigma (Int A' A) (λ x, Int (B' x) (B x))) ≔
begin
  assume A' B' A B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume h;
    refine SigmaE_h z A' B' _ (IntD1 z (Sigma A' B') (Sigma A B) h) _;
    assume x y hx hy e;
    have h2 : π (x ∈ A ∧ y ∈ B x)
      { refine ∧ₑ₁ (Sigma_iff_h x y A B)
          (ind_eq (eq_sym e) (λ w, w ∈ Sigma A B) (IntD2 z (Sigma A' B') (Sigma A B) h)) };
    rewrite e;
    refine SigmaI x y (Int A' A) (λ x, Int (B' x) (B x))
      (IntI x A' A hx (∧ₑ₁ h2)) (IntI y (B' x) (B x) hy (∧ₑ₂ h2)) }
  { assume h;
    refine SigmaE_h z (Int A' A) (λ x, Int (B' x) (B x)) _ h _;
    assume x y hx hy e;
    rewrite e;
    refine IntI (Pair x y) (Sigma A' B') (Sigma A B)
      (SigmaI x y A' B' (IntD1 x A' A hx) (IntD1 y (B' x) (B x) hy))
      (SigmaI x y A B (IntD2 x A' A hx) (IntD2 y (B' x) (B x) hy)) }
end;

// ===========================================================================
// Domain
// (converse, domain, range, field, image, vimage are defined in ZF_Base.lp
//  exactly as in Isabelle)
// ===========================================================================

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

// NOTE: Isabelle's domainE_ex is an elimination rule; ∃-valued port shape
// (used by many modules).  The Isabelle-shaped rule is the private
// domainE_h below.
opaque symbol domainE_ex (a r : τ ι) :
  π (a ∈ domain r) → π (`∃ (b : τ ι), Pair a b ∈ r) ≔
begin
  assume a r h;
  refine ∧ₑ₁ (domain_iff a r) h
end;

opaque symbol domainE (a r : τ ι) (P : Prop) :
  π (a ∈ domain r) → (Π (y : τ ι), π (Pair a y ∈ r) → π P) → π P ≔
begin
  assume a r P ha hP;
  refine ∃ₑ (domainE_ex a r ha) _; assume y hy; refine hP y hy
end;

// Isabelle domainE_ex:  ⟦a ∈ domain(r); ⋀y. ⟨a,y⟩∈ r ⟹ P⟧ ⟹ P
private opaque symbol domainE_h (a r : τ ι) (P : Prop) :
  π (a ∈ domain r) → (Π (y : τ ι), π (Pair a y ∈ r) → π P) → π P ≔
begin
  assume a r P;
  refine λ h k, ∃ₑ (domainE_ex a r h) k
end;

opaque symbol domain_subset (A : τ ι) (B : τ ι → τ ι) : π (domain (Sigma A B) ⊆ A) ≔
begin
  assume A B;
  refine λ x hx, domainE_h x (Sigma A B) (x ∈ A) hx
      (λ y hy, ∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x y A B) hy))
end;

opaque symbol domain_of_prod (b B A : τ ι) :
  π (b ∈ B) → π (domain (cart_prod A B) = A) ≔
begin
  assume b B A;
  refine λ hb, equality_iffI (domain (cart_prod A B)) A (λ x,
      ∧ᵢ (domain_subset A (λ _, B) x)
         (λ hx, domainI x b (cart_prod A B) (SigmaI x b A (λ _, B) hx hb)))
end;

opaque symbol domain_0 : π (domain empty = empty) ≔
begin
  refine equals0I (domain empty) (λ y hy, domainE_h y empty ⊥ hy (λ z hz, not_mem_empty (Pair y z) hz))
end;

opaque symbol domain_cons (a b r : τ ι) :
  π (domain (cons (Pair a b) r) = cons a (domain r)) ≔
begin
  assume a b r;
  refine equality_iffI (domain (cons (Pair a b) r)) (cons a (domain r)) (λ x,
      ∧ᵢ (λ hx, domainE_h x (cons (Pair a b) r) (x ∈ cons a (domain r)) hx
                  (λ y hy, consE_h (Pair x y) (Pair a b) r (x ∈ cons a (domain r)) hy
                     (λ e, ind_eq (Pair_inject1 x y a b e) (λ w, w ∈ cons a (domain r))
                             (consI1 a (domain r)))
                     (λ h, consI2 x a (domain r) (domainI x y r h))))
         (λ hx, consE_h x a (domain r) (x ∈ domain (cons (Pair a b) r)) hx
                  (λ e, ind_eq e (λ w, w ∈ domain (cons (Pair a b) r))
                          (domainI a b (cons (Pair a b) r) (consI1 (Pair a b) r)))
                  (λ h, domainE_h x r (x ∈ domain (cons (Pair a b) r)) h
                          (λ y hy, domainI x y (cons (Pair a b) r) (consI2 (Pair x y) (Pair a b) r hy)))))
end;

opaque symbol domain_Un_eq (A B : τ ι) :
  π (domain (Un A B) = Un (domain A) (domain B)) ≔
begin
  assume A B;
  refine equality_iffI (domain (Un A B)) (Un (domain A) (domain B)) (λ x,
      ∧ᵢ (λ hx, domainE_h x (Un A B) (x ∈ Un (domain A) (domain B)) hx
                  (λ y hy, UnE_h (Pair x y) A B (x ∈ Un (domain A) (domain B)) hy
                     (λ h1, UnI1 x (domain A) (domain B) (domainI x y A h1))
                     (λ h2, UnI2 x (domain A) (domain B) (domainI x y B h2))))
         (λ hx, UnE_h x (domain A) (domain B) (x ∈ domain (Un A B)) hx
                  (λ h1, domainE_h x A (x ∈ domain (Un A B)) h1
                           (λ y hy, domainI x y (Un A B) (UnI1 (Pair x y) A B hy)))
                  (λ h2, domainE_h x B (x ∈ domain (Un A B)) h2
                           (λ y hy, domainI x y (Un A B) (UnI2 (Pair x y) A B hy)))))
end;

opaque symbol domain_Int_subset (A B : τ ι) :
  π (domain (Int A B) ⊆ Int (domain A) (domain B)) ≔
begin
  assume A B;
  refine λ x hx, domainE_h x (Int A B) (x ∈ Int (domain A) (domain B)) hx
      (λ y hy, IntI x (domain A) (domain B) (domainI x y A (IntD1 (Pair x y) A B hy))
                 (domainI x y B (IntD2 (Pair x y) A B hy)))
end;

opaque symbol domain_Diff_subset (A B : τ ι) :
  π (Diff (domain A) (domain B) ⊆ domain (Diff A B)) ≔
begin
  assume A B;
  refine λ x hx, domainE_h x A (x ∈ domain (Diff A B)) (DiffD1 x (domain A) (domain B) hx)
      (λ y hy, domainI x y (Diff A B)
                 (DiffI (Pair x y) A B hy
                    (λ hB, DiffD2 x (domain A) (domain B) hx (domainI x y B hB))))
end;

opaque symbol domain_UN (A : τ ι) (B : τ ι → τ ι) :
  π (domain (Union (RepFun A B)) = Union (RepFun A (λ x, domain (B x)))) ≔
begin
  assume A B;
  refine equality_iffI (domain (Union (RepFun A B))) (Union (RepFun A (λ x, domain (B x)))) (λ z,
      ∧ᵢ (λ hz, domainE_h z (Union (RepFun A B)) (z ∈ Union (RepFun A (λ x, domain (B x)))) hz
                  (λ y hy, UN_E (Pair z y) A B (z ∈ Union (RepFun A (λ x, domain (B x)))) hy
                     (λ x hx h, UN_I x z A (λ x, domain (B x)) hx (domainI z y (B x) h))))
         (λ hz, UN_E z A (λ x, domain (B x)) (z ∈ domain (Union (RepFun A B))) hz
                  (λ x hx h, domainE_h z (B x) (z ∈ domain (Union (RepFun A B))) h
                     (λ y hy, domainI z y (Union (RepFun A B)) (UN_I x (Pair z y) A B hx hy)))))
end;

opaque symbol domain_Union (A : τ ι) :
  π (domain (Union A) = Union (RepFun A (λ x, domain x))) ≔
begin
  assume A;
  refine equality_iffI (domain (Union A)) (Union (RepFun A (λ x, domain x))) (λ z,
      ∧ᵢ (λ hz, domainE_h z (Union A) (z ∈ Union (RepFun A (λ x, domain x))) hz
                  (λ y hy, UnionE_h (Pair z y) A (z ∈ Union (RepFun A (λ x, domain x))) hy
                     (λ D h hD, UN_I D z A (λ x, domain x) hD (domainI z y D h))))
         (λ hz, UN_E z A (λ x, domain x) (z ∈ domain (Union A)) hz
                  (λ D hD h, domainE_h z D (z ∈ domain (Union A)) h
                     (λ y hy, domainI z y (Union A) (UnionI (Pair z y) D A hy hD)))))
end;

// ===========================================================================
// Range
// ===========================================================================

opaque symbol rangeI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ range r) ≔
begin
  assume a b r h;
  rewrite range_def;
  refine domainI b a (converse r) (converseI a b r h)
end;

// NOTE: Isabelle's rangeE_ex is an elimination rule; ∃-valued port shape
// (used by many modules).  The Isabelle-shaped rule is the private
// rangeE_h below.
opaque symbol rangeE_ex (b r : τ ι) :
  π (b ∈ range r) → π (`∃ a : τ ι, Pair a b ∈ r) ≔
begin
  assume b r h;
  have hd : π (b ∈ domain (converse r))
    { refine ind_eq (eq_sym (range_def r)) (λ s, b ∈ s) h };
  refine ∃ₑ (domainE_ex b (converse r) hd) _;
  assume a ha;
  refine ∃ᵢ a (converseD b a r ha)
end;

opaque symbol rangeE (b r : τ ι) (P : Prop) :
  π (b ∈ range r) → (Π (x : τ ι), π (Pair x b ∈ r) → π P) → π P ≔
begin
  assume b r P hb hP;
  refine ∃ₑ (rangeE_ex b r hb) _; assume x hx; refine hP x hx
end;

// Isabelle rangeE_ex:  ⟦b ∈ range(r); ⋀x. ⟨x,b⟩∈ r ⟹ P⟧ ⟹ P
private opaque symbol rangeE_h (b r : τ ι) (P : Prop) :
  π (b ∈ range r) → (Π (x : τ ι), π (Pair x b ∈ r) → π P) → π P ≔
begin
  assume b r P;
  refine λ h k, ∃ₑ (rangeE_ex b r h) k
end;

opaque symbol range_subset (A B : τ ι) : π (range (cart_prod A B) ⊆ B) ≔
begin
  assume A B;
  refine λ y hy, rangeE_h y (cart_prod A B) (y ∈ B) hy
      (λ x hx, ∧ₑ₂ (∧ₑ₁ (Sigma_iff_h x y A (λ _, B)) hx))
end;

opaque symbol range_of_prod (a A B : τ ι) :
  π (a ∈ A) → π (range (cart_prod A B) = B) ≔
begin
  assume a A B;
  refine λ ha, equality_iffI (range (cart_prod A B)) B (λ y,
      ∧ᵢ (range_subset A B y)
         (λ hy, rangeI a y (cart_prod A B) (SigmaI a y A (λ _, B) ha hy)))
end;

opaque symbol range_0 : π (range empty = empty) ≔
begin
  refine equals0I (range empty) (λ y hy, rangeE_h y empty ⊥ hy (λ z hz, not_mem_empty (Pair z y) hz))
end;

opaque symbol range_cons (a b r : τ ι) :
  π (range (cons (Pair a b) r) = cons b (range r)) ≔
begin
  assume a b r;
  refine equality_iffI (range (cons (Pair a b) r)) (cons b (range r)) (λ y,
      ∧ᵢ (λ hy, rangeE_h y (cons (Pair a b) r) (y ∈ cons b (range r)) hy
                  (λ x hx, consE_h (Pair x y) (Pair a b) r (y ∈ cons b (range r)) hx
                     (λ e, ind_eq (Pair_inject2 x y a b e) (λ w, w ∈ cons b (range r))
                             (consI1 b (range r)))
                     (λ h, consI2 y b (range r) (rangeI x y r h))))
         (λ hy, consE_h y b (range r) (y ∈ range (cons (Pair a b) r)) hy
                  (λ e, ind_eq e (λ w, w ∈ range (cons (Pair a b) r))
                          (rangeI a b (cons (Pair a b) r) (consI1 (Pair a b) r)))
                  (λ h, rangeE_h y r (y ∈ range (cons (Pair a b) r)) h
                          (λ x hx, rangeI x y (cons (Pair a b) r) (consI2 (Pair x y) (Pair a b) r hx)))))
end;

opaque symbol range_Un_eq (A B : τ ι) :
  π (range (Un A B) = Un (range A) (range B)) ≔
begin
  assume A B;
  refine equality_iffI (range (Un A B)) (Un (range A) (range B)) (λ y,
      ∧ᵢ (λ hy, rangeE_h y (Un A B) (y ∈ Un (range A) (range B)) hy
                  (λ x hx, UnE_h (Pair x y) A B (y ∈ Un (range A) (range B)) hx
                     (λ h1, UnI1 y (range A) (range B) (rangeI x y A h1))
                     (λ h2, UnI2 y (range A) (range B) (rangeI x y B h2))))
         (λ hy, UnE_h y (range A) (range B) (y ∈ range (Un A B)) hy
                  (λ h1, rangeE_h y A (y ∈ range (Un A B)) h1
                           (λ x hx, rangeI x y (Un A B) (UnI1 (Pair x y) A B hx)))
                  (λ h2, rangeE_h y B (y ∈ range (Un A B)) h2
                           (λ x hx, rangeI x y (Un A B) (UnI2 (Pair x y) A B hx)))))
end;

opaque symbol range_Int_subset (A B : τ ι) :
  π (range (Int A B) ⊆ Int (range A) (range B)) ≔
begin
  assume A B;
  refine λ y hy, rangeE_h y (Int A B) (y ∈ Int (range A) (range B)) hy
      (λ x hx, IntI y (range A) (range B) (rangeI x y A (IntD1 (Pair x y) A B hx))
                 (rangeI x y B (IntD2 (Pair x y) A B hx)))
end;

opaque symbol range_Diff_subset (A B : τ ι) :
  π (Diff (range A) (range B) ⊆ range (Diff A B)) ≔
begin
  assume A B;
  refine λ y hy, rangeE_h y A (y ∈ range (Diff A B)) (DiffD1 y (range A) (range B) hy)
      (λ x hx, rangeI x y (Diff A B)
                 (DiffI (Pair x y) A B hx
                    (λ hB, DiffD2 y (range A) (range B) hy (rangeI x y B hB))))
end;

// ===========================================================================
// Field
// ===========================================================================

// fieldI1 / fieldI2 live (public) in Trancl.lp; local private copies:
private opaque symbol fieldI1_h (a b r : τ ι) :
  π (Pair a b ∈ r) → π (a ∈ field r) ≔
begin
  assume a b r;
  refine λ h, ind_eq (field_def r) (λ w, a ∈ w) (UnI1 a (domain r) (range r) (domainI a b r h))
end;

private opaque symbol fieldI2_h (a b r : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ field r) ≔
begin
  assume a b r;
  refine λ h, ind_eq (field_def r) (λ w, b ∈ w) (UnI2 b (domain r) (range r) (rangeI a b r h))
end;

opaque symbol fieldCI (c a r b : τ ι) :
  (π (¬ (Pair c a ∈ r)) → π (Pair a b ∈ r)) → π (a ∈ field r) ≔
begin
  assume c a r b;
  refine λ k, ∨ₑ (em (Pair c a ∈ r)) (λ h, fieldI2_h c a r h) (λ hn, fieldI1_h a b r (k hn))
end;

opaque symbol fieldE (a r : τ ι) (P : Prop) :
  π (a ∈ field r) → (Π (x : τ ι), π (Pair a x ∈ r) → π P) →
  (Π (x : τ ι), π (Pair x a ∈ r) → π P) → π P ≔
begin
  assume a r P;
  refine λ h k1 k2, UnE_h a (domain r) (range r) P
      (ind_eq (eq_sym (field_def r)) (λ w, a ∈ w) h)
      (λ hd, domainE_h a r P hd k1) (λ hr, rangeE_h a r P hr k2)
end;

opaque symbol field_subset (A B : τ ι) : π (field (cart_prod A B) ⊆ Un A B) ≔
begin
  assume A B;
  refine λ z hz, fieldE z (cart_prod A B) (z ∈ Un A B) hz
      (λ x h, UnI1 z A B (∧ₑ₁ (∧ₑ₁ (Sigma_iff_h z x A (λ _, B)) h)))
      (λ x h, UnI2 z A B (∧ₑ₂ (∧ₑ₁ (Sigma_iff_h x z A (λ _, B)) h)))
end;

opaque symbol domain_subset_field (r : τ ι) : π (domain r ⊆ field r) ≔
begin
  assume r;
  refine λ x hx, ind_eq (field_def r) (λ w, x ∈ w) (UnI1 x (domain r) (range r) hx)
end;

opaque symbol range_subset_field (r : τ ι) : π (range r ⊆ field r) ≔
begin
  assume r;
  refine λ x hx, ind_eq (field_def r) (λ w, x ∈ w) (UnI2 x (domain r) (range r) hx)
end;

opaque symbol domain_times_range (r A : τ ι) (B : τ ι → τ ι) :
  π (r ⊆ Sigma A B) → π (r ⊆ cart_prod (domain r) (range r)) ≔
begin
  assume r A B;
  refine λ h z hz, SigmaE_h z A B (z ∈ cart_prod (domain r) (range r)) (h z hz)
      (λ x y _ _ e, ind_eq e (λ w, w ∈ cart_prod (domain r) (range r))
         (SigmaI x y (domain r) (λ _, range r)
            (domainI x y r (ind_eq (eq_sym e) (λ w, w ∈ r) hz))
            (rangeI x y r (ind_eq (eq_sym e) (λ w, w ∈ r) hz))))
end;

opaque symbol field_times_field (r A : τ ι) (B : τ ι → τ ι) :
  π (r ⊆ Sigma A B) → π (r ⊆ cart_prod (field r) (field r)) ≔
begin
  assume r A B;
  refine λ h z hz, SigmaE_h z A B (z ∈ cart_prod (field r) (field r)) (h z hz)
      (λ x y _ _ e, ind_eq e (λ w, w ∈ cart_prod (field r) (field r))
         (SigmaI x y (field r) (λ _, field r)
            (fieldI1_h x y r (ind_eq (eq_sym e) (λ w, w ∈ r) hz))
            (fieldI2_h x y r (ind_eq (eq_sym e) (λ w, w ∈ r) hz))))
end;

opaque symbol relation_field_times_field (r : τ ι) :
  π (relation r) → π (r ⊆ cart_prod (field r) (field r)) ≔
begin
  assume r hrel z hz;
  have hb : π (Ball r (λ z, `∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y))
    { refine ind_eq (eq_sym (relation_def r)) (λ p, p) hrel };
  refine ∃ₑ (hb z hz) _; assume x hx;
  refine ∃ₑ hx _; assume y e;
  have hxy : π (Pair x y ∈ r) { refine ind_eq (eq_sym e) (λ w, w ∈ r) hz };
  rewrite e;
  refine SigmaI x y (field r) (λ _, field r) (fieldI1_h x y r hxy) (fieldI2_h x y r hxy)
end;

opaque symbol field_of_prod (A : τ ι) : π (field (cart_prod A A) = A) ≔
begin
  assume A;
  refine equality_iffI (field (cart_prod A A)) A (λ x,
      ∧ᵢ (λ hx, UnE_h x A A (x ∈ A) (field_subset A A x hx) (λ h, h) (λ h, h))
         (λ hx, fieldI1_h x x (cart_prod A A) (SigmaI x x A (λ _, A) hx hx)))
end;

opaque symbol field_0 : π (field empty = empty) ≔
begin
  refine equals0I (field empty) (λ y hy, fieldE y empty ⊥ hy
      (λ x h, not_mem_empty (Pair y x) h) (λ x h, not_mem_empty (Pair x y) h))
end;

opaque symbol field_cons (a b r : τ ι) :
  π (field (cons (Pair a b) r) = cons a (cons b (field r))) ≔
begin
  assume a b r;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume hz;
    refine fieldE z (cons (Pair a b) r) _ hz _ _
    { assume x h;
      refine consE_h (Pair z x) (Pair a b) r _ h _ _
      { assume e; rewrite (Pair_inject1 z x a b e); refine consI1 a (cons b (field r)) }
      { assume h2; refine consI2 z a (cons b (field r)) (consI2 z b (field r) (fieldI1_h z x r h2)) } }
    { assume x h;
      refine consE_h (Pair x z) (Pair a b) r _ h _ _
      { assume e; rewrite (Pair_inject2 x z a b e);
        refine consI2 b a (cons b (field r)) (consI1 b (field r)) }
      { assume h2; refine consI2 z a (cons b (field r)) (consI2 z b (field r) (fieldI2_h x z r h2)) } } }
  { assume hz;
    refine consE_h z a (cons b (field r)) _ hz _ _
    { assume e; rewrite e; refine fieldI1_h a b (cons (Pair a b) r) (consI1 (Pair a b) r) }
    { assume h2;
      refine consE_h z b (field r) _ h2 _ _
      { assume e; rewrite e; refine fieldI2_h a b (cons (Pair a b) r) (consI1 (Pair a b) r) }
      { assume h3;
        refine fieldE z r _ h3 _ _
        { assume x h; refine fieldI1_h z x (cons (Pair a b) r) (consI2 (Pair z x) (Pair a b) r h) }
        { assume x h; refine fieldI2_h x z (cons (Pair a b) r) (consI2 (Pair x z) (Pair a b) r h) } } } }
end;

opaque symbol field_Un_eq (A B : τ ι) :
  π (field (Un A B) = Un (field A) (field B)) ≔
begin
  assume A B;
  refine equality_iffI (field (Un A B)) (Un (field A) (field B)) (λ z,
      ∧ᵢ (λ hz, fieldE z (Un A B) (z ∈ Un (field A) (field B)) hz
                  (λ x h, UnE_h (Pair z x) A B (z ∈ Un (field A) (field B)) h
                     (λ h1, UnI1 z (field A) (field B) (fieldI1_h z x A h1))
                     (λ h2, UnI2 z (field A) (field B) (fieldI1_h z x B h2)))
                  (λ x h, UnE_h (Pair x z) A B (z ∈ Un (field A) (field B)) h
                     (λ h1, UnI1 z (field A) (field B) (fieldI2_h x z A h1))
                     (λ h2, UnI2 z (field A) (field B) (fieldI2_h x z B h2))))
         (λ hz, UnE_h z (field A) (field B) (z ∈ field (Un A B)) hz
                  (λ h1, fieldE z A (z ∈ field (Un A B)) h1
                           (λ x h, fieldI1_h z x (Un A B) (UnI1 (Pair z x) A B h))
                           (λ x h, fieldI2_h x z (Un A B) (UnI1 (Pair x z) A B h)))
                  (λ h2, fieldE z B (z ∈ field (Un A B)) h2
                           (λ x h, fieldI1_h z x (Un A B) (UnI2 (Pair z x) A B h))
                           (λ x h, fieldI2_h x z (Un A B) (UnI2 (Pair x z) A B h)))))
end;

opaque symbol field_Int_subset (A B : τ ι) :
  π (field (Int A B) ⊆ Int (field A) (field B)) ≔
begin
  assume A B;
  refine λ z hz, fieldE z (Int A B) (z ∈ Int (field A) (field B)) hz
      (λ x h, IntI z (field A) (field B) (fieldI1_h z x A (IntD1 (Pair z x) A B h))
                (fieldI1_h z x B (IntD2 (Pair z x) A B h)))
      (λ x h, IntI z (field A) (field B) (fieldI2_h x z A (IntD1 (Pair x z) A B h))
                (fieldI2_h x z B (IntD2 (Pair x z) A B h)))
end;

opaque symbol field_Diff_subset (A B : τ ι) :
  π (Diff (field A) (field B) ⊆ field (Diff A B)) ≔
begin
  assume A B;
  refine λ z hz, fieldE z A (z ∈ field (Diff A B)) (DiffD1 z (field A) (field B) hz)
      (λ x h, fieldI1_h z x (Diff A B)
                (DiffI (Pair z x) A B h (λ hB, DiffD2 z (field A) (field B) hz (fieldI1_h z x B hB))))
      (λ x h, fieldI2_h x z (Diff A B)
                (DiffI (Pair x z) A B h (λ hB, DiffD2 z (field A) (field B) hz (fieldI2_h x z B hB))))
end;

opaque symbol field_converse (r : τ ι) : π (field (converse r) = field r) ≔
begin
  assume r;
  refine equality_iffI (field (converse r)) (field r) (λ z,
      ∧ᵢ (λ hz, fieldE z (converse r) (z ∈ field r) hz
                  (λ x h, fieldI2_h x z r (converseD z x r h))
                  (λ x h, fieldI1_h z x r (converseD x z r h)))
         (λ hz, fieldE z r (z ∈ field (converse r)) hz
                  (λ x h, fieldI2_h x z (converse r) (converseI z x r h))
                  (λ x h, fieldI1_h z x (converse r) (converseI x z r h))))
end;

// (The Union of a set of relations is a relation -- Lemma for fun_Union)
opaque symbol rel_Union (S : τ ι) :
  π (Ball S (λ x, `∃ (A : τ ι), `∃ (B : τ ι), x ⊆ cart_prod A B)) →
  π (Union S ⊆ cart_prod (domain (Union S)) (range (Union S))) ≔
begin
  assume S h z hz;
  refine UnionE_h z S _ hz _;
  assume x hzx hx;
  refine ∃ₑ (h x hx) _; assume A hA;
  refine ∃ₑ hA _; assume B hB;
  refine SigmaE_h z A (λ _, B) _ (hB z hzx) _;
  assume a b ha hb e;
  have hab : π (Pair a b ∈ Union S) { refine ind_eq (eq_sym e) (λ w, w ∈ Union S) hz };
  rewrite e;
  refine SigmaI a b (domain (Union S)) (λ _, range (Union S))
    (domainI a b (Union S) hab) (rangeI a b (Union S) hab)
end;

// (The Union of 2 relations is a relation (Lemma for fun_Un))
opaque symbol rel_Un (r A B s C D : τ ι) :
  π (r ⊆ cart_prod A B) → π (s ⊆ cart_prod C D) →
  π (Un r s ⊆ cart_prod (Un A C) (Un B D)) ≔
begin
  assume r A B s C D;
  refine λ h1 h2 z hz, UnE_h z r s (z ∈ cart_prod (Un A C) (Un B D)) hz
      (λ hr, SigmaE_h z A (λ _, B) (z ∈ cart_prod (Un A C) (Un B D)) (h1 z hr)
         (λ x y hx hy e, ind_eq e (λ w, w ∈ cart_prod (Un A C) (Un B D))
            (SigmaI x y (Un A C) (λ _, Un B D) (UnI1 x A C hx) (UnI1 y B D hy))))
      (λ hs, SigmaE_h z C (λ _, D) (z ∈ cart_prod (Un A C) (Un B D)) (h2 z hs)
         (λ x y hx hy e, ind_eq e (λ w, w ∈ cart_prod (Un A C) (Un B D))
            (SigmaI x y (Un A C) (λ _, Un B D) (UnI2 x A C hx) (UnI2 y B D hy))))
end;

opaque symbol domain_Diff_eq (a c r b : τ ι) :
  π (Pair a c ∈ r) → π (c ≠ b) →
  π (domain (Diff r (singleton (Pair a b))) = domain r) ≔
begin
  assume a c r b hac hcb;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume hx;
    refine domainE_h x (Diff r (singleton (Pair a b))) _ hx _;
    assume y hy; refine domainI x y r (DiffD1 (Pair x y) r (singleton (Pair a b)) hy) }
  { assume hx;
    refine domainE_h x r _ hx _;
    assume y hy;
    refine ∨ₑ (em (Pair x y = Pair a b)) _ _
    { assume e;
      rewrite (Pair_inject1 x y a b e);
      refine domainI a c (Diff r (singleton (Pair a b))) _;
      refine DiffI (Pair a c) r (singleton (Pair a b)) hac _;
      assume hs; refine hcb (Pair_inject2 a c a b (singletonD (Pair a c) (Pair a b) hs)) }
    { assume hne;
      refine domainI x y (Diff r (singleton (Pair a b))) _;
      refine DiffI (Pair x y) r (singleton (Pair a b)) hy _;
      assume hs; refine hne (singletonD (Pair x y) (Pair a b) hs) } }
end;

opaque symbol range_Diff_eq (c b r a : τ ι) :
  π (Pair c b ∈ r) → π (c ≠ a) →
  π (range (Diff r (singleton (Pair a b))) = range r) ≔
begin
  assume c b r a hcb hca;
  refine equality_iffI _ _ (λ y, ∧ᵢ _ _)
  { assume hy;
    refine rangeE_h y (Diff r (singleton (Pair a b))) _ hy _;
    assume x hx; refine rangeI x y r (DiffD1 (Pair x y) r (singleton (Pair a b)) hx) }
  { assume hy;
    refine rangeE_h y r _ hy _;
    assume x hx;
    refine ∨ₑ (em (Pair x y = Pair a b)) _ _
    { assume e;
      rewrite (Pair_inject2 x y a b e);
      refine rangeI c b (Diff r (singleton (Pair a b))) _;
      refine DiffI (Pair c b) r (singleton (Pair a b)) hcb _;
      assume hs; refine hca (Pair_inject1 c b a b (singletonD (Pair c b) (Pair a b) hs)) }
    { assume hne;
      refine rangeI x y (Diff r (singleton (Pair a b))) _;
      refine DiffI (Pair x y) r (singleton (Pair a b)) hx _;
      assume hs; refine hne (singletonD (Pair x y) (Pair a b) hs) } }
end;

// field_rel_subset: r ⊆ A*A → field(r) ⊆ A   (port helper, used by Order/WF)
opaque symbol field_rel_subset (r A : τ ι) :
  π (r ⊆ Sigma A (λ _, A)) → π (field r ⊆ A) ≔
begin
  assume r A;
  refine λ hsub x hx, fieldE x r (x ∈ A) hx
      (λ b hb, ∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x b A (λ _, A)) (hsub (Pair x b) hb)))
      (λ a ha, ∧ₑ₂ (∧ₑ₁ (Sigma_iff_h a x A (λ _, A)) (hsub (Pair a x) ha)))
end;

// ===========================================================================
// Image of a Set under a Function or Relation
// ===========================================================================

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

opaque symbol image_subset (r A B C : τ ι) :
  π (r ⊆ cart_prod A B) → π (Image r C ⊆ B) ≔
begin
  assume r A B C;
  refine λ h y hy, imageE y r C (y ∈ B) hy
      (λ x hxy _, ∧ₑ₂ (∧ₑ₁ (Sigma_iff_h x y A (λ _, B)) (h (Pair x y) hxy)))
end;

opaque symbol image_0 (r : τ ι) : π (Image r empty = empty) ≔
begin
  assume r;
  refine equals0I (Image r empty) (λ y hy, imageE y r empty ⊥ hy (λ x _ hx, not_mem_empty x hx))
end;

opaque symbol image_Un (r A B : τ ι) :
  π (Image r (Un A B) = Un (Image r A) (Image r B)) ≔
begin
  assume r A B;
  refine equality_iffI (Image r (Un A B)) (Un (Image r A) (Image r B)) (λ y,
      ∧ᵢ (λ hy, imageE y r (Un A B) (y ∈ Un (Image r A) (Image r B)) hy
                  (λ x hxy hx, UnE_h x A B (y ∈ Un (Image r A) (Image r B)) hx
                     (λ h1, UnI1 y (Image r A) (Image r B) (imageI x y r A hxy h1))
                     (λ h2, UnI2 y (Image r A) (Image r B) (imageI x y r B hxy h2))))
         (λ hy, UnE_h y (Image r A) (Image r B) (y ∈ Image r (Un A B)) hy
                  (λ h1, imageE y r A (y ∈ Image r (Un A B)) h1
                           (λ x hxy hx, imageI x y r (Un A B) hxy (UnI1 x A B hx)))
                  (λ h2, imageE y r B (y ∈ Image r (Un A B)) h2
                           (λ x hxy hx, imageI x y r (Un A B) hxy (UnI2 x A B hx)))))
end;

opaque symbol image_UN (r A : τ ι) (B : τ ι → τ ι) :
  π (Image r (Union (RepFun A B)) = Union (RepFun A (λ x, Image r (B x)))) ≔
begin
  assume r A B;
  refine equality_iffI (Image r (Union (RepFun A B))) (Union (RepFun A (λ x, Image r (B x)))) (λ y,
      ∧ᵢ (λ hy, imageE y r (Union (RepFun A B)) (y ∈ Union (RepFun A (λ x, Image r (B x)))) hy
                  (λ z hzy hz, UN_E z A B (y ∈ Union (RepFun A (λ x, Image r (B x)))) hz
                     (λ x hx hzx, UN_I x y A (λ x, Image r (B x)) hx (imageI z y r (B x) hzy hzx))))
         (λ hy, UN_E y A (λ x, Image r (B x)) (y ∈ Image r (Union (RepFun A B))) hy
                  (λ x hx hyx, imageE y r (B x) (y ∈ Image r (Union (RepFun A B))) hyx
                     (λ z hzy hz, imageI z y r (Union (RepFun A B)) hzy (UN_I x z A B hx hz)))))
end;

opaque symbol Collect_image_eq (A : τ ι) (B : τ ι → τ ι) (P : τ ι → Prop) (C : τ ι) :
  π (Image (Collect (Sigma A B) P) C =
     Union (RepFun A (λ x, Collect (B x) (λ y, x ∈ C ∧ P (Pair x y))))) ≔
begin
  assume A B P C;
  refine equality_iffI _ _ (λ y, ∧ᵢ _ _)
  { assume hy;
    refine imageE y (Collect (Sigma A B) P) C _ hy _;
    assume x hxy hx;
    have hS : π (x ∈ A ∧ y ∈ B x)
      { refine ∧ₑ₁ (Sigma_iff_h x y A B) (CollectD1 (Pair x y) (Sigma A B) P hxy) };
    refine UN_I x y A (λ x, Collect (B x) (λ y, x ∈ C ∧ P (Pair x y))) (∧ₑ₁ hS) _;
    refine CollectI y (B x) (λ y, x ∈ C ∧ P (Pair x y)) (∧ₑ₂ hS)
      (∧ᵢ hx (CollectD2 (Pair x y) (Sigma A B) P hxy)) }
  { assume hy;
    refine UN_E y A (λ x, Collect (B x) (λ y, x ∈ C ∧ P (Pair x y))) _ hy _;
    assume x hx hyx;
    have hc : π (x ∈ C ∧ P (Pair x y))
      { refine CollectD2 y (B x) (λ y, x ∈ C ∧ P (Pair x y)) hyx };
    refine imageI x y (Collect (Sigma A B) P) C _ (∧ₑ₁ hc);
    refine CollectI (Pair x y) (Sigma A B) P
      (SigmaI x y A B hx (CollectD1 y (B x) (λ y, x ∈ C ∧ P (Pair x y)) hyx)) (∧ₑ₂ hc) }
end;

opaque symbol image_Int_subset (r A B : τ ι) :
  π (Image r (Int A B) ⊆ Int (Image r A) (Image r B)) ≔
begin
  assume r A B;
  refine λ y hy, imageE y r (Int A B) (y ∈ Int (Image r A) (Image r B)) hy
      (λ x hxy hx, IntI y (Image r A) (Image r B) (imageI x y r A hxy (IntD1 x A B hx))
                     (imageI x y r B hxy (IntD2 x A B hx)))
end;

opaque symbol image_Int_square_subset (r A B : τ ι) :
  π (Image (Int r (cart_prod A A)) B ⊆ Int (Image r B) A) ≔
begin
  assume r A B;
  refine λ y hy, imageE y (Int r (cart_prod A A)) B (y ∈ Int (Image r B) A) hy
      (λ x hxy hx, IntI y (Image r B) A (imageI x y r B (IntD1 (Pair x y) r (cart_prod A A) hxy) hx)
                     (∧ₑ₂ (∧ₑ₁ (Sigma_iff_h x y A (λ _, A)) (IntD2 (Pair x y) r (cart_prod A A) hxy))))
end;

opaque symbol image_Int_square (B A r : τ ι) :
  π (B ⊆ A) → π (Image (Int r (cart_prod A A)) B = Int (Image r B) A) ≔
begin
  assume B A r;
  refine λ h, equality_iffI (Image (Int r (cart_prod A A)) B) (Int (Image r B) A) (λ y,
      ∧ᵢ (image_Int_square_subset r A B y)
         (λ hy, imageE y r B (y ∈ Image (Int r (cart_prod A A)) B) (IntD1 y (Image r B) A hy)
                  (λ x hxy hx, imageI x y (Int r (cart_prod A A)) B
                     (IntI (Pair x y) r (cart_prod A A) hxy
                        (SigmaI x y A (λ _, A) (h x hx) (IntD2 y (Image r B) A hy))) hx)))
end;

// (Image laws for special relations)

opaque symbol image_0_left (A : τ ι) : π (Image empty A = empty) ≔
begin
  assume A;
  refine equals0I (Image empty A) (λ y hy, imageE y empty A ⊥ hy (λ x hxy _, not_mem_empty (Pair x y) hxy))
end;

opaque symbol image_Un_left (r s A : τ ι) :
  π (Image (Un r s) A = Un (Image r A) (Image s A)) ≔
begin
  assume r s A;
  refine equality_iffI (Image (Un r s) A) (Un (Image r A) (Image s A)) (λ y,
      ∧ᵢ (λ hy, imageE y (Un r s) A (y ∈ Un (Image r A) (Image s A)) hy
                  (λ x hxy hx, UnE_h (Pair x y) r s (y ∈ Un (Image r A) (Image s A)) hxy
                     (λ h1, UnI1 y (Image r A) (Image s A) (imageI x y r A h1 hx))
                     (λ h2, UnI2 y (Image r A) (Image s A) (imageI x y s A h2 hx))))
         (λ hy, UnE_h y (Image r A) (Image s A) (y ∈ Image (Un r s) A) hy
                  (λ h1, imageE y r A (y ∈ Image (Un r s) A) h1
                           (λ x hxy hx, imageI x y (Un r s) A (UnI1 (Pair x y) r s hxy) hx))
                  (λ h2, imageE y s A (y ∈ Image (Un r s) A) h2
                           (λ x hxy hx, imageI x y (Un r s) A (UnI2 (Pair x y) r s hxy) hx))))
end;

opaque symbol image_Int_subset_left (r s A : τ ι) :
  π (Image (Int r s) A ⊆ Int (Image r A) (Image s A)) ≔
begin
  assume r s A;
  refine λ y hy, imageE y (Int r s) A (y ∈ Int (Image r A) (Image s A)) hy
      (λ x hxy hx, IntI y (Image r A) (Image s A) (imageI x y r A (IntD1 (Pair x y) r s hxy) hx)
                     (imageI x y s A (IntD2 (Pair x y) r s hxy) hx))
end;

// ===========================================================================
// Inverse Image of a Set under a Function or Relation
// ===========================================================================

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

opaque symbol vimage_subset (r A B C : τ ι) :
  π (r ⊆ cart_prod A B) → π (vimage r C ⊆ A) ≔
begin
  assume r A B C;
  refine λ h x hx, vimageE x r C (x ∈ A) hx
      (λ y hxy _, ∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x y A (λ _, B)) (h (Pair x y) hxy)))
end;

opaque symbol vimage_0 (r : τ ι) : π (vimage r empty = empty) ≔
begin
  assume r;
  refine equals0I (vimage r empty) (λ x hx, vimageE x r empty ⊥ hx (λ y _ hy, not_mem_empty y hy))
end;

opaque symbol vimage_Un (r A B : τ ι) :
  π (vimage r (Un A B) = Un (vimage r A) (vimage r B)) ≔
begin
  assume r A B;
  refine equality_iffI (vimage r (Un A B)) (Un (vimage r A) (vimage r B)) (λ x,
      ∧ᵢ (λ hx, vimageE x r (Un A B) (x ∈ Un (vimage r A) (vimage r B)) hx
                  (λ y hxy hy, UnE_h y A B (x ∈ Un (vimage r A) (vimage r B)) hy
                     (λ h1, UnI1 x (vimage r A) (vimage r B) (vimageI x y r A hxy h1))
                     (λ h2, UnI2 x (vimage r A) (vimage r B) (vimageI x y r B hxy h2))))
         (λ hx, UnE_h x (vimage r A) (vimage r B) (x ∈ vimage r (Un A B)) hx
                  (λ h1, vimageE x r A (x ∈ vimage r (Un A B)) h1
                           (λ y hxy hy, vimageI x y r (Un A B) hxy (UnI1 y A B hy)))
                  (λ h2, vimageE x r B (x ∈ vimage r (Un A B)) h2
                           (λ y hxy hy, vimageI x y r (Un A B) hxy (UnI2 y A B hy)))))
end;

opaque symbol vimage_Int_subset (r A B : τ ι) :
  π (vimage r (Int A B) ⊆ Int (vimage r A) (vimage r B)) ≔
begin
  assume r A B;
  refine λ x hx, vimageE x r (Int A B) (x ∈ Int (vimage r A) (vimage r B)) hx
      (λ y hxy hy, IntI x (vimage r A) (vimage r B) (vimageI x y r A hxy (IntD1 y A B hy))
                     (vimageI x y r B hxy (IntD2 y A B hy)))
end;

opaque symbol vimage_eq_UN (f B : τ ι) :
  π (vimage f B = Union (RepFun B (λ y, vimage f (singleton y)))) ≔
begin
  assume f B;
  refine equality_iffI (vimage f B) (Union (RepFun B (λ y, vimage f (singleton y)))) (λ x,
      ∧ᵢ (λ hx, vimageE x f B (x ∈ Union (RepFun B (λ y, vimage f (singleton y)))) hx
                  (λ y hxy hy, UN_I y x B (λ y, vimage f (singleton y)) hy
                                 (vimageI x y f (singleton y) hxy (singletonI y))))
         (λ hx, UN_E x B (λ y, vimage f (singleton y)) (x ∈ vimage f B) hx
                  (λ y hy hxy, vimageE x f (singleton y) (x ∈ vimage f B) hxy
                     (λ z hxz hz, vimageI x z f B hxz
                                    (ind_eq (singletonD z y hz) (λ w, w ∈ B) hy)))))
end;

// function(f) unfolded (Isabelle proves these lemmas by `unfold function_def`)
private opaque symbol function_unfold_h (f : τ ι) :
  π (function f) →
  Π (x y : τ ι), π (Pair x y ∈ f) → Π (y' : τ ι), π (Pair x y' ∈ f) → π (y = y') ≔
begin
  assume f;
  refine λ hf, ind_eq (eq_sym (function_def f)) (λ p, p) hf
end;

opaque symbol function_vimage_Int (f A B : τ ι) :
  π (function f) → π (vimage f (Int A B) = Int (vimage f A) (vimage f B)) ≔
begin
  assume f A B;
  refine λ hf, equality_iffI (vimage f (Int A B)) (Int (vimage f A) (vimage f B)) (λ x,
      ∧ᵢ (vimage_Int_subset f A B x)
         (λ hx, vimageE x f A (x ∈ vimage f (Int A B)) (IntD1 x (vimage f A) (vimage f B) hx)
                  (λ y hxy hyA, vimageE x f B (x ∈ vimage f (Int A B))
                     (IntD2 x (vimage f A) (vimage f B) hx)
                     (λ z hxz hzB, vimageI x y f (Int A B) hxy
                        (IntI y A B hyA (ind_eq (function_unfold_h f hf x y hxy z hxz)
                                            (λ w, w ∈ B) hzB))))))
end;

opaque symbol function_vimage_Diff (f A B : τ ι) :
  π (function f) → π (vimage f (Diff A B) = Diff (vimage f A) (vimage f B)) ≔
begin
  assume f A B;
  refine λ hf, equality_iffI (vimage f (Diff A B)) (Diff (vimage f A) (vimage f B)) (λ x,
      ∧ᵢ (λ hx, vimageE x f (Diff A B) (x ∈ Diff (vimage f A) (vimage f B)) hx
                  (λ y hxy hy, DiffI x (vimage f A) (vimage f B)
                     (vimageI x y f A hxy (DiffD1 y A B hy))
                     (λ hB, vimageE x f B ⊥ hB
                        (λ z hxz hz, DiffD2 y A B hy
                           (ind_eq (function_unfold_h f hf x y hxy z hxz) (λ w, w ∈ B) hz)))))
         (λ hx, vimageE x f A (x ∈ vimage f (Diff A B)) (DiffD1 x (vimage f A) (vimage f B) hx)
                  (λ y hxy hyA, vimageI x y f (Diff A B) hxy
                     (DiffI y A B hyA
                        (λ hyB, DiffD2 x (vimage f A) (vimage f B) hx (vimageI x y f B hxy hyB))))))
end;

opaque symbol function_image_vimage (f A : τ ι) :
  π (function f) → π (Image f (vimage f A) ⊆ A) ≔
begin
  assume f A;
  refine λ hf y hy, imageE y f (vimage f A) (y ∈ A) hy
      (λ x hxy hx, vimageE x f A (y ∈ A) hx
         (λ z hxz hz, ind_eq (function_unfold_h f hf x y hxy z hxz) (λ w, w ∈ A) hz))
end;

opaque symbol vimage_Int_square_subset (r A B : τ ι) :
  π (vimage (Int r (cart_prod A A)) B ⊆ Int (vimage r B) A) ≔
begin
  assume r A B;
  refine λ x hx, vimageE x (Int r (cart_prod A A)) B (x ∈ Int (vimage r B) A) hx
      (λ y hxy hy, IntI x (vimage r B) A (vimageI x y r B (IntD1 (Pair x y) r (cart_prod A A) hxy) hy)
                     (∧ₑ₁ (∧ₑ₁ (Sigma_iff_h x y A (λ _, A)) (IntD2 (Pair x y) r (cart_prod A A) hxy))))
end;

opaque symbol vimage_Int_square (B A r : τ ι) :
  π (B ⊆ A) → π (vimage (Int r (cart_prod A A)) B = Int (vimage r B) A) ≔
begin
  assume B A r;
  refine λ h, equality_iffI (vimage (Int r (cart_prod A A)) B) (Int (vimage r B) A) (λ x,
      ∧ᵢ (vimage_Int_square_subset r A B x)
         (λ hx, vimageE x r B (x ∈ vimage (Int r (cart_prod A A)) B) (IntD1 x (vimage r B) A hx)
                  (λ y hxy hy, vimageI x y (Int r (cart_prod A A)) B
                     (IntI (Pair x y) r (cart_prod A A) hxy
                        (SigmaI x y A (λ _, A) (IntD2 x (vimage r B) A hx) (h y hy))) hy)))
end;

// (Inverse image laws for special relations)

opaque symbol vimage_0_left (A : τ ι) : π (vimage empty A = empty) ≔
begin
  assume A;
  refine equals0I (vimage empty A) (λ x hx, vimageE x empty A ⊥ hx (λ y hxy _, not_mem_empty (Pair x y) hxy))
end;

opaque symbol vimage_Un_left (r s A : τ ι) :
  π (vimage (Un r s) A = Un (vimage r A) (vimage s A)) ≔
begin
  assume r s A;
  refine equality_iffI (vimage (Un r s) A) (Un (vimage r A) (vimage s A)) (λ x,
      ∧ᵢ (λ hx, vimageE x (Un r s) A (x ∈ Un (vimage r A) (vimage s A)) hx
                  (λ y hxy hy, UnE_h (Pair x y) r s (x ∈ Un (vimage r A) (vimage s A)) hxy
                     (λ h1, UnI1 x (vimage r A) (vimage s A) (vimageI x y r A h1 hy))
                     (λ h2, UnI2 x (vimage r A) (vimage s A) (vimageI x y s A h2 hy))))
         (λ hx, UnE_h x (vimage r A) (vimage s A) (x ∈ vimage (Un r s) A) hx
                  (λ h1, vimageE x r A (x ∈ vimage (Un r s) A) h1
                           (λ y hxy hy, vimageI x y (Un r s) A (UnI1 (Pair x y) r s hxy) hy))
                  (λ h2, vimageE x s A (x ∈ vimage (Un r s) A) h2
                           (λ y hxy hy, vimageI x y (Un r s) A (UnI2 (Pair x y) r s hxy) hy))))
end;

opaque symbol vimage_Int_subset_left (r s A : τ ι) :
  π (vimage (Int r s) A ⊆ Int (vimage r A) (vimage s A)) ≔
begin
  assume r s A;
  refine λ x hx, vimageE x (Int r s) A (x ∈ Int (vimage r A) (vimage s A)) hx
      (λ y hxy hy, IntI x (vimage r A) (vimage s A) (vimageI x y r A (IntD1 (Pair x y) r s hxy) hy)
                     (vimageI x y s A (IntD2 (Pair x y) r s hxy) hy))
end;

// ---------------------------------------------------------------------------
// Port helpers: transparent names for Isabelle's r-``{a}, r``{a}, r-``X
// (their unfolding IS the Isabelle term, so statements using them are
// verbatim), identity relation.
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

// id_rel(A) = { Pair(x,x) | x ∈ A }
symbol id_rel (A : τ ι) : τ ι ≔ RepFun A (λ x, Pair x x);

// ===========================================================================
// Converse
// ===========================================================================

opaque symbol converse_Un (A B : τ ι) :
  π (converse (Un A B) = Un (converse A) (converse B)) ≔
begin
  assume A B;
  refine equality_iffI (converse (Un A B)) (Un (converse A) (converse B)) (λ z,
      ∧ᵢ (λ hz, converseE_h z (Un A B) (z ∈ Un (converse A) (converse B)) hz
                  (λ x y e hxy, ind_eq e (λ w, w ∈ Un (converse A) (converse B))
                     (UnE_h (Pair x y) A B (Pair y x ∈ Un (converse A) (converse B)) hxy
                        (λ h1, UnI1 (Pair y x) (converse A) (converse B) (converseI x y A h1))
                        (λ h2, UnI2 (Pair y x) (converse A) (converse B) (converseI x y B h2)))))
         (λ hz, UnE_h z (converse A) (converse B) (z ∈ converse (Un A B)) hz
                  (λ h1, converseE_h z A (z ∈ converse (Un A B)) h1
                     (λ x y e hxy, ind_eq e (λ w, w ∈ converse (Un A B))
                        (converseI x y (Un A B) (UnI1 (Pair x y) A B hxy))))
                  (λ h2, converseE_h z B (z ∈ converse (Un A B)) h2
                     (λ x y e hxy, ind_eq e (λ w, w ∈ converse (Un A B))
                        (converseI x y (Un A B) (UnI2 (Pair x y) A B hxy))))))
end;

opaque symbol converse_Int (A B : τ ι) :
  π (converse (Int A B) = Int (converse A) (converse B)) ≔
begin
  assume A B;
  refine equality_iffI (converse (Int A B)) (Int (converse A) (converse B)) (λ z,
      ∧ᵢ (λ hz, converseE_h z (Int A B) (z ∈ Int (converse A) (converse B)) hz
                  (λ x y e hxy, ind_eq e (λ w, w ∈ Int (converse A) (converse B))
                     (IntI (Pair y x) (converse A) (converse B)
                        (converseI x y A (IntD1 (Pair x y) A B hxy))
                        (converseI x y B (IntD2 (Pair x y) A B hxy)))))
         (λ hz, converseE_h z A (z ∈ converse (Int A B)) (IntD1 z (converse A) (converse B) hz)
                  (λ x y e hxy, ind_eq e (λ w, w ∈ converse (Int A B))
                     (converseI x y (Int A B)
                        (IntI (Pair x y) A B hxy
                           (converseD y x B (ind_eq (eq_sym e) (λ w, w ∈ converse B)
                                               (IntD2 z (converse A) (converse B) hz))))))))
end;

opaque symbol converse_Diff (A B : τ ι) :
  π (converse (Diff A B) = Diff (converse A) (converse B)) ≔
begin
  assume A B;
  refine equality_iffI (converse (Diff A B)) (Diff (converse A) (converse B)) (λ z,
      ∧ᵢ (λ hz, converseE_h z (Diff A B) (z ∈ Diff (converse A) (converse B)) hz
                  (λ x y e hxy, ind_eq e (λ w, w ∈ Diff (converse A) (converse B))
                     (DiffI (Pair y x) (converse A) (converse B)
                        (converseI x y A (DiffD1 (Pair x y) A B hxy))
                        (λ hB, DiffD2 (Pair x y) A B hxy (converseD y x B hB)))))
         (λ hz, converseE_h z A (z ∈ converse (Diff A B)) (DiffD1 z (converse A) (converse B) hz)
                  (λ x y e hxy, ind_eq e (λ w, w ∈ converse (Diff A B))
                     (converseI x y (Diff A B)
                        (DiffI (Pair x y) A B hxy
                           (λ hB, DiffD2 z (converse A) (converse B) hz
                                    (ind_eq e (λ w, w ∈ converse B) (converseI x y B hB))))))))
end;

opaque symbol converse_UN (A : τ ι) (B : τ ι → τ ι) :
  π (converse (Union (RepFun A B)) = Union (RepFun A (λ x, converse (B x)))) ≔
begin
  assume A B;
  refine equality_iffI (converse (Union (RepFun A B))) (Union (RepFun A (λ x, converse (B x)))) (λ z,
      ∧ᵢ (λ hz, converseE_h z (Union (RepFun A B)) (z ∈ Union (RepFun A (λ x, converse (B x)))) hz
                  (λ x y e hxy, UN_E (Pair x y) A B (z ∈ Union (RepFun A (λ x, converse (B x)))) hxy
                     (λ a ha h, UN_I a z A (λ x, converse (B x)) ha
                                  (ind_eq e (λ w, w ∈ converse (B a)) (converseI x y (B a) h)))))
         (λ hz, UN_E z A (λ x, converse (B x)) (z ∈ converse (Union (RepFun A B))) hz
                  (λ a ha h, converseE_h z (B a) (z ∈ converse (Union (RepFun A B))) h
                     (λ x y e hxy, ind_eq e (λ w, w ∈ converse (Union (RepFun A B)))
                        (converseI x y (Union (RepFun A B)) (UN_I a (Pair x y) A B ha hxy))))))
end;

opaque symbol converse_INT (A : τ ι) (B : τ ι → τ ι) :
  π (converse (Inter (RepFun A B)) = Inter (RepFun A (λ x, converse (B x)))) ≔
begin
  assume A B;
  refine equality_iffI _ _ (λ z, ∧ᵢ _ _)
  { assume hz;
    refine converseE_h z (Inter (RepFun A B)) _ hz _;
    assume x y e hxy;
    have hA : π (A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff (Pair x y) A B) hxy) };
    rewrite e;
    refine INT_I (Pair y x) A (λ x, converse (B x))
      (λ a ha, converseI x y (B a) (INT_E (Pair x y) a A B hxy ha)) hA }
  { assume hz;
    have hA : π (A ≠ empty) { refine ∧ₑ₂ (∧ₑ₁ (INT_iff z A (λ x, converse (B x))) hz) };
    refine not_emptyE A _ hA _;
    assume a0 ha0;
    refine converseE_h z (B a0) _ (INT_E z a0 A (λ x, converse (B x)) hz ha0) _;
    assume x y e hxy0;
    rewrite e;
    refine converseI x y (Inter (RepFun A B)) _;
    refine INT_I (Pair x y) A B _ hA;
    assume a ha;
    refine converseD y x (B a)
      (ind_eq (eq_sym e) (λ w, w ∈ converse (B a)) (INT_E z a A (λ x, converse (B x)) hz ha)) }
end;

// ===========================================================================
// Powerset Operator
// ===========================================================================

// Pow_mono: A ⊆ B → Pow(A) ⊆ Pow(B)   (Isabelle func.thy)
opaque symbol Pow_mono (A B : τ ι) :
  π (A ⊆ B) → π (Pow A ⊆ Pow B) ≔
begin
  assume A B hAB X hX;
  refine PowI X B (subset_trans X A B (PowD X A hX) hAB)
end;

opaque symbol Pow_0 : π (Pow empty = singleton empty) ≔
begin
  refine equality_iffI (Pow empty) (singleton empty) (λ x,
      ∧ᵢ (λ hx, ∧ₑ₂ (singleton_iff x empty) (subset_empty x (PowD x empty hx)))
         (λ hx, ind_eq (singletonD x empty hx) (λ w, w ∈ Pow empty) (Pow_bottom empty)))
end;

opaque symbol Pow_insert (a A : τ ι) :
  π (Pow (cons a A) = Un (Pow A) (RepFun (Pow A) (λ X, cons a X))) ≔
begin
  assume a A;
  refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
  { assume hx;
    have hsub : π (x ⊆ cons a A) { refine PowD x (cons a A) hx };
    refine ∨ₑ (em (a ∈ x)) _ _
    { assume ha;
      refine UnI2 x (Pow A) (RepFun (Pow A) (λ X, cons a X)) _;
      refine RepFun_eqI x (Diff x (singleton a)) (Pow A) (λ X, cons a X)
        (eq_sym (cons_Diff a x ha)) _;
      refine PowI (Diff x (singleton a)) A _;
      assume y hy;
      refine consE_h y a A _ (hsub y (DiffD1 y x (singleton a) hy)) _ (λ h, h);
      assume e;
      refine ⊥ₑ (DiffD2 y x (singleton a) hy (∧ₑ₂ (singleton_iff y a) e)) }
    { assume hna;
      refine UnI1 x (Pow A) (RepFun (Pow A) (λ X, cons a X)) _;
      refine PowI x A _;
      assume y hy;
      refine consE_h y a A _ (hsub y hy) _ (λ h, h);
      assume e;
      refine ⊥ₑ (hna (ind_eq (eq_sym e) (λ w, w ∈ x) hy)) } }
  { assume hx;
    refine UnE_h x (Pow A) (RepFun (Pow A) (λ X, cons a X)) _ hx _ _
    { assume h1;
      refine PowI x (cons a A) (subset_trans x A (cons a A) (PowD x A h1) (subset_consI A a)) }
    { assume h2;
      refine RepFunE x (Pow A) (λ X, cons a X) _ h2 _;
      assume X hX e;
      rewrite e;
      refine PowI (cons a X) (cons a A)
        (cons_subsetI a (cons a A) X (consI1 a A)
           (subset_trans X A (cons a A) (PowD X A hX) (subset_consI A a))) } }
end;

opaque symbol Un_Pow_subset (A B : τ ι) : π (Un (Pow A) (Pow B) ⊆ Pow (Un A B)) ≔
begin
  assume A B;
  refine λ x hx, UnE_h x (Pow A) (Pow B) (x ∈ Pow (Un A B)) hx
      (λ h, PowI x (Un A B) (λ y hy, UnI1 y A B (PowD x A h y hy)))
      (λ h, PowI x (Un A B) (λ y hy, UnI2 y A B (PowD x B h y hy)))
end;

opaque symbol UN_Pow_subset (A : τ ι) (B : τ ι → τ ι) :
  π (Union (RepFun A (λ x, Pow (B x))) ⊆ Pow (Union (RepFun A B))) ≔
begin
  assume A B;
  refine λ z hz, UN_E z A (λ x, Pow (B x)) (z ∈ Pow (Union (RepFun A B))) hz
      (λ x hx hzx, PowI z (Union (RepFun A B)) (λ y hy, UN_I x y A B hx (PowD z (B x) hzx y hy)))
end;

opaque symbol subset_Pow_Union (A : τ ι) : π (A ⊆ Pow (Union A)) ≔
begin
  assume A;
  refine λ x hx, PowI x (Union A) (λ y hy, UnionI y x A hy hx)
end;

opaque symbol Union_Pow_eq (A : τ ι) : π (Union (Pow A) = A) ≔
begin
  assume A;
  refine equality_iffI (Union (Pow A)) A (λ x,
      ∧ᵢ (λ hx, UnionE_h x (Pow A) (x ∈ A) hx (λ D hxD hD, PowD D A hD x hxD))
         (λ hx, UnionI x A (Pow A) hx (Pow_top A)))
end;

opaque symbol Union_Pow_iff (A B : τ ι) :
  π ((Union A ∈ Pow B) ⇔ (A ∈ Pow (Pow B))) ≔
begin
  assume A B;
  refine ∧ᵢ (λ h, PowI A (Pow B) (λ x hx, PowI x B (λ y hy, PowD (Union A) B h y (UnionI y x A hy hx))))
       (λ h, PowI (Union A) B (λ y hy, UnionE_h y A (y ∈ B) hy
                (λ x hyx hx, PowD x B (PowD A (Pow B) h x hx) y hyx)))
end;

opaque symbol Pow_Int_eq (A B : τ ι) : π (Pow (Int A B) = Int (Pow A) (Pow B)) ≔
begin
  assume A B;
  refine equality_iffI (Pow (Int A B)) (Int (Pow A) (Pow B)) (λ x,
      ∧ᵢ (λ hx, IntI x (Pow A) (Pow B)
                  (PowI x A (λ y hy, IntD1 y A B (PowD x (Int A B) hx y hy)))
                  (PowI x B (λ y hy, IntD2 y A B (PowD x (Int A B) hx y hy))))
         (λ hx, PowI x (Int A B) (λ y hy, IntI y A B (PowD x A (IntD1 x (Pow A) (Pow B) hx) y hy)
                                            (PowD x B (IntD2 x (Pow A) (Pow B) hx) y hy))))
end;

opaque symbol Pow_INT_eq (A : τ ι) (B : τ ι → τ ι) :
  π (A ≠ empty) → π (Pow (Inter (RepFun A B)) = Inter (RepFun A (λ x, Pow (B x)))) ≔
begin
  assume A B;
  refine λ hne, equality_iffI (Pow (Inter (RepFun A B))) (Inter (RepFun A (λ x, Pow (B x)))) (λ z,
      ∧ᵢ (λ hz, INT_I z A (λ x, Pow (B x))
                  (λ x hx, PowI z (B x) (λ y hy, INT_E y x A B (PowD z (Inter (RepFun A B)) hz y hy) hx))
                  hne)
         (λ hz, PowI z (Inter (RepFun A B))
                  (λ y hy, INT_I y A B (λ x hx, PowD z (B x) (INT_E z x A (λ x, Pow (B x)) hz hx) y hy)
                             hne)))
end;

// ===========================================================================
// RepFun
// ===========================================================================

opaque symbol RepFun_subset (A : τ ι) (f : τ ι → τ ι) (B : τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (f x ∈ B)) → π (RepFun A f ⊆ B) ≔
begin
  assume A f B;
  refine λ h y hy, RepFunE y A f (y ∈ B) hy (λ x hx e, ind_eq e (λ w, w ∈ B) (h x hx))
end;

opaque symbol RepFun_eq_0_iff (A : τ ι) (f : τ ι → τ ι) :
  π ((RepFun A f = empty) ⇔ (A = empty)) ≔
begin
  assume A f;
  refine ∧ᵢ (λ e, equals0I A (λ x hx, equals0D (RepFun A f) (f x) e (RepFunI x A f hx)))
       (λ e, equals0I (RepFun A f) (λ y hy, RepFunE y A f ⊥ hy (λ x hx _, equals0D A x e hx)))
end;

opaque symbol RepFun_constant (A c : τ ι) :
  π (RepFun A (λ _, c) = If (A = empty) empty (singleton c)) ≔
begin
  assume A c;
  refine ∨ₑ (em (A = empty)) _ _
  { assume e;
    rewrite (if_P (A = empty) empty (singleton c) e);
    refine ∧ₑ₂ (RepFun_eq_0_iff A (λ _, c)) e }
  { assume hne;
    rewrite (if_not_P (A = empty) empty (singleton c) hne);
    refine equality_iffI _ _ (λ y, ∧ᵢ _ _)
    { assume hy;
      refine RepFunE y A (λ _, c) _ hy (λ x _ e, ∧ₑ₂ (singleton_iff y c) e) }
    { assume hy;
      refine not_emptyE A _ hne (λ a ha, RepFun_eqI y a A (λ _, c) (singletonD y c hy) ha) } }
end;

// ===========================================================================
// Collect
// ===========================================================================

opaque symbol Collect_Un (A B : τ ι) (P : τ ι → Prop) :
  π (Collect (Un A B) P = Un (Collect A P) (Collect B P)) ≔
begin
  assume A B P;
  refine equality_iffI (Collect (Un A B) P) (Un (Collect A P) (Collect B P)) (λ x,
      ∧ᵢ (λ hx, UnE_h x A B (x ∈ Un (Collect A P) (Collect B P)) (CollectD1 x (Un A B) P hx)
                  (λ h1, UnI1 x (Collect A P) (Collect B P) (CollectI x A P h1 (CollectD2 x (Un A B) P hx)))
                  (λ h2, UnI2 x (Collect A P) (Collect B P) (CollectI x B P h2 (CollectD2 x (Un A B) P hx))))
         (λ hx, UnE_h x (Collect A P) (Collect B P) (x ∈ Collect (Un A B) P) hx
                  (λ h1, CollectI x (Un A B) P (UnI1 x A B (CollectD1 x A P h1)) (CollectD2 x A P h1))
                  (λ h2, CollectI x (Un A B) P (UnI2 x A B (CollectD1 x B P h2)) (CollectD2 x B P h2))))
end;

opaque symbol Collect_Int (A B : τ ι) (P : τ ι → Prop) :
  π (Collect (Int A B) P = Int (Collect A P) (Collect B P)) ≔
begin
  assume A B P;
  refine equality_iffI (Collect (Int A B) P) (Int (Collect A P) (Collect B P)) (λ x,
      ∧ᵢ (λ hx, IntI x (Collect A P) (Collect B P)
                  (CollectI x A P (IntD1 x A B (CollectD1 x (Int A B) P hx)) (CollectD2 x (Int A B) P hx))
                  (CollectI x B P (IntD2 x A B (CollectD1 x (Int A B) P hx)) (CollectD2 x (Int A B) P hx)))
         (λ hx, CollectI x (Int A B) P
                  (IntI x A B (CollectD1 x A P (IntD1 x (Collect A P) (Collect B P) hx))
                     (CollectD1 x B P (IntD2 x (Collect A P) (Collect B P) hx)))
                  (CollectD2 x A P (IntD1 x (Collect A P) (Collect B P) hx))))
end;

opaque symbol Collect_Diff (A B : τ ι) (P : τ ι → Prop) :
  π (Collect (Diff A B) P = Diff (Collect A P) (Collect B P)) ≔
begin
  assume A B P;
  refine equality_iffI (Collect (Diff A B) P) (Diff (Collect A P) (Collect B P)) (λ x,
      ∧ᵢ (λ hx, DiffI x (Collect A P) (Collect B P)
                  (CollectI x A P (DiffD1 x A B (CollectD1 x (Diff A B) P hx)) (CollectD2 x (Diff A B) P hx))
                  (λ h, DiffD2 x A B (CollectD1 x (Diff A B) P hx) (CollectD1 x B P h)))
         (λ hx, CollectI x (Diff A B) P
                  (DiffI x A B (CollectD1 x A P (DiffD1 x (Collect A P) (Collect B P) hx))
                     (λ hB, DiffD2 x (Collect A P) (Collect B P) hx
                              (CollectI x B P hB (CollectD2 x A P (DiffD1 x (Collect A P) (Collect B P) hx)))))
                  (CollectD2 x A P (DiffD1 x (Collect A P) (Collect B P) hx))))
end;

opaque symbol Collect_cons (a B : τ ι) (P : τ ι → Prop) :
  π (Collect (cons a B) P = If (P a) (cons a (Collect B P)) (Collect B P)) ≔
begin
  assume a B P;
  refine ∨ₑ (em (P a)) _ _
  { assume hP;
    rewrite (if_P (P a) (cons a (Collect B P)) (Collect B P) hP);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume hx;
      refine consE_h x a B _ (CollectD1 x (cons a B) P hx) _ _
      { assume e; rewrite e; refine consI1 a (Collect B P) }
      { assume h; refine consI2 x a (Collect B P) (CollectI x B P h (CollectD2 x (cons a B) P hx)) } }
    { assume hx;
      refine consE_h x a (Collect B P) _ hx _ _
      { assume e; rewrite e; refine CollectI a (cons a B) P (consI1 a B) hP }
      { assume h;
        refine CollectI x (cons a B) P (consI2 x a B (CollectD1 x B P h)) (CollectD2 x B P h) } } }
  { assume hnP;
    rewrite (if_not_P (P a) (cons a (Collect B P)) (Collect B P) hnP);
    refine equality_iffI _ _ (λ x, ∧ᵢ _ _)
    { assume hx;
      refine consE_h x a B _ (CollectD1 x (cons a B) P hx) _ _
      { assume e; refine ⊥ₑ (hnP (ind_eq (eq_sym e) P (CollectD2 x (cons a B) P hx))) }
      { assume h; refine CollectI x B P h (CollectD2 x (cons a B) P hx) } }
    { assume hx;
      refine CollectI x (cons a B) P (consI2 x a B (CollectD1 x B P hx)) (CollectD2 x B P hx) } }
end;

opaque symbol Int_Collect_self_eq (A : τ ι) (P : τ ι → Prop) :
  π (Int A (Collect A P) = Collect A P) ≔
begin
  assume A P;
  refine equality_iffI (Int A (Collect A P)) (Collect A P) (λ x,
      ∧ᵢ (λ hx, IntD2 x A (Collect A P) hx)
         (λ hx, IntI x A (Collect A P) (CollectD1 x A P hx) hx))
end;

opaque symbol Collect_Collect_eq (A : τ ι) (P Q : τ ι → Prop) :
  π (Collect (Collect A P) Q = Collect A (λ x, P x ∧ Q x)) ≔
begin
  assume A P Q;
  refine equality_iffI (Collect (Collect A P) Q) (Collect A (λ x, P x ∧ Q x)) (λ x,
      ∧ᵢ (λ hx, CollectI x A (λ x, P x ∧ Q x) (CollectD1 x A P (CollectD1 x (Collect A P) Q hx))
                  (∧ᵢ (CollectD2 x A P (CollectD1 x (Collect A P) Q hx)) (CollectD2 x (Collect A P) Q hx)))
         (λ hx, CollectI x (Collect A P) Q
                  (CollectI x A P (CollectD1 x A (λ x, P x ∧ Q x) hx)
                     (∧ₑ₁ (CollectD2 x A (λ x, P x ∧ Q x) hx)))
                  (∧ₑ₂ (CollectD2 x A (λ x, P x ∧ Q x) hx))))
end;

opaque symbol Collect_Int_Collect_eq (A : τ ι) (P Q : τ ι → Prop) :
  π (Int (Collect A P) (Collect A Q) = Collect A (λ x, P x ∧ Q x)) ≔
begin
  assume A P Q;
  refine equality_iffI (Int (Collect A P) (Collect A Q)) (Collect A (λ x, P x ∧ Q x)) (λ x,
      ∧ᵢ (λ hx, CollectI x A (λ x, P x ∧ Q x) (CollectD1 x A P (IntD1 x (Collect A P) (Collect A Q) hx))
                  (∧ᵢ (CollectD2 x A P (IntD1 x (Collect A P) (Collect A Q) hx))
                      (CollectD2 x A Q (IntD2 x (Collect A P) (Collect A Q) hx))))
         (λ hx, IntI x (Collect A P) (Collect A Q)
                  (CollectI x A P (CollectD1 x A (λ x, P x ∧ Q x) hx) (∧ₑ₁ (CollectD2 x A (λ x, P x ∧ Q x) hx)))
                  (CollectI x A Q (CollectD1 x A (λ x, P x ∧ Q x) hx) (∧ₑ₂ (CollectD2 x A (λ x, P x ∧ Q x) hx)))))
end;

opaque symbol Collect_Union_eq (A : τ ι) (B : τ ι → τ ι) (P : τ ι → Prop) :
  π (Collect (Union (RepFun A B)) P = Union (RepFun A (λ x, Collect (B x) P))) ≔
begin
  assume A B P;
  refine equality_iffI (Collect (Union (RepFun A B)) P) (Union (RepFun A (λ x, Collect (B x) P))) (λ z,
      ∧ᵢ (λ hz, UN_E z A B (z ∈ Union (RepFun A (λ x, Collect (B x) P)))
                  (CollectD1 z (Union (RepFun A B)) P hz)
                  (λ x hx hzx, UN_I x z A (λ x, Collect (B x) P) hx
                                 (CollectI z (B x) P hzx (CollectD2 z (Union (RepFun A B)) P hz))))
         (λ hz, UN_E z A (λ x, Collect (B x) P) (z ∈ Collect (Union (RepFun A B)) P) hz
                  (λ x hx h, CollectI z (Union (RepFun A B)) P (UN_I x z A B hx (CollectD1 z (B x) P h))
                               (CollectD2 z (B x) P h))))
end;

opaque symbol Collect_Int_left (A : τ ι) (P : τ ι → Prop) (B : τ ι) :
  π (Int (Collect A P) B = Collect (Int A B) P) ≔
begin
  assume A P B;
  refine equality_iffI (Int (Collect A P) B) (Collect (Int A B) P) (λ x,
      ∧ᵢ (λ hx, CollectI x (Int A B) P
                  (IntI x A B (CollectD1 x A P (IntD1 x (Collect A P) B hx)) (IntD2 x (Collect A P) B hx))
                  (CollectD2 x A P (IntD1 x (Collect A P) B hx)))
         (λ hx, IntI x (Collect A P) B
                  (CollectI x A P (IntD1 x A B (CollectD1 x (Int A B) P hx)) (CollectD2 x (Int A B) P hx))
                  (IntD2 x A B (CollectD1 x (Int A B) P hx))))
end;

opaque symbol Collect_Int_right (A B : τ ι) (P : τ ι → Prop) :
  π (Int A (Collect B P) = Collect (Int A B) P) ≔
begin
  assume A B P;
  refine equality_iffI (Int A (Collect B P)) (Collect (Int A B) P) (λ x,
      ∧ᵢ (λ hx, CollectI x (Int A B) P
                  (IntI x A B (IntD1 x A (Collect B P) hx) (CollectD1 x B P (IntD2 x A (Collect B P) hx)))
                  (CollectD2 x B P (IntD2 x A (Collect B P) hx)))
         (λ hx, IntI x A (Collect B P) (IntD1 x A B (CollectD1 x (Int A B) P hx))
                  (CollectI x B P (IntD2 x A B (CollectD1 x (Int A B) P hx)) (CollectD2 x (Int A B) P hx))))
end;

opaque symbol Collect_disj_eq (A : τ ι) (P Q : τ ι → Prop) :
  π (Collect A (λ x, P x ∨ Q x) = Un (Collect A P) (Collect A Q)) ≔
begin
  assume A P Q;
  refine equality_iffI (Collect A (λ x, P x ∨ Q x)) (Un (Collect A P) (Collect A Q)) (λ x,
      ∧ᵢ (λ hx, ∨ₑ (CollectD2 x A (λ x, P x ∨ Q x) hx)
                  (λ hP, UnI1 x (Collect A P) (Collect A Q) (CollectI x A P (CollectD1 x A (λ x, P x ∨ Q x) hx) hP))
                  (λ hQ, UnI2 x (Collect A P) (Collect A Q) (CollectI x A Q (CollectD1 x A (λ x, P x ∨ Q x) hx) hQ)))
         (λ hx, UnE_h x (Collect A P) (Collect A Q) (x ∈ Collect A (λ x, P x ∨ Q x)) hx
                  (λ h1, CollectI x A (λ x, P x ∨ Q x) (CollectD1 x A P h1) (∨ᵢ₁ (CollectD2 x A P h1)))
                  (λ h2, CollectI x A (λ x, P x ∨ Q x) (CollectD1 x A Q h2) (∨ᵢ₂ (CollectD2 x A Q h2)))))
end;

opaque symbol Collect_conj_eq (A : τ ι) (P Q : τ ι → Prop) :
  π (Collect A (λ x, P x ∧ Q x) = Int (Collect A P) (Collect A Q)) ≔
begin
  assume A P Q;
  refine eq_sym (Collect_Int_Collect_eq A P Q)
end;
