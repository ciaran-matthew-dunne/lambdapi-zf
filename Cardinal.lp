// ZF.Cardinal — Cardinal Numbers Without the Axiom of Choice
// Complete port of isabelle-src/Cardinal.thy — every definition given and
// every lemma/theorem PROVED (2026-07-11).
// (Source: L. C. Paulson, ZF/Cardinal.thy.)
//
// Isabelle infix/binder notation is rendered with the plain function names:
//   |A|   = cardinal A      A ≈ B = eqpoll A B     A ≼ B = lepoll A B
//   A ≺ B = lesspoll A B    μ i. P i = Least (λ i, P i)
// nat (ω) = omega ;  A*B = Sigma A (λ _, B) ;  A+B = sum A B ;  A-B = Diff A B.

require open ZF.ZF_Base ZF.upair ZF.pair ZF.equalities ZF.func ZF.Fixedpt ZF.Trancl ZF.WF ZF.Perm ZF.Bool_ZF ZF.Sum ZF.Ordinal ZF.OrdQuant ZF.Nat_ZF ZF.QPair ZF.Epsilon ZF.Inductive ZF.Order ZF.OrderArith ZF.OrderType ZF.Finite;

// ===========================================================================
// Definitions
// ===========================================================================

// Least(P) ≡ THE i. Ord(i) ∧ P(i) ∧ (∀j. j<i ⟶ ¬P(j))     (least ordinal operator, binder μ)
constant symbol Least (P : τ ι → Prop) : τ ι;
constant symbol Least_def (P : τ ι → Prop) :
  π (Least P = The (λ i, Ord i ∧ P i ∧ (`∀ (j : τ ι), lt j i ⇒ ¬ P j)));

// A ≈ B ≡ ∃f. f ∈ bij(A,B)
constant symbol eqpoll (A B : τ ι) : Prop;
constant symbol eqpoll_def (A B : τ ι) :
  π (eqpoll A B = (`∃ (f : τ ι), f ∈ bij A B));

// A ≼ B ≡ ∃f. f ∈ inj(A,B)
constant symbol lepoll (A B : τ ι) : Prop;
constant symbol lepoll_def (A B : τ ι) :
  π (lepoll A B = (`∃ (f : τ ι), f ∈ inj A B));

// A ≺ B ≡ A ≼ B ∧ ¬(A ≈ B)
constant symbol lesspoll (A B : τ ι) : Prop;
constant symbol lesspoll_def (A B : τ ι) :
  π (lesspoll A B = (lepoll A B ∧ ¬ eqpoll A B));

// |A| ≡ (μ i. i ≈ A)
constant symbol cardinal (A : τ ι) : τ ι;
constant symbol cardinal_def (A : τ ι) :
  π (cardinal A = Least (λ i, eqpoll i A));

// Finite(A) ≡ ∃n∈nat. A ≈ n      (defined HERE, not in ZF.Finite)
constant symbol Finite (A : τ ι) : Prop;
constant symbol Finite_def (A : τ ι) :
  π (Finite A = Bex omega (λ n, eqpoll A n));

// Card(i) ≡ (i = |i|)
constant symbol Card (i : τ ι) : Prop;
constant symbol Card_def (i : τ ι) :
  π (Card i = (i = cardinal i));

// ===========================================================================
// The Schroeder-Bernstein Theorem
// ===========================================================================

opaque symbol decomp_bnd_mono (X g Y f : τ ι) :
  π (bnd_mono X (λ W, Diff X (Image g (Diff Y (Image f W))))) ≔
begin
  assume X g Y f;
  refine bnd_monoI X (λ W, Diff X (Image g (Diff Y (Image f W)))) _ _
  { assume z hz; refine DiffD1 z X (Image g (Diff Y (Image f X))) hz }
  { assume W1 W2 hW12 hW2X z hz;
    have hzX : π (z ∈ X) { refine DiffD1 z X (Image g (Diff Y (Image f W1))) hz };
    have hzn : π (z ∉ Image g (Diff Y (Image f W1)))
      { refine DiffD2 z X (Image g (Diff Y (Image f W1))) hz };
    refine DiffI z X (Image g (Diff Y (Image f W2))) hzX _;
    assume hzIm;
    refine hzn (Image_mono g (Diff Y (Image f W2)) (Diff Y (Image f W1))
      (Diff_mono Y (Image f W2) Y (Image f W1) (subset_refl Y)
        (Image_mono f W1 W2 hW12)) z hzIm) }
end;

opaque symbol Banach_last_equation (g Y X f : τ ι) :
  π (g ∈ Pi Y (λ _, X)) →
  π (Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))))
     = Diff X (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))) ≔
begin
  assume g Y X f hg;
  have hbm : π (bnd_mono X (λ W, Diff X (Image g (Diff Y (Image f W)))))
    { refine decomp_bnd_mono X g Y f };
  have hunf : π (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))
      = Diff X (Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))))))
    { refine lfp_unfold X (λ W, Diff X (Image g (Diff Y (Image f W)))) hbm };
  have hSX : π (Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))) ⊆ X)
    { refine Image_fun_subset g Y X
        (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))) hg };
  have hdc : π (Diff X (Diff X (Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))))))
      = Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))))
    { refine double_complement
        (Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))))
        X X hSX (subset_refl X) };
  have h1 : π (Diff X (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))
      = Image g (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))))
    { refine eq_trans (feq (Diff X) hunf) hdc };
  refine eq_sym h1
end;

// Helpers for the decomposition witnesses: A and B−A partition B when A ⊆ B.
private opaque symbol Int_Diff_disjoint (A B : τ ι) :
  π (Int A (Diff B A) = empty) ≔
begin
  assume A B;
  refine equals0I (Int A (Diff B A)) _;
  assume z hz;
  refine DiffD2 z B A (IntD2 z A (Diff B A) hz) (IntD1 z A (Diff B A) hz)
end;

private opaque symbol Un_Diff_eq (A B : τ ι) :
  π (A ⊆ B) → π (Un A (Diff B A) = B) ≔
begin
  assume A B hAB;
  refine equality_iffI (Un A (Diff B A)) B _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine ∨ₑ (UnE z A (Diff B A) hz) _ _
    { assume h; refine hAB z h }
    { assume h; refine DiffD1 z B A h } }
  { assume hzB;
    refine ∨ₑ (em (z ∈ A)) _ _
    { assume h; refine UnI1 z A (Diff B A) h }
    { assume h; refine UnI2 z A (Diff B A) (DiffI z B A hzB h) } }
end;

opaque symbol decomposition (f X Y g : τ ι) :
  π (f ∈ Pi X (λ _, Y)) → π (g ∈ Pi Y (λ _, X)) →
  π (`∃ (XA : τ ι), `∃ (XB : τ ι), `∃ (YA : τ ι), `∃ (YB : τ ι),
       (Int XA XB = empty) ∧ (Un XA XB = X) ∧ (Int YA YB = empty) ∧ (Un YA YB = Y)
       ∧ (Image f XA = YA) ∧ (Image g YB = XB)) ≔
begin
  assume f X Y g hf hg;
  refine ∃ᵢ (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))) _;
  refine ∃ᵢ (Diff X (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))) _;
  refine ∃ᵢ (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))) _;
  refine ∃ᵢ (Diff Y (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))) _;
  have hWX : π (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))) ⊆ X)
    { refine lfp_subset X (λ W, Diff X (Image g (Diff Y (Image f W)))) };
  have hfWY : π (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))) ⊆ Y)
    { refine Image_fun_subset f X Y
        (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))) hf };
  refine ∧ᵢ (Int_Diff_disjoint (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))) X) _;
  refine ∧ᵢ (Un_Diff_eq (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))) X hWX) _;
  refine ∧ᵢ (Int_Diff_disjoint (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))) Y) _;
  refine ∧ᵢ (Un_Diff_eq (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W)))))) Y hfWY) _;
  refine ∧ᵢ (eq_refl (Image f (lfp X (λ W, Diff X (Image g (Diff Y (Image f W))))))) _;
  refine Banach_last_equation g Y X f hg
end;

opaque symbol schroeder_bernstein (f X Y g : τ ι) :
  π (f ∈ inj X Y) → π (g ∈ inj Y X) → π (`∃ (h : τ ι), h ∈ bij X Y) ≔
begin
  assume f X Y g hf hg;
  refine ∃ₑ (decomposition f X Y g (inj_is_fun f X Y hf) (inj_is_fun g Y X hg)) _;
  assume XA h1;
  refine ∃ₑ h1 _;
  assume XB h2;
  refine ∃ₑ h2 _;
  assume YA h3;
  refine ∃ₑ h3 _;
  assume YB h4;
  have hIntX : π (Int XA XB = empty) { refine ∧ₑ₁ h4 };
  have hUnX : π (Un XA XB = X) { refine ∧ₑ₁ (∧ₑ₂ h4) };
  have hIntY : π (Int YA YB = empty) { refine ∧ₑ₁ (∧ₑ₂ (∧ₑ₂ h4)) };
  have hUnY : π (Un YA YB = Y) { refine ∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ h4))) };
  have hImf : π (Image f XA = YA) { refine ∧ₑ₁ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ h4)))) };
  have hImg : π (Image g YB = XB) { refine ∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ (∧ₑ₂ h4)))) };
  have hXAX : π (XA ⊆ X)
    { assume z hz; refine ind_eq (eq_sym hUnX) (λ w, z ∈ w) (UnI1 z XA XB hz) };
  have hYBY : π (YB ⊆ Y)
    { assume z hz; refine ind_eq (eq_sym hUnY) (λ w, z ∈ w) (UnI2 z YA YB hz) };
  have hbij1 : π (restrict f XA ∈ bij XA YA)
    { refine ind_eq (eq_sym hImf) (λ w, restrict f XA ∈ bij XA w)
        (restrict_bij f X Y XA hf hXAX) };
  have hbij2 : π (restrict g YB ∈ bij YB XB)
    { refine ind_eq (eq_sym hImg) (λ w, restrict g YB ∈ bij YB w)
        (restrict_bij g Y X YB hg hYBY) };
  have hbij2c : π (converse (restrict g YB) ∈ bij XB YB)
    { refine bij_converse_bij (restrict g YB) YB XB hbij2 };
  have hglue : π (Un (restrict f XA) (converse (restrict g YB)) ∈ bij (Un XA XB) (Un YA YB))
    { refine bij_disjoint_Un (restrict f XA) (converse (restrict g YB))
        XA YA XB YB hbij1 hbij2c hIntX hIntY };
  have hglue2 : π (Un (restrict f XA) (converse (restrict g YB)) ∈ bij X (Un YA YB))
    { refine ind_eq (eq_sym hUnX)
        (λ w, Un (restrict f XA) (converse (restrict g YB)) ∈ bij w (Un YA YB)) hglue };
  refine ∃ᵢ (Un (restrict f XA) (converse (restrict g YB))) _;
  refine ind_eq (eq_sym hUnY)
    (λ w, Un (restrict f XA) (converse (restrict g YB)) ∈ bij X w) hglue2
end;

// ===========================================================================
// Equipollence is an equivalence relation
// ===========================================================================

opaque symbol bij_imp_eqpoll (f A B : τ ι) :
  π (f ∈ bij A B) → π (eqpoll A B) ≔
begin
  assume f A B hf;
  rewrite eqpoll_def;
  refine ∃ᵢ f hf
end;

// eqpoll_refl = id_bij [THEN bij_imp_eqpoll] : A ≈ A
opaque symbol eqpoll_refl (A : τ ι) :
  π (eqpoll A A) ≔
begin
  assume A; refine bij_imp_eqpoll (id_fun A) A A (id_bij A)
end;

opaque symbol eqpoll_sym (X Y : τ ι) :
  π (eqpoll X Y) → π (eqpoll Y X) ≔
begin
  assume X Y h;
  have h' : π (`∃ (f : τ ι), f ∈ bij X Y)
    { refine ind_eq (eq_sym (eqpoll_def X Y)) (λ p, p) h };
  rewrite eqpoll_def;
  refine ∃ₑ h' _; assume f hf;
  refine ∃ᵢ (converse f) (bij_converse_bij f X Y hf)
end;

opaque symbol eqpoll_trans (X Y Z : τ ι) :
  π (eqpoll X Y) → π (eqpoll Y Z) → π (eqpoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  have hXY' : π (`∃ (f : τ ι), f ∈ bij X Y)
    { refine ind_eq (eq_sym (eqpoll_def X Y)) (λ p, p) hXY };
  have hYZ' : π (`∃ (f : τ ι), f ∈ bij Y Z)
    { refine ind_eq (eq_sym (eqpoll_def Y Z)) (λ p, p) hYZ };
  rewrite eqpoll_def;
  refine ∃ₑ hXY' _; assume f hf;
  refine ∃ₑ hYZ' _; assume g hg;
  refine ∃ᵢ (rcomp g f) (comp_bij g f X Y Z hf hg)
end;

// ===========================================================================
// Le-pollence is a partial ordering
// ===========================================================================

opaque symbol subset_imp_lepoll (X Y : τ ι) :
  π (X ⊆ Y) → π (lepoll X Y) ≔
begin
  assume X Y hsub;
  rewrite lepoll_def;
  refine ∃ᵢ (id_fun X) _;
  rewrite id_fun_def;
  refine lam_injective X Y (λ x, x) (λ x, x) _ _
  { assume x hx; refine hsub x hx }
  { assume x hx; refine eq_refl x }
end;

// lepoll_refl = subset_refl [THEN subset_imp_lepoll] : A ≼ A
opaque symbol lepoll_refl (A : τ ι) :
  π (lepoll A A) ≔
begin
  assume A; refine subset_imp_lepoll A A (subset_refl A)
end;

// le_imp_lepoll = le_imp_subset [THEN subset_imp_lepoll] : i ≤ j ⟹ i ≼ j
opaque symbol le_imp_lepoll (i j : τ ι) :
  π (le i j) → π (lepoll i j) ≔
begin
  assume i j hle; refine subset_imp_lepoll i j (le_imp_subset i j hle)
end;

opaque symbol eqpoll_imp_lepoll (X Y : τ ι) :
  π (eqpoll X Y) → π (lepoll X Y) ≔
begin
  assume X Y h;
  have h' : π (`∃ (f : τ ι), f ∈ bij X Y)
    { refine ind_eq (eq_sym (eqpoll_def X Y)) (λ p, p) h };
  rewrite lepoll_def;
  refine ∃ₑ h' _; assume f hf;
  refine ∃ᵢ f (bij_is_inj f X Y hf)
end;

opaque symbol lepoll_trans (X Y Z : τ ι) :
  π (lepoll X Y) → π (lepoll Y Z) → π (lepoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  have hXY' : π (`∃ (f : τ ι), f ∈ inj X Y)
    { refine ind_eq (eq_sym (lepoll_def X Y)) (λ p, p) hXY };
  have hYZ' : π (`∃ (f : τ ι), f ∈ inj Y Z)
    { refine ind_eq (eq_sym (lepoll_def Y Z)) (λ p, p) hYZ };
  rewrite lepoll_def;
  refine ∃ₑ hXY' _; assume f hf;
  refine ∃ₑ hYZ' _; assume g hg;
  refine ∃ᵢ (rcomp g f) (comp_inj g f X Y Z hf hg)
end;

opaque symbol eq_lepoll_trans (X Y Z : τ ι) :
  π (eqpoll X Y) → π (lepoll Y Z) → π (lepoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  refine lepoll_trans X Y Z (eqpoll_imp_lepoll X Y hXY) hYZ
end;

opaque symbol lepoll_eq_trans (X Y Z : τ ι) :
  π (lepoll X Y) → π (eqpoll Y Z) → π (lepoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  refine lepoll_trans X Y Z hXY (eqpoll_imp_lepoll Y Z hYZ)
end;

// Asymmetry law
opaque symbol eqpollI (X Y : τ ι) :
  π (lepoll X Y) → π (lepoll Y X) → π (eqpoll X Y) ≔
begin
  assume X Y hXY hYX;
  have hXY' : π (`∃ (f : τ ι), f ∈ inj X Y)
    { refine ind_eq (eq_sym (lepoll_def X Y)) (λ p, p) hXY };
  have hYX' : π (`∃ (f : τ ι), f ∈ inj Y X)
    { refine ind_eq (eq_sym (lepoll_def Y X)) (λ p, p) hYX };
  rewrite eqpoll_def;
  refine ∃ₑ hXY' _;
  assume f hf;
  refine ∃ₑ hYX' _;
  assume g hg;
  refine schroeder_bernstein f X Y g hf hg
end;

// schematic conclusion P
opaque symbol eqpollE (X Y : τ ι) (P : Prop) :
  π (eqpoll X Y) → (π (lepoll X Y) → π (lepoll Y X) → π P) → π P ≔
begin
  assume X Y P he hk;
  have he' : π (`∃ (f : τ ι), f ∈ bij X Y)
    { refine ind_eq (eq_sym (eqpoll_def X Y)) (λ p, p) he };
  refine ∃ₑ he' _;
  assume f hf;
  refine hk _ _
  { rewrite lepoll_def; refine ∃ᵢ f (bij_is_inj f X Y hf) }
  { rewrite lepoll_def;
    refine ∃ᵢ (converse f) (bij_is_inj (converse f) Y X (bij_converse_bij f X Y hf)) }
end;

opaque symbol eqpoll_iff (X Y : τ ι) :
  π (eqpoll X Y ⇔ (lepoll X Y ∧ lepoll Y X)) ≔
begin
  assume X Y;
  apply ∧ᵢ
  { assume he;
    refine eqpollE X Y (lepoll X Y ∧ lepoll Y X) he _;
    assume h1 h2; refine ∧ᵢ h1 h2 }
  { assume h; refine eqpollI X Y (∧ₑ₁ h) (∧ₑ₂ h) }
end;

opaque symbol lepoll_0_is_0 (A : τ ι) :
  π (lepoll A empty) → π (A = empty) ≔
begin
  assume A h;
  have h' : π (`∃ (f : τ ι), f ∈ inj A empty)
    { refine ind_eq (eq_sym (lepoll_def A empty)) (λ p, p) h };
  refine ∃ₑ h' _; assume f hf;
  refine equals0I A _; assume y hy;
  refine emptyE (fapply f y)
    (fapply_type f y A (λ _, empty) (inj_is_fun f A empty hf) hy)
end;

// empty_lepollI = empty_subsetI [THEN subset_imp_lepoll] : 0 ≼ A
opaque symbol empty_lepollI (A : τ ι) :
  π (lepoll empty A) ≔
begin
  assume A; refine subset_imp_lepoll empty A (empty_subset A)
end;

opaque symbol lepoll_0_iff (A : τ ι) :
  π (lepoll A empty ⇔ (A = empty)) ≔
begin
  assume A;
  refine ∧ᵢ _ _
  { assume h; refine lepoll_0_is_0 A h }
  { assume heq; rewrite heq; refine lepoll_refl empty }
end;

opaque symbol Un_lepoll_Un (A B C D : τ ι) :
  π (lepoll A B) → π (lepoll C D) → π (Int B D = empty) →
  π (lepoll (Un A C) (Un B D)) ≔
begin
  assume A B C D hAB hCD hBD;
  have hAB' : π (`∃ (f : τ ι), f ∈ inj A B)
    { refine ind_eq (eq_sym (lepoll_def A B)) (λ p, p) hAB };
  have hCD' : π (`∃ (f : τ ι), f ∈ inj C D)
    { refine ind_eq (eq_sym (lepoll_def C D)) (λ p, p) hCD };
  rewrite lepoll_def;
  refine ∃ₑ hAB' _;
  assume f hf;
  refine ∃ₑ hCD' _;
  assume g hg;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hf };
  have hgfun : π (g ∈ Pi C (λ _, D)) { refine inj_is_fun g C D hg };
  have hCcase : Π x : τ ι, π (x ∈ Un A C) → π (¬ (x ∈ A)) → π (x ∈ C)
    { assume x hx hnA;
      refine ∨ₑ (UnE x A C hx) _ _
      { assume h; refine ⊥ₑ (hnA h) }
      { assume h; refine h } };
  have htype : π (Ball (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a) ∈ Un B D))
    { assume a ha;
      refine ∨ₑ (em (a ∈ A)) _ _
      { assume hA;
        refine ind_eq (If_P (a ∈ A) (fapply f a) (fapply g a) hA)
          (λ w, w ∈ Un B D)
          (UnI1 (fapply f a) B D (fapply_type f a A (λ _, B) hffun hA)) }
      { assume hnA;
        have hC : π (a ∈ C) { refine hCcase a ha hnA };
        refine ind_eq (If_not_P (a ∈ A) (fapply f a) (fapply g a) hnA)
          (λ w, w ∈ Un B D)
          (UnI2 (fapply g a) B D (fapply_type g a C (λ _, D) hgfun hC)) } };
  refine ∃ᵢ (Lambda (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a))) _;
  rewrite inj_def;
  refine CollectI (Lambda (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a)))
    (Pi (Un A C) (λ _, Un B D))
    (λ h, Ball (Un A C) (λ w, Ball (Un A C) (λ x, fapply h w = fapply h x ⇒ w = x)))
    (lam_type (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a)) (λ _, Un B D) htype) _;
  assume w hw x hx heq;
  have hbw : π (fapply (Lambda (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a))) w
      = If (w ∈ A) (fapply f w) (fapply g w))
    { refine beta (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a)) w hw };
  have hbx : π (fapply (Lambda (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a))) x
      = If (x ∈ A) (fapply f x) (fapply g x))
    { refine beta (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a)) x hx };
  have heq2 : π (If (w ∈ A) (fapply f w) (fapply g w) = If (x ∈ A) (fapply f x) (fapply g x))
    { rewrite left hbw; rewrite left hbx; apply heq };
  refine ∨ₑ (em (w ∈ A)) _ _
  { assume hwA;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      have hfeq : π (fapply f w = fapply f x)
        { rewrite left (If_P (w ∈ A) (fapply f w) (fapply g w) hwA);
          rewrite left (If_P (x ∈ A) (fapply f x) (fapply g x) hxA);
          apply heq2 };
      refine inj_apply_equality f A B w x hf hfeq hwA hxA }
    { assume hxnA;
      have hxC : π (x ∈ C) { refine hCcase x hx hxnA };
      have hfw : π (fapply f w ∈ B) { refine fapply_type f w A (λ _, B) hffun hwA };
      have hgx : π (fapply g x ∈ D) { refine fapply_type g x C (λ _, D) hgfun hxC };
      have heq3 : π (fapply f w = fapply g x)
        { rewrite left (If_P (w ∈ A) (fapply f w) (fapply g w) hwA);
          rewrite left (If_not_P (x ∈ A) (fapply f x) (fapply g x) hxnA);
          apply heq2 };
      refine ⊥ₑ (equals0D (Int B D) (fapply f w) hBD
        (IntI (fapply f w) B D hfw (ind_eq heq3 (λ z, z ∈ D) hgx))) } }
  { assume hwnA;
    have hwC : π (w ∈ C) { refine hCcase w hw hwnA };
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      have hgw : π (fapply g w ∈ D) { refine fapply_type g w C (λ _, D) hgfun hwC };
      have hfx : π (fapply f x ∈ B) { refine fapply_type f x A (λ _, B) hffun hxA };
      have heq3 : π (fapply g w = fapply f x)
        { rewrite left (If_not_P (w ∈ A) (fapply f w) (fapply g w) hwnA);
          rewrite left (If_P (x ∈ A) (fapply f x) (fapply g x) hxA);
          apply heq2 };
      refine ⊥ₑ (equals0D (Int B D) (fapply f x) hBD
        (IntI (fapply f x) B D hfx (ind_eq (eq_sym heq3) (λ z, z ∈ D) hgw))) }
    { assume hxnA;
      have hxC : π (x ∈ C) { refine hCcase x hx hxnA };
      have hgeq : π (fapply g w = fapply g x)
        { rewrite left (If_not_P (w ∈ A) (fapply f w) (fapply g w) hwnA);
          rewrite left (If_not_P (x ∈ A) (fapply f x) (fapply g x) hxnA);
          apply heq2 };
      refine inj_apply_equality g C D w x hg hgeq hwC hxC } }
end;

// eqpoll_0_is_0 = eqpoll_imp_lepoll [THEN lepoll_0_is_0] : A ≈ 0 ⟹ A=0
opaque symbol eqpoll_0_is_0 (A : τ ι) :
  π (eqpoll A empty) → π (A = empty) ≔
begin
  assume A h; refine lepoll_0_is_0 A (eqpoll_imp_lepoll A empty h)
end;

opaque symbol eqpoll_0_iff (A : τ ι) :
  π (eqpoll A empty ⇔ (A = empty)) ≔
begin
  assume A;
  refine ∧ᵢ _ _
  { assume h; refine eqpoll_0_is_0 A h }
  { assume heq; rewrite heq; refine eqpoll_refl empty }
end;

opaque symbol eqpoll_disjoint_Un (A B C D : τ ι) :
  π (eqpoll A B) → π (eqpoll C D) → π (Int A C = empty) → π (Int B D = empty) →
  π (eqpoll (Un A C) (Un B D)) ≔
begin
  assume A B C D hAB hCD hAC hBD;
  have hAB' : π (`∃ (f : τ ι), f ∈ bij A B)
    { refine ind_eq (eq_sym (eqpoll_def A B)) (λ p, p) hAB };
  have hCD' : π (`∃ (f : τ ι), f ∈ bij C D)
    { refine ind_eq (eq_sym (eqpoll_def C D)) (λ p, p) hCD };
  rewrite eqpoll_def;
  refine ∃ₑ hAB' _;
  assume f hf;
  refine ∃ₑ hCD' _;
  assume g hg;
  refine ∃ᵢ (Un f g) (bij_disjoint_Un f g A B C D hf hg hAC hBD)
end;

// ===========================================================================
// lesspoll: contributions by Krzysztof Grabczewski
// ===========================================================================

opaque symbol lesspoll_not_refl (i : τ ι) :
  π (¬ (lesspoll i i)) ≔
begin
  assume i h;
  have h' : π (lepoll i i ∧ ¬ eqpoll i i)
    { refine ind_eq (eq_sym (lesspoll_def i i)) (λ p, p) h };
  refine (∧ₑ₂ h') (eqpoll_refl i)
end;

// schematic conclusion P
opaque symbol lesspoll_irrefl (i : τ ι) (P : Prop) :
  π (lesspoll i i) → π P ≔
begin
  assume i P h;
  have h' : π (lepoll i i ∧ ¬ eqpoll i i)
    { refine ind_eq (eq_sym (lesspoll_def i i)) (λ p, p) h };
  refine ⊥ₑ ((∧ₑ₂ h') (eqpoll_refl i))
end;

opaque symbol lesspoll_imp_lepoll (A B : τ ι) :
  π (lesspoll A B) → π (lepoll A B) ≔
begin
  assume A B h;
  have h' : π (lepoll A B ∧ ¬ eqpoll A B)
    { refine ind_eq (eq_sym (lesspoll_def A B)) (λ p, p) h };
  refine ∧ₑ₁ h'
end;

opaque symbol lepoll_well_ord (A B r : τ ι) :
  π (lepoll A B) → π (well_ord B r) → π (`∃ (s : τ ι), well_ord A s) ≔
begin
  assume A B r hlep hwo;
  have hlep' : π (`∃ (f : τ ι), f ∈ inj A B)
    { refine ind_eq (eq_sym (lepoll_def A B)) (λ p, p) hlep };
  refine ∃ₑ hlep' _;
  assume f hf;
  refine ∃ᵢ (rvimage A f r) (well_ord_rvimage A B f r hf hwo)
end;

opaque symbol lepoll_iff_leqpoll (A B : τ ι) :
  π (lepoll A B ⇔ (lesspoll A B ∨ eqpoll A B)) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume hlep;
    refine ∨ₑ (em (eqpoll A B)) _ _
    { assume he; refine ∨ᵢ₂ he }
    { assume hne;
      refine ∨ᵢ₁ _;
      rewrite lesspoll_def;
      refine ∧ᵢ hlep hne } }
  { assume h;
    refine ∨ₑ h _ _
    { assume hl; refine lesspoll_imp_lepoll A B hl }
    { assume he; refine eqpoll_imp_lepoll A B he } }
end;

opaque symbol inj_not_surj_succ (f A m : τ ι) :
  π (f ∈ inj A (succ m)) → π (f ∉ surj A (succ m)) →
  π (`∃ (g : τ ι), g ∈ inj A m) ≔
begin
  assume f A m hinj hnsurj;
  have hffun : π (f ∈ Pi A (λ _, succ m)) { refine inj_is_fun f A (succ m) hinj };
  // classically extract a missed value y ∈ succ m
  have hy : π (`∃ (y : τ ι), y ∈ succ m ∧ (`∀ (x : τ ι), x ∈ A ⇒ ¬ (fapply f x = y)))
    { refine ∨ₑ (em (`∃ (y : τ ι), y ∈ succ m ∧ (`∀ (x : τ ι), x ∈ A ⇒ ¬ (fapply f x = y)))) _ _
      { assume h; refine h }
      { assume hno;
        refine ⊥ₑ (hnsurj _);
        rewrite surj_def;
        refine CollectI f (Pi A (λ _, succ m))
          (λ g, Ball (succ m) (λ y, Bex A (λ x, fapply g x = y))) hffun _;
        assume y hym;
        refine ∨ₑ (em (Bex A (λ x, fapply f x = y))) _ _
        { assume h; refine h }
        { assume hnbex;
          refine ⊥ₑ (hno (∃ᵢ y (∧ᵢ hym _)));
          assume x hx heq;
          refine hnbex (∃ᵢ x (∧ᵢ hx heq)) } } };
  refine ∃ₑ hy _;
  assume y hyc;
  have hym : π (y ∈ succ m) { refine ∧ₑ₁ hyc };
  have hmiss : π (`∀ (x : τ ι), x ∈ A ⇒ ¬ (fapply f x = y)) { refine ∧ₑ₂ hyc };
  have hfval : Π x : τ ι, π (x ∈ A) → π (fapply f x ∈ succ m)
    { assume x hx; refine fapply_type f x A (λ _, succ m) hffun hx };
  have hsucc_mem : Π w : τ ι, π (w ∈ succ m) → π (¬ (w = m)) → π (w ∈ m)
    { assume w hw hne;
      refine ∨ₑ (∧ₑ₁ (succ_iff w m) hw) _ _
      { assume he; refine ⊥ₑ (hne he) }
      { assume h; refine h } };
  have htype : π (Ball A (λ z, If (fapply f z = m) y (fapply f z) ∈ m))
    { assume z hz;
      refine ∨ₑ (em (fapply f z = m)) _ _
      { assume hyes;
        refine ind_eq (If_P (fapply f z = m) y (fapply f z) hyes) (λ w, w ∈ m) _;
        refine hsucc_mem y hym _;
        assume hym2;
        refine hmiss z hz (eq_trans hyes (eq_sym hym2)) }
      { assume hno;
        refine ind_eq (If_not_P (fapply f z = m) y (fapply f z) hno) (λ w, w ∈ m)
          (hsucc_mem (fapply f z) (hfval z hz) hno) } };
  refine ∃ᵢ (Lambda A (λ z, If (fapply f z = m) y (fapply f z))) _;
  rewrite inj_def;
  refine CollectI (Lambda A (λ z, If (fapply f z = m) y (fapply f z)))
    (Pi A (λ _, m))
    (λ h, Ball A (λ w, Ball A (λ x, fapply h w = fapply h x ⇒ w = x)))
    (lam_type A (λ z, If (fapply f z = m) y (fapply f z)) (λ _, m) htype) _;
  assume w hw x hx heq;
  have hbw : π (fapply (Lambda A (λ z, If (fapply f z = m) y (fapply f z))) w
      = If (fapply f w = m) y (fapply f w))
    { refine beta A (λ z, If (fapply f z = m) y (fapply f z)) w hw };
  have hbx : π (fapply (Lambda A (λ z, If (fapply f z = m) y (fapply f z))) x
      = If (fapply f x = m) y (fapply f x))
    { refine beta A (λ z, If (fapply f z = m) y (fapply f z)) x hx };
  have heq2 : π (If (fapply f w = m) y (fapply f w) = If (fapply f x = m) y (fapply f x))
    { rewrite left hbw; rewrite left hbx; apply heq };
  refine ∨ₑ (em (fapply f w = m)) _ _
  { assume hyw;
    refine ∨ₑ (em (fapply f x = m)) _ _
    { assume hyx;
      refine inj_apply_equality f A (succ m) w x hinj (eq_trans hyw (eq_sym hyx)) hw hx }
    { assume hnx;
      have h3 : π (y = fapply f x)
        { refine eq_trans (eq_sym (If_P (fapply f w = m) y (fapply f w) hyw))
            (eq_trans heq2 (If_not_P (fapply f x = m) y (fapply f x) hnx)) };
      refine ⊥ₑ (hmiss x hx (eq_sym h3)) } }
  { assume hnw;
    refine ∨ₑ (em (fapply f x = m)) _ _
    { assume hyx;
      have h3 : π (fapply f w = y)
        { refine eq_trans (eq_sym (If_not_P (fapply f w = m) y (fapply f w) hnw))
            (eq_trans heq2 (If_P (fapply f x = m) y (fapply f x) hyx)) };
      refine ⊥ₑ (hmiss w hw h3) }
    { assume hnx;
      have h3 : π (fapply f w = fapply f x)
        { refine eq_trans (eq_sym (If_not_P (fapply f w = m) y (fapply f w) hnw))
            (eq_trans heq2 (If_not_P (fapply f x = m) y (fapply f x) hnx)) };
      refine inj_apply_equality f A (succ m) w x hinj h3 hw hx } }
end;

// Variations on transitivity
opaque symbol lesspoll_trans1 (X Y Z : τ ι) :
  π (lepoll X Y) → π (lesspoll Y Z) → π (lesspoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  have hYZ' : π (lepoll Y Z ∧ ¬ eqpoll Y Z)
    { refine ind_eq (eq_sym (lesspoll_def Y Z)) (λ p, p) hYZ };
  rewrite lesspoll_def;
  refine ∧ᵢ (lepoll_trans X Y Z hXY (∧ₑ₁ hYZ')) _;
  assume heXZ;
  refine (∧ₑ₂ hYZ') _;
  refine eqpollE X Z (eqpoll Y Z) heXZ _;
  assume h1 h2;
  refine eqpollI Y Z (∧ₑ₁ hYZ') (lepoll_trans Z X Y h2 hXY)
end;

opaque symbol lesspoll_trans2 (X Y Z : τ ι) :
  π (lesspoll X Y) → π (lepoll Y Z) → π (lesspoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  have hXY' : π (lepoll X Y ∧ ¬ eqpoll X Y)
    { refine ind_eq (eq_sym (lesspoll_def X Y)) (λ p, p) hXY };
  rewrite lesspoll_def;
  refine ∧ᵢ (lepoll_trans X Y Z (∧ₑ₁ hXY') hYZ) _;
  assume heXZ;
  refine (∧ₑ₂ hXY') _;
  refine eqpollE X Z (eqpoll X Y) heXZ _;
  assume h1 h2;
  refine eqpollI X Y (∧ₑ₁ hXY') (lepoll_trans Y Z X hYZ h2)
end;

opaque symbol lesspoll_trans (X Y Z : τ ι) :
  π (lesspoll X Y) → π (lesspoll Y Z) → π (lesspoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  refine lesspoll_trans1 X Y Z (lesspoll_imp_lepoll X Y hXY) hYZ
end;

opaque symbol eq_lesspoll_trans (X Y Z : τ ι) :
  π (eqpoll X Y) → π (lesspoll Y Z) → π (lesspoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  refine lesspoll_trans1 X Y Z (eqpoll_imp_lepoll X Y hXY) hYZ
end;

opaque symbol lesspoll_eq_trans (X Y Z : τ ι) :
  π (lesspoll X Y) → π (eqpoll Y Z) → π (lesspoll X Z) ≔
begin
  assume X Y Z hXY hYZ;
  refine lesspoll_trans2 X Y Z hXY (eqpoll_imp_lepoll Y Z hYZ)
end;

// ===========================================================================
// μ -- the least number operator
// ===========================================================================

opaque symbol Least_equality (P : τ ι → Prop) (i : τ ι) :
  π (P i) → π (Ord i) → (Π (x : τ ι), π (lt x i) → π (¬ (P x))) →
  π (Least (λ x, P x) = i) ≔
begin
  assume P i hPi hOi hmin;
  rewrite Least_def;
  refine the_equality (λ k, Ord k ∧ P k ∧ (`∀ (j : τ ι), lt j k ⇒ ¬ P j)) i _ _
  { refine ∧ᵢ hOi (∧ᵢ hPi _);
    assume j hj; refine hmin j hj }
  { assume k hk;
    have hOk : π (Ord k) { refine ∧ₑ₁ hk };
    have hPk : π (P k) { refine ∧ₑ₁ (∧ₑ₂ hk) };
    have hmink : π (`∀ (j : τ ι), lt j k ⇒ ¬ P j) { refine ∧ₑ₂ (∧ₑ₂ hk) };
    refine ∨ₑ (Ord_linear i k hOi hOk) _ _
    { assume hik; refine ⊥ₑ (hmink i (ltI i k hik hOk) hPi) }
    { assume hd; refine ∨ₑ hd _ _
      { assume hik; refine eq_sym hik }
      { assume hki; refine ⊥ₑ (hmin k (ltI k i hki hOi) hPk) } } }
end;

opaque symbol LeastI (P : τ ι → Prop) (i : τ ι) :
  π (P i) → π (Ord i) → π (P (Least (λ x, P x))) ≔
begin
  assume P i hPi hOi;
  have hind : π (P i ⇒ P (Least (λ x, P x)))
    { refine trans_induct i (λ i, P i ⇒ P (Least (λ x, P x))) hOi _;
      assume x hOx hIH hPx;
      refine ∨ₑ (em (P (Least (λ x, P x)))) _ _
      { assume hyes; refine hyes }
      { assume hno;
        have hmin : Π (z : τ ι), π (lt z x) → π (¬ P z)
          { assume z hzx hPz; refine hno (hIH z (ltD z x hzx) hPz) };
        have hLeq : π (Least (λ x, P x) = x) { refine Least_equality P x hPx hOx hmin };
        refine ind_eq hLeq (λ w, P w) hPx } };
  refine hind hPi
end;

// Helper: Least P either satisfies the full guard predicate, or equals 0.
// (The guard has a unique witness — the least ordinal with P — or none.)
private opaque symbol Least_dichotomy (P : τ ι → Prop) :
  π ((Ord (Least (λ x, P x)) ∧ (P (Least (λ x, P x))
       ∧ (`∀ (j : τ ι), lt j (Least (λ x, P x)) ⇒ ¬ P j)))
     ∨ (Least (λ x, P x) = empty)) ≔
begin
  assume P;
  refine ∨ₑ (em (`∃ (x : τ ι),
      (Ord x ∧ (P x ∧ (`∀ (j : τ ι), lt j x ⇒ ¬ P j)))
      ∧ (`∀ (z : τ ι),
           (Ord z ∧ (P z ∧ (`∀ (j : τ ι), lt j z ⇒ ¬ P j))) ⇒ z = x))) _ _
  { assume hexu; refine ∃ₑ hexu _; assume w hw;
    have hThe : π (Least (λ x, P x) = w)
      { rewrite Least_def;
        refine the_equality (λ k, Ord k ∧ (P k ∧ (`∀ (j : τ ι), lt j k ⇒ ¬ P j)))
          w (∧ₑ₁ hw) (∧ₑ₂ hw) };
    refine ∨ᵢ₁ _; rewrite hThe; refine ∧ₑ₁ hw }
  { assume hnou;
    refine ∨ᵢ₂ _;
    rewrite Least_def;
    refine the_0 (λ k, Ord k ∧ (P k ∧ (`∀ (j : τ ι), lt j k ⇒ ¬ P j))) hnou }
end;

opaque symbol Least_le (P : τ ι → Prop) (i : τ ι) :
  π (P i) → π (Ord i) → π (le (Least (λ x, P x)) i) ≔
begin
  assume P i hPi hOi;
  refine ∨ₑ (Least_dichotomy P) _ _
  { assume hg;
    have hOL : π (Ord (Least (λ x, P x))) { refine ∧ₑ₁ hg };
    have hmin : π (`∀ (j : τ ι), lt j (Least (λ x, P x)) ⇒ ¬ P j) { refine ∧ₑ₂ (∧ₑ₂ hg) };
    // trichotomy Least P vs i: if i < Least P then ¬P i (min), contra; else Least P ≤ i
    refine ∨ₑ (Ord_linear (Least (λ x, P x)) i hOL hOi) _ _
    { assume hLi; refine leI (Least (λ x, P x)) i hLi hOi }
    { assume hd; refine ∨ₑ hd _ _
      { assume heq; refine le_eqI (Least (λ x, P x)) i heq hOi }
      { assume hiL; refine ⊥ₑ (hmin i (ltI i (Least (λ x, P x)) hiL hOL) hPi) } } }
  { assume he; rewrite he; refine Ord_0_le i hOi }
end;

// schematic conclusion Q
opaque symbol less_LeastE (P : τ ι → Prop) (i : τ ι) (Q : Prop) :
  π (P i) → π (lt i (Least (λ x, P x))) → π Q ≔
begin
  assume P i Q hPi hlt;
  refine ∨ₑ (Least_dichotomy P) _ _
  { assume hg; refine ⊥ₑ ((∧ₑ₂ (∧ₑ₂ hg)) i hlt hPi) }
  { assume he; refine ⊥ₑ (not_lt0 i (ind_eq (eq_sym he) (λ z, lt i z) hlt)) }
end;

opaque symbol LeastI2 (P : τ ι → Prop) (i : τ ι) (Q : τ ι → Prop) :
  π (P i) → π (Ord i) → (Π (j : τ ι), π (P j) → π (Q j)) →
  π (Q (Least (λ j, P j))) ≔
begin
  assume P i Q hPi hOi hPQ;
  refine hPQ (Least (λ x, P x)) (LeastI P i hPi hOi)
end;

opaque symbol Least_0 (P : τ ι → Prop) :
  π (¬ (`∃ (i : τ ι), Ord i ∧ P i)) → π (Least (λ x, P x) = empty) ≔
begin
  assume P hno;
  rewrite Least_def;
  refine the_0 (λ k, Ord k ∧ P k ∧ (`∀ (j : τ ι), lt j k ⇒ ¬ P j)) _;
  assume hex;
  refine ∃ₑ hex _; assume x hx;
  have hg : π (Ord x ∧ P x ∧ (`∀ (j : τ ι), lt j x ⇒ ¬ P j)) { refine ∧ₑ₁ hx };
  refine hno (∃ᵢ x (∧ᵢ (∧ₑ₁ hg) (∧ₑ₁ (∧ₑ₂ hg))))
end;

opaque symbol Ord_Least (P : τ ι → Prop) :
  π (Ord (Least (λ x, P x))) ≔
begin
  assume P;
  refine ∨ₑ (Least_dichotomy P) _ _
  { assume hg; refine ∧ₑ₁ hg }
  { assume he; rewrite he; refine Ord_0 }
end;


// ===========================================================================
// Basic Properties of Cardinals
// ===========================================================================

// The_cong: pointwise-equivalent descriptions describe the same object.
// Choice-free: either both have the same unique witness (the_equality twice)
// or neither has one (the_0 twice).
private opaque symbol The_cong (P Q : τ ι → Prop) :
  (Π (y : τ ι), π (P y ⇔ Q y)) → π (The P = The Q) ≔
begin
  assume P Q hiff;
  refine ∨ₑ (em (`∃ (x : τ ι), P x ∧ (`∀ (z : τ ι), P z ⇒ z = x))) _ _
  { assume hex;
    refine ∃ₑ hex _;
    assume x hx;
    have hTP : π (The P = x)
      { refine the_equality P x (∧ₑ₁ hx) _;
        assume z hz; refine (∧ₑ₂ hx) z hz };
    have hTQ : π (The Q = x)
      { refine the_equality Q x (∧ₑ₁ (hiff x) (∧ₑ₁ hx)) _;
        assume z hz; refine (∧ₑ₂ hx) z (∧ₑ₂ (hiff z) hz) };
    rewrite hTP; refine eq_sym hTQ }
  { assume hno;
    have hnoQ : π (¬ (`∃ (x : τ ι), Q x ∧ (`∀ (z : τ ι), Q z ⇒ z = x)))
      { assume hexQ;
        refine hno _;
        refine ∃ₑ hexQ _;
        assume x hx;
        refine ∃ᵢ x (∧ᵢ (∧ₑ₂ (hiff x) (∧ₑ₁ hx)) _);
        assume z hz; refine (∧ₑ₂ hx) z (∧ₑ₁ (hiff z) hz) };
    have hTP : π (The P = empty) { refine the_0 P hno };
    have hTQ : π (The Q = empty) { refine the_0 Q hnoQ };
    rewrite hTP; refine eq_sym hTQ }
end;

opaque symbol Least_cong (P Q : τ ι → Prop) :
  (Π (y : τ ι), π (P y ⇔ Q y)) → π (Least (λ x, P x) = Least (λ x, Q x)) ≔
begin
  assume P Q hiff;
  rewrite Least_def;
  rewrite Least_def;
  refine The_cong
    (λ i, Ord i ∧ P i ∧ (`∀ (j : τ ι), lt j i ⇒ ¬ P j))
    (λ i, Ord i ∧ Q i ∧ (`∀ (j : τ ι), lt j i ⇒ ¬ Q j)) _;
  assume y;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ (∧ₑ₁ h) (∧ᵢ (∧ₑ₁ (hiff y) (∧ₑ₁ (∧ₑ₂ h))) _);
    assume j hj hQj;
    refine (∧ₑ₂ (∧ₑ₂ h)) j hj (∧ₑ₂ (hiff j) hQj) }
  { assume h;
    refine ∧ᵢ (∧ₑ₁ h) (∧ᵢ (∧ₑ₂ (hiff y) (∧ₑ₁ (∧ₑ₂ h))) _);
    assume j hj hPj;
    refine (∧ₑ₂ (∧ₑ₂ h)) j hj (∧ₑ₁ (hiff j) hPj) }
end;

opaque symbol cardinal_cong (X Y : τ ι) :
  π (eqpoll X Y) → π (cardinal X = cardinal Y) ≔
begin
  assume X Y he;
  rewrite cardinal_def;
  rewrite cardinal_def;
  refine Least_cong (λ i, eqpoll i X) (λ i, eqpoll i Y) _;
  assume i;
  apply ∧ᵢ
  { assume h; refine eqpoll_trans i X Y h he }
  { assume h; refine eqpoll_trans i Y X h (eqpoll_sym X Y he) }
end;

opaque symbol well_ord_cardinal_eqpoll (A r : τ ι) :
  π (well_ord A r) → π (eqpoll (cardinal A) A) ≔
begin
  assume A r hwo;
  have hbij : π (ordermap A r ∈ bij A (ordertype A r)) { refine ordermap_bij A r hwo };
  have heq : π (eqpoll (ordertype A r) A)
    { rewrite eqpoll_def;
      refine ∃ᵢ (converse (ordermap A r))
        (bij_converse_bij (ordermap A r) A (ordertype A r) hbij) };
  have hL : π (eqpoll (Least (λ i, eqpoll i A)) A)
    { refine LeastI (λ i, eqpoll i A) (ordertype A r) heq (Ord_ordertype A r hwo) };
  rewrite cardinal_def;
  refine hL
end;

// Ord_cardinal_eqpoll = well_ord_Memrel [THEN well_ord_cardinal_eqpoll] : Ord(A) ⟹ |A| ≈ A
opaque symbol Ord_cardinal_eqpoll (A : τ ι) :
  π (Ord A) → π (eqpoll (cardinal A) A) ≔
begin
  assume A hOA;
  refine well_ord_cardinal_eqpoll A (Memrel A) (well_ord_Memrel A hOA)
end;

opaque symbol Ord_cardinal_idem (A : τ ι) :
  π (Ord A) → π (cardinal (cardinal A) = cardinal A) ≔
begin
  assume A hOA;
  refine cardinal_cong (cardinal A) A (Ord_cardinal_eqpoll A hOA)
end;

opaque symbol well_ord_cardinal_eqE (X r Y s : τ ι) :
  π (well_ord X r) → π (well_ord Y s) → π (cardinal X = cardinal Y) →
  π (eqpoll X Y) ≔
begin
  assume X r Y s hwoX hwoY heq;
  have h1 : π (eqpoll X (cardinal X))
    { refine eqpoll_sym (cardinal X) X (well_ord_cardinal_eqpoll X r hwoX) };
  have h1' : π (eqpoll X (cardinal Y))
    { refine ind_eq (eq_sym heq) (λ w, eqpoll X w) h1 };
  refine eqpoll_trans X (cardinal Y) Y h1' (well_ord_cardinal_eqpoll Y s hwoY)
end;

opaque symbol well_ord_cardinal_eqpoll_iff (X r Y s : τ ι) :
  π (well_ord X r) → π (well_ord Y s) →
  π ((cardinal X = cardinal Y) ⇔ eqpoll X Y) ≔
begin
  assume X r Y s hwoX hwoY;
  apply ∧ᵢ
  { assume heq; refine well_ord_cardinal_eqE X r Y s hwoX hwoY heq }
  { assume he; refine cardinal_cong X Y he }
end;

opaque symbol Ord_cardinal_le (i : τ ι) :
  π (Ord i) → π (le (cardinal i) i) ≔
begin
  assume i hOi;
  rewrite cardinal_def;
  refine Least_le (λ k, eqpoll k i) i (eqpoll_refl i) hOi
end;

opaque symbol Card_cardinal_eq (K : τ ι) :
  π (Card K) → π (cardinal K = K) ≔
begin
  assume K h;
  have h' : π (K = cardinal K)
    { refine ind_eq (eq_sym (Card_def K)) (λ p, p) h };
  refine eq_sym h'
end;

opaque symbol CardI (i : τ ι) :
  π (Ord i) → (Π (j : τ ι), π (lt j i) → π (¬ (eqpoll j i))) → π (Card i) ≔
begin
  assume i hOi hmin;
  rewrite Card_def;
  rewrite cardinal_def;
  refine eq_sym (Least_equality (λ k, eqpoll k i) i (eqpoll_refl i) hOi hmin)
end;

opaque symbol Card_is_Ord (i : τ ι) :
  π (Card i) → π (Ord i) ≔
begin
  assume i h;
  have h' : π (i = cardinal i)
    { refine ind_eq (eq_sym (Card_def i)) (λ p, p) h };
  rewrite h';
  rewrite cardinal_def;
  refine Ord_Least (λ k, eqpoll k i)
end;

opaque symbol Card_cardinal_le (K : τ ι) :
  π (Card K) → π (le K (cardinal K)) ≔
begin
  assume K h;
  have h' : π (K = cardinal K)
    { refine ind_eq (eq_sym (Card_def K)) (λ p, p) h };
  rewrite left h';
  refine le_refl K (Card_is_Ord K h)
end;

opaque symbol Ord_cardinal (A : τ ι) :
  π (Ord (cardinal A)) ≔
begin
  assume A;
  rewrite cardinal_def;
  refine Ord_Least (λ i, eqpoll i A)
end;

opaque symbol Card_iff_initial (K : τ ι) :
  π (Card K ⇔ (Ord K ∧ (`∀ (j : τ ι), lt j K ⇒ ¬ (eqpoll j K)))) ≔
begin
  assume K;
  refine ∧ᵢ _ _
  { assume h;
    have h' : π (K = cardinal K)
      { refine ind_eq (eq_sym (Card_def K)) (λ p, p) h };
    refine ∧ᵢ (Card_is_Ord K h) _;
    assume j hj he;
    have hj1 : π (lt j (cardinal K)) { refine ind_eq (eq_sym h') (λ z, lt j z) hj };
    have hj2 : π (lt j (Least (λ i, eqpoll i K)))
      { refine ind_eq (eq_sym (cardinal_def K)) (λ z, lt j z) hj1 };
    refine less_LeastE (λ i, eqpoll i K) j ⊥ he hj2 }
  { assume h; refine CardI K (∧ₑ₁ h) (∧ₑ₂ h) }
end;

opaque symbol lt_Card_imp_lesspoll (a i : τ ι) :
  π (Card a) → π (lt i a) → π (lesspoll i a) ≔
begin
  assume a i hCard hlt;
  have hCard' : π (a = cardinal a)
    { refine ind_eq (eq_sym (Card_def a)) (λ p, p) hCard };
  rewrite lesspoll_def;
  refine ∧ᵢ _ _
  { refine le_imp_lepoll i a (leI i a (ltD i a hlt) (lt_Ord2 i a hlt)) }
  { assume he;
    have hlt1 : π (lt i (cardinal a)) { refine ind_eq (eq_sym hCard') (λ z, lt i z) hlt };
    have hlt2 : π (lt i (Least (λ k, eqpoll k a)))
      { refine ind_eq (eq_sym (cardinal_def a)) (λ z, lt i z) hlt1 };
    refine less_LeastE (λ k, eqpoll k a) i ⊥ he hlt2 }
end;

opaque symbol Card_0 :
  π (Card empty) ≔
begin
  rewrite Card_def;
  rewrite cardinal_def;
  refine eq_sym (Least_equality (λ i, eqpoll i empty) empty (eqpoll_refl empty) Ord_0 _);
  assume x hx; refine ⊥ₑ (not_lt0 x hx)
end;

opaque symbol Card_Un (K L : τ ι) :
  π (Card K) → π (Card L) → π (Card (Un K L)) ≔
begin
  assume K L hK hL;
  have hOK : π (Ord K) { refine Card_is_Ord K hK };
  have hOL : π (Ord L) { refine Card_is_Ord L hL };
  refine ∨ₑ (Ord_linear K L hOK hOL) _ _
  { assume hKL;
    have hsub : π (K ⊆ L) { refine OrdmemD L K hKL hOL };
    have heq : π (Un K L = L)
      { refine subset_antisym (Un K L) L
          (Un_least K L L hsub (subset_refl L)) (Un_upper2 K L) };
    refine ind_eq heq (λ w, Card w) hL }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq;
      have heq2 : π (Un K L = L)
        { refine ind_eq heq (λ w, Un w L = L) (Un_absorb L) };
      refine ind_eq heq2 (λ w, Card w) hL }
    { assume hLK;
      have hsub : π (L ⊆ K) { refine OrdmemD K L hLK hOK };
      have heq : π (Un K L = K)
        { refine subset_antisym (Un K L) K
            (Un_least K L K (subset_refl K) hsub) (Un_upper1 K L) };
      refine ind_eq heq (λ w, Card w) hK } }
end;

opaque symbol Card_cardinal (A : τ ι) :
  π (Card (cardinal A)) ≔
begin
  assume A;
  refine CardI (cardinal A) (Ord_cardinal A) _;
  assume j hj he;
  refine ∨ₑ (em (`∃ (i : τ ι), Ord i ∧ eqpoll i A)) _ _
  { assume hex;
    refine ∃ₑ hex _;
    assume i hi;
    have hLA : π (eqpoll (Least (λ k, eqpoll k A)) A)
      { refine LeastI (λ k, eqpoll k A) i (∧ₑ₂ hi) (∧ₑ₁ hi) };
    have hcA : π (eqpoll (cardinal A) A)
      { refine ind_eq (cardinal_def A) (λ w, eqpoll w A) hLA };
    have hjA : π (eqpoll j A) { refine eqpoll_trans j (cardinal A) A he hcA };
    have hjL : π (lt j (Least (λ k, eqpoll k A)))
      { refine ind_eq (eq_sym (cardinal_def A)) (λ w, lt j w) hj };
    refine less_LeastE (λ k, eqpoll k A) j ⊥ hjA hjL }
  { assume hno;
    have hc0 : π (cardinal A = empty)
      { refine eq_trans (cardinal_def A) (Least_0 (λ k, eqpoll k A) hno) };
    have hj0 : π (lt j empty)
      { refine ind_eq (eq_sym hc0) (λ w, lt j w) hj };
    refine ⊥ₑ (not_lt0 j hj0) }
end;

opaque symbol cardinal_eq_lemma (i j : τ ι) :
  π (le (cardinal i) j) → π (le j i) → π (cardinal j = cardinal i) ≔
begin
  assume i j h1 h2;
  have hOi : π (Ord i) { refine le_Ord2 j i h2 };
  have hji : π (lepoll j i) { refine le_imp_lepoll j i h2 };
  have hiCi : π (eqpoll i (cardinal i))
    { refine eqpoll_sym (cardinal i) i (Ord_cardinal_eqpoll i hOi) };
  have hij : π (lepoll i j)
    { refine lepoll_trans i (cardinal i) j
        (eqpoll_imp_lepoll i (cardinal i) hiCi)
        (le_imp_lepoll (cardinal i) j h1) };
  refine cardinal_cong j i (eqpollI j i hji hij)
end;

opaque symbol cardinal_mono (i j : τ ι) :
  π (le i j) → π (le (cardinal i) (cardinal j)) ≔
begin
  assume i j hij;
  have hOi : π (Ord i) { refine lt_Ord i (succ j) hij };
  have hOj : π (Ord j) { refine le_Ord2 i j hij };
  have hOci : π (Ord (cardinal i)) { refine Ord_cardinal i };
  have hOcj : π (Ord (cardinal j)) { refine Ord_cardinal j };
  refine ∨ₑ (Ord_linear (cardinal i) (cardinal j) hOci hOcj) _ _
  { assume hmem; refine leI (cardinal i) (cardinal j) hmem hOcj }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq; refine le_eqI (cardinal i) (cardinal j) heq hOcj }
    { assume hmem;
      have hge : π (le (cardinal j) (cardinal i))
        { refine leI (cardinal j) (cardinal i) hmem hOci };
      have hci : π (le (cardinal i) j)
        { refine le_trans (cardinal i) i j (Ord_cardinal_le i hOi) hij };
      have h1 : π (cardinal (cardinal i) = cardinal j)
        { refine cardinal_eq_lemma j (cardinal i) hge hci };
      have h2 : π (cardinal i = cardinal j)
        { refine eq_trans (eq_sym (Ord_cardinal_idem i hOi)) h1 };
      refine le_eqI (cardinal i) (cardinal j) h2 hOcj } }
end;

opaque symbol cardinal_lt_imp_lt (i j : τ ι) :
  π (lt (cardinal i) (cardinal j)) → π (Ord i) → π (Ord j) → π (lt i j) ≔
begin
  assume i j hlt hOi hOj;
  refine ∨ₑ (Ord_linear i j hOi hOj) _ _
  { assume hij; refine ltI i j hij hOj }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq;
      have hlt2 : π (lt (cardinal i) (cardinal i))
        { refine ind_eq heq (λ w, lt (cardinal i) (cardinal w)) hlt };
      refine ⊥ₑ (lt_irrefl (cardinal i) hlt2) }
    { assume hji;
      have hle : π (le (cardinal j) (cardinal i))
        { refine cardinal_mono j i (leI j i hji hOi) };
      have hlt2 : π (lt (cardinal i) (cardinal i))
        { refine lt_trans2 (cardinal i) (cardinal j) (cardinal i) hlt hle };
      refine ⊥ₑ (lt_irrefl (cardinal i) hlt2) } }
end;

opaque symbol Card_lt_imp_lt (i K : τ ι) :
  π (lt (cardinal i) K) → π (Ord i) → π (Card K) → π (lt i K) ≔
begin
  assume i K hlt hOi hK;
  have hKeq : π (cardinal K = K) { refine Card_cardinal_eq K hK };
  have hlt2 : π (lt (cardinal i) (cardinal K))
    { refine ind_eq hKeq (λ w, lt (cardinal i) w) hlt };
  refine cardinal_lt_imp_lt i K hlt2 hOi (Card_is_Ord K hK)
end;

opaque symbol Card_lt_iff (i K : τ ι) :
  π (Ord i) → π (Card K) → π (lt (cardinal i) K ⇔ lt i K) ≔
begin
  assume i K hOi hK;
  apply ∧ᵢ
  { assume h; refine Card_lt_imp_lt i K h hOi hK }
  { assume h; refine lt_trans1 (cardinal i) i K (Ord_cardinal_le i hOi) h }
end;

opaque symbol Card_le_iff (i K : τ ι) :
  π (Ord i) → π (Card K) → π (le K (cardinal i) ⇔ le K i) ≔
begin
  assume i K hOi hK;
  have hKeq : π (cardinal K = K) { refine Card_cardinal_eq K hK };
  apply ∧ᵢ
  { assume h; refine le_trans K (cardinal i) i h (Ord_cardinal_le i hOi) }
  { assume h;
    have h2 : π (le (cardinal K) (cardinal i)) { refine cardinal_mono K i h };
    refine ind_eq (eq_sym hKeq) (λ w, le w (cardinal i)) h2 }
end;

opaque symbol well_ord_lepoll_imp_cardinal_le (B r A : τ ι) :
  π (well_ord B r) → π (lepoll A B) → π (le (cardinal A) (cardinal B)) ≔
begin
  assume B r A hwoB hAB;
  have hOcA : π (Ord (cardinal A)) { refine Ord_cardinal A };
  have hOcB : π (Ord (cardinal B)) { refine Ord_cardinal B };
  refine ∨ₑ (Ord_linear (cardinal A) (cardinal B) hOcA hOcB) _ _
  { assume hmem; refine leI (cardinal A) (cardinal B) hmem hOcB }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq; refine le_eqI (cardinal A) (cardinal B) heq hOcB }
    { assume hmem;
      have hge : π (le (cardinal B) (cardinal A))
        { refine leI (cardinal B) (cardinal A) hmem hOcA };
      refine ∃ₑ (lepoll_well_ord A B r hAB hwoB) _;
      assume s hs;
      have h1 : π (eqpoll B (cardinal B))
        { refine eqpoll_sym (cardinal B) B (well_ord_cardinal_eqpoll B r hwoB) };
      have h2 : π (lepoll B (cardinal A))
        { refine eq_lepoll_trans B (cardinal B) (cardinal A) h1 (le_imp_lepoll (cardinal B) (cardinal A) hge) };
      have h3 : π (lepoll B A)
        { refine lepoll_eq_trans B (cardinal A) A h2 (well_ord_cardinal_eqpoll A s hs) };
      have heqAB : π (eqpoll A B) { refine eqpollI A B hAB h3 };
      refine le_eqI (cardinal A) (cardinal B) (cardinal_cong A B heqAB) hOcB } }
end;

opaque symbol lepoll_cardinal_le (A i : τ ι) :
  π (lepoll A i) → π (Ord i) → π (le (cardinal A) i) ≔
begin
  assume A i hlep hOi;
  have h1 : π (le (cardinal A) (cardinal i))
    { refine well_ord_lepoll_imp_cardinal_le i (Memrel i) A (well_ord_Memrel i hOi) hlep };
  refine le_trans (cardinal A) (cardinal i) i h1 (Ord_cardinal_le i hOi)
end;

opaque symbol lepoll_Ord_imp_eqpoll (A i : τ ι) :
  π (lepoll A i) → π (Ord i) → π (eqpoll (cardinal A) A) ≔
begin
  assume A i hlep hOi;
  refine ∃ₑ (lepoll_well_ord A i (Memrel i) hlep (well_ord_Memrel i hOi)) _;
  assume s hs;
  refine well_ord_cardinal_eqpoll A s hs
end;

opaque symbol lesspoll_imp_eqpoll (A i : τ ι) :
  π (lesspoll A i) → π (Ord i) → π (eqpoll (cardinal A) A) ≔
begin
  assume A i hless hOi;
  refine lepoll_Ord_imp_eqpoll A i (lesspoll_imp_lepoll A i hless) hOi
end;

opaque symbol cardinal_subset_Ord (A i : τ ι) :
  π (A ⊆ i) → π (Ord i) → π (cardinal A ⊆ i) ≔
begin
  assume A i hsub hOi;
  refine le_imp_subset (cardinal A) i
    (lepoll_cardinal_le A i (subset_imp_lepoll A i hsub) hOi)
end;

// ===========================================================================
// The finite cardinals
// ===========================================================================

opaque symbol cons_lepoll_consD (u A v B : τ ι) :
  π (lepoll (cons u A) (cons v B)) → π (u ∉ A) → π (v ∉ B) → π (lepoll A B) ≔
begin
  assume u A v B hlep hu hv;
  have hlep' : π (`∃ (f : τ ι), f ∈ inj (cons u A) (cons v B))
    { refine ind_eq (eq_sym (lepoll_def (cons u A) (cons v B))) (λ p, p) hlep };
  rewrite lepoll_def;
  refine ∃ₑ hlep' _;
  assume f hf;
  have hffun : π (f ∈ Pi (cons u A) (λ _, cons v B))
    { refine inj_is_fun f (cons u A) (cons v B) hf };
  have hucons : π (u ∈ cons u A) { refine consI1 u A };
  have hAcons : Π x : τ ι, π (x ∈ A) → π (x ∈ cons u A)
    { assume x hx; refine consI2 x u A hx };
  have hfval : Π x : τ ι, π (x ∈ cons u A) → π (fapply f x ∈ cons v B)
    { assume x hx; refine fapply_type f x (cons u A) (λ _, cons v B) hffun hx };
  have hinB : Π x : τ ι, π (fapply f x ∈ cons v B) → π (¬ (fapply f x = v)) → π (fapply f x ∈ B)
    { assume x hmem hne;
      refine ∨ₑ (∧ₑ₁ (cons_iff (fapply f x) v B) hmem) _ _
      { assume he; refine ⊥ₑ (hne he) }
      { assume h; refine h } };
  have hfu_case : Π x : τ ι, π (x ∈ A) → π (fapply f x = v) → π (fapply f u ∈ B)
    { assume x hxA heqv;
      refine hinB u (hfval u hucons) _;
      assume heuv;
      have hfufx : π (fapply f u = fapply f x) { rewrite heuv; refine eq_sym heqv };
      have hux : π (u = x)
        { refine inj_apply_equality f (cons u A) (cons v B) u x hf hfufx hucons (hAcons x hxA) };
      refine hu (ind_eq hux (λ w, w ∈ A) hxA) };
  have htype : π (Ball A (λ x, If (fapply f x = v) (fapply f u) (fapply f x) ∈ B))
    { assume x hxA;
      refine ∨ₑ (em (fapply f x = v)) _ _
      { assume hyes;
        refine ind_eq (If_P (fapply f x = v) (fapply f u) (fapply f x) hyes)
          (λ w, w ∈ B) (hfu_case x hxA hyes) }
      { assume hno;
        refine ind_eq (If_not_P (fapply f x = v) (fapply f u) (fapply f x) hno)
          (λ w, w ∈ B) (hinB x (hfval x (hAcons x hxA)) hno) } };
  refine ∃ᵢ (Lambda A (λ x, If (fapply f x = v) (fapply f u) (fapply f x))) _;
  rewrite inj_def;
  refine CollectI (Lambda A (λ x, If (fapply f x = v) (fapply f u) (fapply f x)))
    (Pi A (λ _, B))
    (λ h, Ball A (λ w, Ball A (λ x, fapply h w = fapply h x ⇒ w = x)))
    (lam_type A (λ x, If (fapply f x = v) (fapply f u) (fapply f x)) (λ _, B) htype) _;
  assume w hw x hx heq;
  have hbw : π (fapply (Lambda A (λ x2, If (fapply f x2 = v) (fapply f u) (fapply f x2))) w
      = If (fapply f w = v) (fapply f u) (fapply f w))
    { refine beta A (λ x2, If (fapply f x2 = v) (fapply f u) (fapply f x2)) w hw };
  have hbx : π (fapply (Lambda A (λ x2, If (fapply f x2 = v) (fapply f u) (fapply f x2))) x
      = If (fapply f x = v) (fapply f u) (fapply f x))
    { refine beta A (λ x2, If (fapply f x2 = v) (fapply f u) (fapply f x2)) x hx };
  have heq2 : π (If (fapply f w = v) (fapply f u) (fapply f w)
      = If (fapply f x = v) (fapply f u) (fapply f x))
    { rewrite left hbw; rewrite left hbx; apply heq };
  refine ∨ₑ (em (fapply f w = v)) _ _
  { assume hyw;
    refine ∨ₑ (em (fapply f x = v)) _ _
    { assume hyx;
      have hfwfx : π (fapply f w = fapply f x) { refine eq_trans hyw (eq_sym hyx) };
      refine inj_apply_equality f (cons u A) (cons v B) w x hf hfwfx
        (hAcons w hw) (hAcons x hx) }
    { assume hnx;
      have h3 : π (fapply f u = fapply f x)
        { refine eq_trans (eq_sym (If_P (fapply f w = v) (fapply f u) (fapply f w) hyw))
            (eq_trans heq2 (If_not_P (fapply f x = v) (fapply f u) (fapply f x) hnx)) };
      have hux : π (u = x)
        { refine inj_apply_equality f (cons u A) (cons v B) u x hf h3 hucons (hAcons x hx) };
      refine ⊥ₑ (hu (ind_eq hux (λ z, z ∈ A) hx)) } }
  { assume hnw;
    refine ∨ₑ (em (fapply f x = v)) _ _
    { assume hyx;
      have h3 : π (fapply f w = fapply f u)
        { refine eq_trans (eq_sym (If_not_P (fapply f w = v) (fapply f u) (fapply f w) hnw))
            (eq_trans heq2 (If_P (fapply f x = v) (fapply f u) (fapply f x) hyx)) };
      have hwu : π (w = u)
        { refine inj_apply_equality f (cons u A) (cons v B) w u hf h3 (hAcons w hw) hucons };
      refine ⊥ₑ (hu (ind_eq (eq_sym hwu) (λ z, z ∈ A) hw)) }
    { assume hnx;
      have h3 : π (fapply f w = fapply f x)
        { refine eq_trans (eq_sym (If_not_P (fapply f w = v) (fapply f u) (fapply f w) hnw))
            (eq_trans heq2 (If_not_P (fapply f x = v) (fapply f u) (fapply f x) hnx)) };
      refine inj_apply_equality f (cons u A) (cons v B) w x hf h3
        (hAcons w hw) (hAcons x hx) } }
end;

opaque symbol cons_eqpoll_consD (u A v B : τ ι) :
  π (eqpoll (cons u A) (cons v B)) → π (u ∉ A) → π (v ∉ B) → π (eqpoll A B) ≔
begin
  assume u A v B he hu hv;
  refine eqpollE (cons u A) (cons v B) (eqpoll A B) he _;
  assume h1 h2;
  refine eqpollI A B (cons_lepoll_consD u A v B h1 hu hv)
    (cons_lepoll_consD v B u A h2 hv hu)
end;

opaque symbol succ_lepoll_succD (m n : τ ι) :
  π (lepoll (succ m) (succ n)) → π (lepoll m n) ≔
begin
  assume m n hlep;
  have h1 : π (lepoll (succ m) (cons n n))
    { refine ind_eq (eq_sym (succ_def n)) (λ w, lepoll (succ m) w) hlep };
  have h2 : π (lepoll (cons m m) (cons n n))
    { refine ind_eq (eq_sym (succ_def m)) (λ w, lepoll w (cons n n)) h1 };
  refine cons_lepoll_consD m m n n h2 (mem_irrefl m) (mem_irrefl n)
end;

opaque symbol nat_lepoll_imp_le (m n : τ ι) :
  π (m ∈ omega) → π (n ∈ omega) → π (lepoll m n) → π (le m n) ≔
begin
  assume m n hm hn hlep;
  have hall : π (Ball omega (λ m2, Ball omega (λ n2, lepoll m2 n2 ⇒ le m2 n2)))
    { refine nat_induct (λ m2, Ball omega (λ n2, lepoll m2 n2 ⇒ le m2 n2)) _ _
      { simplify rule off;
        assume n2 hn2 hlep2;
        refine Ord_0_le n2 (nat_into_Ord n2 hn2) }
      { assume m2 hm2 IH n2 hn2 hlep2;
        refine natE n2 (le (succ m2) n2) hn2 _ _
        { assume hn0;
          have h0 : π (lepoll (succ m2) empty)
            { refine ind_eq (eq_sym hn0) (λ w, lepoll (succ m2) w) hlep2 };
          refine ⊥ₑ (succ_neq_0 m2 (lepoll_0_is_0 (succ m2) h0)) }
        { assume np hnp hneq;
          have hlep3 : π (lepoll (succ m2) (succ np))
            { refine ind_eq (eq_sym hneq) (λ w, lepoll (succ m2) w) hlep2 };
          have hmnp : π (lepoll m2 np) { refine succ_lepoll_succD m2 np hlep3 };
          have hle : π (le m2 np) { refine IH np hnp hmnp };
          have hOsnp : π (Ord (succ np)) { refine lt_Ord2 m2 (succ np) hle };
          have hlt2 : π (lt (succ m2) (succ (succ np)))
            { refine ltI (succ m2) (succ (succ np))
                (Ord_succ_mem_iff_bwd m2 (succ np) hOsnp (ltD m2 (succ np) hle))
                (Ord_succ (succ np) hOsnp) };
          refine ind_eq hneq (λ w, le (succ m2) w) hlt2 } } };
  refine bspec omega (λ m2, Ball omega (λ n2, lepoll m2 n2 ⇒ le m2 n2)) m hall hm n hn hlep
end;

opaque symbol nat_eqpoll_iff (m n : τ ι) :
  π (m ∈ omega) → π (n ∈ omega) → π (eqpoll m n ⇔ (m = n)) ≔
begin
  assume m n hm hn;
  apply ∧ᵢ
  { assume he;
    refine eqpollE m n (m = n) he _;
    assume h1 h2;
    refine le_anti_sym m n (nat_lepoll_imp_le m n hm hn h1)
      (nat_lepoll_imp_le n m hn hm h2) }
  { assume heq; rewrite heq; refine eqpoll_refl n }
end;

opaque symbol nat_into_Card (n : τ ι) :
  π (n ∈ omega) → π (Card n) ≔
begin
  assume n hn;
  refine CardI n (nat_into_Ord n hn) _;
  assume j hj he;
  have hjn : π (j ∈ omega) { refine lt_nat_in_nat j n hj hn };
  have heq : π (j = n) { refine ∧ₑ₁ (nat_eqpoll_iff j n hjn hn) he };
  refine mem_irrefl n (ind_eq (eq_sym heq) (λ w, w ∈ n) (ltD j n hj))
end;

// cardinal_0 = nat_0I [THEN nat_into_Card, THEN Card_cardinal_eq] : |0| = 0
opaque symbol cardinal_0 :
  π (cardinal empty = empty) ≔
begin
  refine Card_cardinal_eq empty Card_0
end;

// cardinal_1 = nat_1I [THEN nat_into_Card, THEN Card_cardinal_eq] : |1| = 1
opaque symbol cardinal_1 :
  π (cardinal (succ empty) = succ empty) ≔
begin
  rewrite cardinal_def;
  refine Least_equality (λ k, eqpoll k (succ empty)) (succ empty)
    (eqpoll_refl (succ empty)) (Ord_succ empty Ord_0) _;
  assume j hj he;
  have hjeq : π (j = empty) {
    refine ∨ₑ (∧ₑ₁ (succ_iff j empty) (ltD j (succ empty) hj)) _ _
    { assume h; refine h }
    { assume h; refine ⊥ₑ (emptyE j h) } };
  refine succ_neq_0 empty
    (eqpoll_0_is_0 (succ empty)
      (eqpoll_sym empty (succ empty)
        (ind_eq (eq_sym hjeq) (λ z, eqpoll z (succ empty)) he)))
end;

// schematic conclusion P
opaque symbol succ_lepoll_natE (n : τ ι) (P : Prop) :
  π (lepoll (succ n) n) → π (n ∈ omega) → π P ≔
begin
  assume n P hlep hn;
  have hle : π (le (succ n) n)
    { refine nat_lepoll_imp_le (succ n) n (succ_in_omega n hn) hn hlep };
  refine ⊥ₑ (lt_irrefl (succ n) hle)
end;

opaque symbol nat_lepoll_imp_ex_eqpoll_n (n X : τ ι) :
  π (n ∈ omega) → π (lepoll omega X) →
  π (`∃ (Y : τ ι), Y ⊆ X ∧ eqpoll n Y) ≔
begin
  assume n X hn hlep;
  have hlep' : π (`∃ (f : τ ι), f ∈ inj omega X)
    { refine ind_eq (eq_sym (lepoll_def omega X)) (λ p, p) hlep };
  refine ∃ₑ hlep' _;
  assume f hf;
  have hnw : π (n ⊆ omega) { refine OrdmemD omega n hn Ord_omega };
  have hbij : π (restrict f n ∈ bij n (Image f n))
    { refine restrict_bij f omega X n hf hnw };
  refine ∃ᵢ (Image f n) _;
  apply ∧ᵢ
  { refine Image_fun_subset f omega X n (inj_is_fun f omega X hf) }
  { rewrite eqpoll_def;
    refine ∃ᵢ (restrict f n) hbij }
end;

// ===========================================================================
// ≼, ≺ and natural numbers
// ===========================================================================

opaque symbol lepoll_succ (i : τ ι) :
  π (lepoll i (succ i)) ≔
begin
  assume i; refine subset_imp_lepoll i (succ i) _;
  assume x hx; refine succI2 x i hx
end;

opaque symbol lepoll_imp_lesspoll_succ (A m : τ ι) :
  π (lepoll A m) → π (m ∈ omega) → π (lesspoll A (succ m)) ≔
begin
  assume A m hlep hm;
  rewrite lesspoll_def;
  refine ∧ᵢ (lepoll_trans A m (succ m) hlep (lepoll_succ m)) _;
  assume he;
  refine eqpollE A (succ m) ⊥ he _;
  assume h1 h2;
  refine succ_lepoll_natE m ⊥ (lepoll_trans (succ m) A m h2 hlep) hm
end;

opaque symbol lesspoll_succ_imp_lepoll (A m : τ ι) :
  π (lesspoll A (succ m)) → π (m ∈ omega) → π (lepoll A m) ≔
begin
  assume A m hless hm;
  have hless' : π (lepoll A (succ m) ∧ ¬ eqpoll A (succ m))
    { refine ind_eq (eq_sym (lesspoll_def A (succ m))) (λ p, p) hless };
  have hlep' : π (`∃ (f : τ ι), f ∈ inj A (succ m))
    { refine ind_eq (eq_sym (lepoll_def A (succ m))) (λ p, p) (∧ₑ₁ hless') };
  rewrite lepoll_def;
  refine ∃ₑ hlep' _;
  assume f hf;
  refine inj_not_surj_succ f A m hf _;
  assume hsurj;
  refine (∧ₑ₂ hless') _;
  rewrite eqpoll_def;
  refine ∃ᵢ f _;
  rewrite bij_def;
  refine IntI f (inj A (succ m)) (surj A (succ m)) hf hsurj
end;

opaque symbol lesspoll_succ_iff (m A : τ ι) :
  π (m ∈ omega) → π (lesspoll A (succ m) ⇔ lepoll A m) ≔
begin
  assume m A hm;
  apply ∧ᵢ
  { assume h; refine lesspoll_succ_imp_lepoll A m h hm }
  { assume h; refine lepoll_imp_lesspoll_succ A m h hm }
end;

opaque symbol lepoll_succ_disj (A m : τ ι) :
  π (lepoll A (succ m)) → π (m ∈ omega) →
  π (lepoll A m ∨ eqpoll A (succ m)) ≔
begin
  assume A m hlep hm;
  refine ∨ₑ (em (eqpoll A (succ m))) _ _
  { assume he; refine ∨ᵢ₂ he }
  { assume hne;
    refine ∨ᵢ₁ (lesspoll_succ_imp_lepoll A m _ hm);
    rewrite lesspoll_def;
    refine ∧ᵢ hlep hne }
end;

opaque symbol lesspoll_cardinal_lt (A i : τ ι) :
  π (lesspoll A i) → π (Ord i) → π (lt (cardinal A) i) ≔
begin
  assume A i hless hOi;
  have hless' : π (lepoll A i ∧ ¬ eqpoll A i)
    { refine ind_eq (eq_sym (lesspoll_def A i)) (λ p, p) hless };
  have hle : π (le (cardinal A) i) { refine lepoll_cardinal_le A i (∧ₑ₁ hless') hOi };
  refine ∨ₑ (leE (cardinal A) i hle) _ _
  { assume hmem; refine ltI (cardinal A) i hmem hOi }
  { assume heq;
    have hAcA : π (eqpoll A (cardinal A))
      { refine eqpoll_sym (cardinal A) A (lepoll_Ord_imp_eqpoll A i (∧ₑ₁ hless') hOi) };
    have hAi : π (eqpoll A i)
      { refine ind_eq (eq_sym heq) (λ w, eqpoll A w) hAcA };
    refine ⊥ₑ ((∧ₑ₂ hless') hAi) }
end;

// ===========================================================================
// The first infinite cardinal: Omega, or nat
// ===========================================================================

opaque symbol lt_not_lepoll (n i : τ ι) :
  π (lt n i) → π (n ∈ omega) → π (¬ (lepoll i n)) ≔
begin
  assume n i hlt hn hlep;
  have hsle : π (le (succ n) i)
    { refine succ_leI n i (lt_Ord2 n i hlt) (ltD n i hlt) };
  refine succ_lepoll_natE n ⊥
    (lepoll_trans (succ n) i n (le_imp_lepoll (succ n) i hsle) hlep) hn
end;

opaque symbol Ord_nat_eqpoll_iff (i n : τ ι) :
  π (Ord i) → π (n ∈ omega) → π (eqpoll i n ⇔ (i = n)) ≔
begin
  assume i n hOi hn;
  apply ∧ᵢ
  { assume he;
    refine ∨ₑ (Ord_linear i n hOi (nat_into_Ord n hn)) _ _
    { assume hin;
      have hiw : π (i ∈ omega)
        { refine lt_nat_in_nat i n (ltI i n hin (nat_into_Ord n hn)) hn };
      refine ∧ₑ₁ (nat_eqpoll_iff i n hiw hn) he }
    { assume hd;
      refine ∨ₑ hd _ _
      { assume heq; refine heq }
      { assume hni;
        have hlep : π (lepoll i n)
          { refine eqpoll_imp_lepoll i n he };
        refine ⊥ₑ (lt_not_lepoll n i (ltI n i hni hOi) hn hlep) } } }
  { assume heq; rewrite heq; refine eqpoll_refl n }
end;

opaque symbol Card_nat :
  π (Card omega) ≔
begin
  refine CardI omega Ord_omega _;
  assume j hj he;
  have hjw : π (j ∈ omega) { refine ltD j omega hj };
  have hlep : π (lepoll omega j)
    { refine eqpoll_imp_lepoll omega j (eqpoll_sym j omega he) };
  refine lt_not_lepoll j omega hj hjw hlep
end;

opaque symbol nat_le_cardinal (i : τ ι) :
  π (le omega i) → π (le omega (cardinal i)) ≔
begin
  assume i hle;
  have h1 : π (le (cardinal omega) (cardinal i)) { refine cardinal_mono omega i hle };
  have h2 : π (cardinal omega = omega) { refine Card_cardinal_eq omega Card_nat };
  refine ind_eq (eq_sym h2) (λ w, le w (cardinal i)) h1
end;

opaque symbol n_lesspoll_nat (n : τ ι) :
  π (n ∈ omega) → π (lesspoll n omega) ≔
begin
  assume n hn;
  rewrite lesspoll_def;
  refine ∧ᵢ _ _
  { refine subset_imp_lepoll n omega
      (OrdmemD omega n hn Ord_omega) }
  { assume he;
    have hlep : π (lepoll omega n)
      { refine eqpoll_imp_lepoll omega n (eqpoll_sym n omega he) };
    refine lt_not_lepoll n omega (ltI n omega hn Ord_omega) hn hlep }
end;

// ===========================================================================
// Towards Cardinal Arithmetic — congruence laws
// ===========================================================================

opaque symbol cons_lepoll_cong (A B b a : τ ι) :
  π (lepoll A B) → π (b ∉ B) → π (lepoll (cons a A) (cons b B)) ≔
begin
  assume A B b a hlep hb;
  have hlep' : π (`∃ (f : τ ι), f ∈ inj A B)
    { refine ind_eq (eq_sym (lepoll_def A B)) (λ p, p) hlep };
  rewrite lepoll_def;
  refine ∃ₑ hlep' _;
  assume f hf;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hf };
  have hAmem : Π x : τ ι, π (x ∈ cons a A) → π (¬ (x = a)) → π (x ∈ A)
    { assume x hx hne;
      refine ∨ₑ (∧ₑ₁ (cons_iff x a A) hx) _ _
      { assume he; refine ⊥ₑ (hne he) }
      { assume h; refine h } };
  have htype : π (Ball (cons a A) (λ x, If (x = a) b (fapply f x) ∈ cons b B))
    { assume x hx;
      refine ∨ₑ (em (x = a)) _ _
      { assume hyes;
        refine ind_eq (If_P (x = a) b (fapply f x) hyes) (λ w, w ∈ cons b B) (consI1 b B) }
      { assume hno;
        refine ind_eq (If_not_P (x = a) b (fapply f x) hno) (λ w, w ∈ cons b B)
          (consI2 (fapply f x) b B (fapply_type f x A (λ _, B) hffun (hAmem x hx hno))) } };
  refine ∃ᵢ (Lambda (cons a A) (λ x, If (x = a) b (fapply f x))) _;
  rewrite inj_def;
  refine CollectI (Lambda (cons a A) (λ x, If (x = a) b (fapply f x)))
    (Pi (cons a A) (λ _, cons b B))
    (λ h, Ball (cons a A) (λ w, Ball (cons a A) (λ x, fapply h w = fapply h x ⇒ w = x)))
    (lam_type (cons a A) (λ x, If (x = a) b (fapply f x)) (λ _, cons b B) htype) _;
  assume w hw x hx heq;
  have hbw : π (fapply (Lambda (cons a A) (λ z, If (z = a) b (fapply f z))) w
      = If (w = a) b (fapply f w))
    { refine beta (cons a A) (λ z, If (z = a) b (fapply f z)) w hw };
  have hbx : π (fapply (Lambda (cons a A) (λ z, If (z = a) b (fapply f z))) x
      = If (x = a) b (fapply f x))
    { refine beta (cons a A) (λ z, If (z = a) b (fapply f z)) x hx };
  have heq2 : π (If (w = a) b (fapply f w) = If (x = a) b (fapply f x))
    { rewrite left hbw; rewrite left hbx; apply heq };
  refine ∨ₑ (em (w = a)) _ _
  { assume hyw;
    refine ∨ₑ (em (x = a)) _ _
    { assume hyx; refine eq_trans hyw (eq_sym hyx) }
    { assume hnx;
      have h3 : π (b = fapply f x)
        { refine eq_trans (eq_sym (If_P (w = a) b (fapply f w) hyw))
            (eq_trans heq2 (If_not_P (x = a) b (fapply f x) hnx)) };
      have hfxB : π (fapply f x ∈ B)
        { refine fapply_type f x A (λ _, B) hffun (hAmem x hx hnx) };
      refine ⊥ₑ (hb (ind_eq h3 (λ z, z ∈ B) hfxB)) } }
  { assume hnw;
    refine ∨ₑ (em (x = a)) _ _
    { assume hyx;
      have h3 : π (fapply f w = b)
        { refine eq_trans (eq_sym (If_not_P (w = a) b (fapply f w) hnw))
            (eq_trans heq2 (If_P (x = a) b (fapply f x) hyx)) };
      have hfwB : π (fapply f w ∈ B)
        { refine fapply_type f w A (λ _, B) hffun (hAmem w hw hnw) };
      refine ⊥ₑ (hb (ind_eq (eq_sym h3) (λ z, z ∈ B) hfwB)) }
    { assume hnx;
      have h3 : π (fapply f w = fapply f x)
        { refine eq_trans (eq_sym (If_not_P (w = a) b (fapply f w) hnw))
            (eq_trans heq2 (If_not_P (x = a) b (fapply f x) hnx)) };
      refine inj_apply_equality f A B w x hf h3 (hAmem w hw hnw) (hAmem x hx hnx) } }
end;

opaque symbol cons_eqpoll_cong (A B a b : τ ι) :
  π (eqpoll A B) → π (a ∉ A) → π (b ∉ B) → π (eqpoll (cons a A) (cons b B)) ≔
begin
  assume A B a b he ha hb;
  refine eqpollE A B (eqpoll (cons a A) (cons b B)) he _;
  assume h1 h2;
  refine eqpollI (cons a A) (cons b B)
    (cons_lepoll_cong A B b a h1 hb)
    (cons_lepoll_cong B A a b h2 ha)
end;

opaque symbol cons_lepoll_cons_iff (a A b B : τ ι) :
  π (a ∉ A) → π (b ∉ B) → π (lepoll (cons a A) (cons b B) ⇔ lepoll A B) ≔
begin
  assume a A b B ha hb;
  apply ∧ᵢ
  { assume h; refine cons_lepoll_consD a A b B h ha hb }
  { assume h; refine cons_lepoll_cong A B b a h hb }
end;

opaque symbol cons_eqpoll_cons_iff (a A b B : τ ι) :
  π (a ∉ A) → π (b ∉ B) → π (eqpoll (cons a A) (cons b B) ⇔ eqpoll A B) ≔
begin
  assume a A b B ha hb;
  apply ∧ᵢ
  { assume h; refine cons_eqpoll_consD a A b B h ha hb }
  { assume h; refine cons_eqpoll_cong A B a b h ha hb }
end;

opaque symbol singleton_eqpoll_1 (a : τ ι) :
  π (eqpoll (singleton a) (succ empty)) ≔
begin
  assume a;
  have h : π (eqpoll (cons a empty) (cons empty empty))
    { refine cons_eqpoll_cong empty empty a empty (eqpoll_refl empty)
        (emptyE a) (emptyE empty) };
  refine ind_eq (succ_def empty) (λ w, eqpoll (singleton a) w) h
end;

opaque symbol cardinal_singleton (a : τ ι) :
  π (cardinal (singleton a) = succ empty) ≔
begin
  assume a;
  refine eq_trans (cardinal_cong (singleton a) (succ empty) (singleton_eqpoll_1 a)) cardinal_1
end;

opaque symbol not_0_is_lepoll_1 (A : τ ι) :
  π (A ≠ empty) → π (lepoll (succ empty) A) ≔
begin
  assume A hne;
  refine not_emptyE A (lepoll (succ empty) A) hne _;
  assume a ha;
  rewrite lepoll_def;
  refine ∃ᵢ (Lambda (succ empty) (λ _, a)) _;
  refine lam_injective (succ empty) A (λ _, a) (λ _, empty) _ _
  { assume x hx; refine ha }
  { assume x hx;
    refine ∨ₑ (∧ₑ₁ (succ_iff x empty) hx) _ _
    { assume he; refine eq_sym he }
    { assume h0; refine ⊥ₑ (emptyE x h0) } }
end;

opaque symbol succ_eqpoll_cong (A B : τ ι) :
  π (eqpoll A B) → π (eqpoll (succ A) (succ B)) ≔
begin
  assume A B he;
  have h : π (eqpoll (cons A A) (cons B B))
    { refine cons_eqpoll_cong A B A B he (mem_irrefl A) (mem_irrefl B) };
  have h2 : π (eqpoll (succ A) (cons B B))
    { refine ind_eq (succ_def A) (λ w, eqpoll w (cons B B)) h };
  refine ind_eq (succ_def B) (λ w, eqpoll (succ A) w) h2
end;

opaque symbol sum_eqpoll_cong (A C B D : τ ι) :
  π (eqpoll A C) → π (eqpoll B D) → π (eqpoll (sum A B) (sum C D)) ≔
begin
  assume A C B D hAC hBD;
  have hAC' : π (`∃ (f : τ ι), f ∈ bij A C)
    { refine ind_eq (eq_sym (eqpoll_def A C)) (λ p, p) hAC };
  have hBD' : π (`∃ (f : τ ι), f ∈ bij B D)
    { refine ind_eq (eq_sym (eqpoll_def B D)) (λ p, p) hBD };
  rewrite eqpoll_def;
  refine ∃ₑ hAC' _;
  assume f hf;
  refine ∃ₑ hBD' _;
  assume g hg;
  refine ∃ᵢ (Lambda (sum A B)
    (λ z, case_sum (λ a, Inl (fapply f a)) (λ b, Inr (fapply g b)) z)) _;
  refine lam_bijective (sum A B) (sum C D)
    (λ z, case_sum (λ a, Inl (fapply f a)) (λ b, Inr (fapply g b)) z)
    (λ z, case_sum (λ c, Inl (fapply (converse f) c)) (λ d, Inr (fapply (converse g) d)) z)
    _ _ _ _
  { assume z hz;
    refine sumE z A B
      (case_sum (λ a, Inl (fapply f a)) (λ b, Inr (fapply g b)) z ∈ sum C D) hz _ _
    { assume a ha hze;
      rewrite hze;
      refine ind_eq (case_Inl (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) a)
        (λ w, w ∈ sum C D)
        (InlI (fapply f a) C D (bij_apply f A C a hf ha)) }
    { assume b hb hze;
      rewrite hze;
      refine ind_eq (case_Inr (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) b)
        (λ w, w ∈ sum C D)
        (InrI (fapply g b) C D (bij_apply g B D b hg hb)) } }
  { assume z hz;
    refine sumE z C D
      (case_sum (λ c, Inl (fapply (converse f) c)) (λ d, Inr (fapply (converse g) d)) z ∈ sum A B) hz _ _
    { assume c hc hze;
      rewrite hze;
      refine ind_eq (case_Inl (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) c)
        (λ w, w ∈ sum A B)
        (InlI (fapply (converse f) c) A B (converse_apply_type f A C c hf hc)) }
    { assume d hd hze;
      rewrite hze;
      refine ind_eq (case_Inr (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) d)
        (λ w, w ∈ sum A B)
        (InrI (fapply (converse g) d) A B (converse_apply_type g B D d hg hd)) } }
  { assume z hz;
    refine sumE z A B
      (case_sum (λ c, Inl (fapply (converse f) c)) (λ d, Inr (fapply (converse g) d))
         (case_sum (λ a, Inl (fapply f a)) (λ b, Inr (fapply g b)) z) = z) hz _ _
    { assume a ha hze;
      rewrite hze;
      have h1 : π (case_sum (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) (Inl a)
          = Inl (fapply f a))
        { refine case_Inl (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) a };
      rewrite h1;
      have h2 : π (case_sum (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2))
          (Inl (fapply f a)) = Inl (fapply (converse f) (fapply f a)))
        { refine case_Inl (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) (fapply f a) };
      rewrite h2;
      refine feq Inl (left_inverse_bij f A C a hf ha) }
    { assume b hb hze;
      rewrite hze;
      have h1 : π (case_sum (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) (Inr b)
          = Inr (fapply g b))
        { refine case_Inr (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) b };
      rewrite h1;
      have h2 : π (case_sum (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2))
          (Inr (fapply g b)) = Inr (fapply (converse g) (fapply g b)))
        { refine case_Inr (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) (fapply g b) };
      rewrite h2;
      refine feq Inr (left_inverse_bij g B D b hg hb) } }
  { assume z hz;
    refine sumE z C D
      (case_sum (λ a, Inl (fapply f a)) (λ b, Inr (fapply g b))
         (case_sum (λ c, Inl (fapply (converse f) c)) (λ d, Inr (fapply (converse g) d)) z) = z) hz _ _
    { assume c hc hze;
      rewrite hze;
      have h1 : π (case_sum (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) (Inl c)
          = Inl (fapply (converse f) c))
        { refine case_Inl (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) c };
      rewrite h1;
      have h2 : π (case_sum (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2))
          (Inl (fapply (converse f) c)) = Inl (fapply f (fapply (converse f) c)))
        { refine case_Inl (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) (fapply (converse f) c) };
      rewrite h2;
      refine feq Inl (right_inverse_bij f A C c hf hc) }
    { assume d hd hze;
      rewrite hze;
      have h1 : π (case_sum (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) (Inr d)
          = Inr (fapply (converse g) d))
        { refine case_Inr (λ c2, Inl (fapply (converse f) c2)) (λ d2, Inr (fapply (converse g) d2)) d };
      rewrite h1;
      have h2 : π (case_sum (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2))
          (Inr (fapply (converse g) d)) = Inr (fapply g (fapply (converse g) d)))
        { refine case_Inr (λ a2, Inl (fapply f a2)) (λ b2, Inr (fapply g b2)) (fapply (converse g) d) };
      rewrite h2;
      refine feq Inr (right_inverse_bij g B D d hg hd) } }
end;

opaque symbol prod_eqpoll_cong (A C B D : τ ι) :
  π (eqpoll A C) → π (eqpoll B D) →
  π (eqpoll (Sigma A (λ _, B)) (Sigma C (λ _, D))) ≔
begin
  assume A C B D hAC hBD;
  have hAC' : π (`∃ (f : τ ι), f ∈ bij A C)
    { refine ind_eq (eq_sym (eqpoll_def A C)) (λ p, p) hAC };
  have hBD' : π (`∃ (f : τ ι), f ∈ bij B D)
    { refine ind_eq (eq_sym (eqpoll_def B D)) (λ p, p) hBD };
  rewrite eqpoll_def;
  refine ∃ₑ hAC' _;
  assume f hf;
  refine ∃ₑ hBD' _;
  assume g hg;
  refine ∃ᵢ (Lambda (Sigma A (λ _, B))
    (λ z, Pair (fapply f (fst z)) (fapply g (snd z)))) _;
  refine lam_bijective (Sigma A (λ _, B)) (Sigma C (λ _, D))
    (λ z, Pair (fapply f (fst z)) (fapply g (snd z)))
    (λ z, Pair (fapply (converse f) (fst z)) (fapply (converse g) (snd z)))
    _ _ _ _
  { assume z hz;
    refine ∃ₑ (SigmaE z A (λ _, B) hz) _;
    assume a ha;
    refine ∃ₑ (∧ₑ₂ ha) _;
    assume b hb;
    have hze : π (z = Pair a b) { refine ∧ₑ₂ hb };
    rewrite hze;
    try simplify rule off;
    repeat orelse rewrite fst_conv rewrite snd_conv;
    refine SigmaI (fapply f a) (fapply g b) C (λ _, D)
      (bij_apply f A C a hf (∧ₑ₁ ha)) (bij_apply g B D b hg (∧ₑ₁ hb)) }
  { assume z hz;
    refine ∃ₑ (SigmaE z C (λ _, D) hz) _;
    assume c hc;
    refine ∃ₑ (∧ₑ₂ hc) _;
    assume d hd;
    have hze : π (z = Pair c d) { refine ∧ₑ₂ hd };
    rewrite hze;
    try simplify rule off;
    repeat orelse rewrite fst_conv rewrite snd_conv;
    refine SigmaI (fapply (converse f) c) (fapply (converse g) d) A (λ _, B)
      (converse_apply_type f A C c hf (∧ₑ₁ hc))
      (converse_apply_type g B D d hg (∧ₑ₁ hd)) }
  { assume z hz;
    refine ∃ₑ (SigmaE z A (λ _, B) hz) _;
    assume a ha;
    refine ∃ₑ (∧ₑ₂ ha) _;
    assume b hb;
    have hze : π (z = Pair a b) { refine ∧ₑ₂ hb };
    rewrite hze;
    try simplify rule off;
    repeat orelse rewrite fst_conv rewrite snd_conv;
    rewrite (left_inverse_bij f A C a hf (∧ₑ₁ ha));
    rewrite (left_inverse_bij g B D b hg (∧ₑ₁ hb));
    reflexivity }
  { assume z hz;
    refine ∃ₑ (SigmaE z C (λ _, D) hz) _;
    assume c hc;
    refine ∃ₑ (∧ₑ₂ hc) _;
    assume d hd;
    have hze : π (z = Pair c d) { refine ∧ₑ₂ hd };
    rewrite hze;
    try simplify rule off;
    repeat orelse rewrite fst_conv rewrite snd_conv;
    rewrite (right_inverse_bij f A C c hf (∧ₑ₁ hc));
    rewrite (right_inverse_bij g B D d hg (∧ₑ₁ hd));
    reflexivity }
end;

opaque symbol inj_disjoint_eqpoll (f A B : τ ι) :
  π (f ∈ inj A B) → π (Int A B = empty) →
  π (eqpoll (Un A (Diff B (range f))) B) ≔
begin
  assume f A B hf hAB;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hf };
  have hcfun : π (converse f ∈ Pi (range f) (λ _, A))
    { refine inj_converse_fun f A B hf };
  have hBside : Π x : τ ι, π (x ∈ Un A (Diff B (range f))) → π (¬ (x ∈ A)) →
      π (x ∈ Diff B (range f))
    { assume x hx hnA;
      refine ∨ₑ (UnE x A (Diff B (range f)) hx) _ _
      { assume h; refine ⊥ₑ (hnA h) }
      { assume h; refine h } };
  have hrangeB : π (range f ⊆ B)
    { assume y hy;
      refine ∃ₑ (rangeE y f hy) _;
      assume a ha;
      have hS : π (Pair a y ∈ Sigma A (λ _, B))
        { refine ∧ₑ₁ (∧ₑ₂ (∧ₑ₁ (Pi_iff f A (λ _, B)) hffun)) (Pair a y) ha };
      refine ind_eq (eq_sym (snd_conv a y)) (λ w, w ∈ B)
        (SigmaD2 (Pair a y) A (λ _, B) hS) };
  rewrite eqpoll_def;
  refine ∃ᵢ (Lambda (Un A (Diff B (range f)))
    (λ x, If (x ∈ A) (fapply f x) x)) _;
  refine lam_bijective (Un A (Diff B (range f))) B
    (λ x, If (x ∈ A) (fapply f x) x)
    (λ y, If (y ∈ range f) (fapply (converse f) y) y)
    _ _ _ _
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hA;
      refine ind_eq (If_P (x ∈ A) (fapply f x) x hA) (λ w, w ∈ B)
        (fapply_type f x A (λ _, B) hffun hA) }
    { assume hnA;
      refine ind_eq (If_not_P (x ∈ A) (fapply f x) x hnA) (λ w, w ∈ B)
        (DiffD1 x B (range f) (hBside x hx hnA)) } }
  { assume y hy;
    refine ∨ₑ (em (y ∈ range f)) _ _
    { assume hr;
      refine ind_eq (If_P (y ∈ range f) (fapply (converse f) y) y hr)
        (λ w, w ∈ Un A (Diff B (range f)))
        (UnI1 (fapply (converse f) y) A (Diff B (range f))
          (fapply_type (converse f) y (range f) (λ _, A) hcfun hr)) }
    { assume hnr;
      refine ind_eq (If_not_P (y ∈ range f) (fapply (converse f) y) y hnr)
        (λ w, w ∈ Un A (Diff B (range f)))
        (UnI2 y A (Diff B (range f)) (DiffI y B (range f) hy hnr)) } }
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hA;
      have h1 : π (If (x ∈ A) (fapply f x) x = fapply f x)
        { refine If_P (x ∈ A) (fapply f x) x hA };
      rewrite h1;
      have hfr : π (fapply f x ∈ range f)
        { refine rangeI x (fapply f x) f
            (Pi_apply_Pair f x A (λ _, B) hffun hA) };
      have h2 : π (If (fapply f x ∈ range f) (fapply (converse f) (fapply f x)) (fapply f x)
          = fapply (converse f) (fapply f x))
        { refine If_P (fapply f x ∈ range f) (fapply (converse f) (fapply f x)) (fapply f x) hfr };
      rewrite h2;
      refine left_inverse f A B x hf hA }
    { assume hnA;
      have hxD : π (x ∈ Diff B (range f)) { refine hBside x hx hnA };
      have h1 : π (If (x ∈ A) (fapply f x) x = x)
        { refine If_not_P (x ∈ A) (fapply f x) x hnA };
      rewrite h1;
      refine If_not_P (x ∈ range f) (fapply (converse f) x) x
        (DiffD2 x B (range f) hxD) } }
  { assume y hy;
    refine ∨ₑ (em (y ∈ range f)) _ _
    { assume hr;
      have h1 : π (If (y ∈ range f) (fapply (converse f) y) y = fapply (converse f) y)
        { refine If_P (y ∈ range f) (fapply (converse f) y) y hr };
      rewrite h1;
      have hcA : π (fapply (converse f) y ∈ A)
        { refine fapply_type (converse f) y (range f) (λ _, A) hcfun hr };
      have h2 : π (If (fapply (converse f) y ∈ A) (fapply f (fapply (converse f) y)) (fapply (converse f) y)
          = fapply f (fapply (converse f) y))
        { refine If_P (fapply (converse f) y ∈ A) (fapply f (fapply (converse f) y)) (fapply (converse f) y) hcA };
      rewrite h2;
      refine right_inverse f A B y hf hr }
    { assume hnr;
      have h1 : π (If (y ∈ range f) (fapply (converse f) y) y = y)
        { refine If_not_P (y ∈ range f) (fapply (converse f) y) y hnr };
      rewrite h1;
      have hnA : π (¬ (y ∈ A))
        { assume hyA;
          refine equals0D (Int A B) y hAB (IntI y A B hyA hy) };
      refine If_not_P (y ∈ A) (fapply f y) y hnA } }
end;

// ===========================================================================
// Lemmas by Krzysztof Grabczewski
// ===========================================================================

opaque symbol Diff_sing_lepoll (a A n : τ ι) :
  π (a ∈ A) → π (lepoll A (succ n)) → π (lepoll (Diff A (singleton a)) n) ≔
begin
  assume a A n ha hlep;
  have hconsA : π (cons a (Diff A (singleton a)) = A)
    { refine equality_iffI (cons a (Diff A (singleton a))) A _;
      assume z;
      apply ∧ᵢ
      { assume hz;
        refine ∨ₑ (∧ₑ₁ (cons_iff z a (Diff A (singleton a))) hz) _ _
        { assume he; refine ind_eq he (λ w, w ∈ A) ha }
        { assume h; refine DiffD1 z A (singleton a) h } }
      { assume hz;
        refine ∨ₑ (em (z = a)) _ _
        { assume he; refine ind_eq he (λ w, w ∈ cons a (Diff A (singleton a))) (consI1 a (Diff A (singleton a))) }
        { assume hne;
          refine consI2 z a (Diff A (singleton a)) (DiffI z A (singleton a) hz _);
          assume hzs;
          refine hne (∧ₑ₁ (singleton_iff z a) hzs) } } };
  have hlep2 : π (lepoll (cons a (Diff A (singleton a))) (succ n))
    { refine ind_eq hconsA (λ w, lepoll w (succ n)) hlep };
  have hlep3 : π (lepoll (cons a (Diff A (singleton a))) (cons n n))
    { refine ind_eq (eq_sym (succ_def n)) (λ w, lepoll (cons a (Diff A (singleton a))) w) hlep2 };
  refine cons_lepoll_consD a (Diff A (singleton a)) n n hlep3 _ (mem_irrefl n);
  assume hmem;
  refine DiffD2 a A (singleton a) hmem (singletonI a)
end;

opaque symbol lepoll_Diff_sing (n A a : τ ι) :
  π (lepoll (succ n) A) → π (lepoll n (Diff A (singleton a))) ≔
begin
  assume n A a hlep;
  have hsub : π (A ⊆ cons a (Diff A (singleton a)))
    { assume z hz;
      refine ∨ₑ (em (z = a)) _ _
      { assume he; refine ind_eq he (λ w, w ∈ cons a (Diff A (singleton a))) (consI1 a (Diff A (singleton a))) }
      { assume hne;
        refine consI2 z a (Diff A (singleton a)) (DiffI z A (singleton a) hz _);
        assume hzs;
        refine hne (∧ₑ₁ (singleton_iff z a) hzs) } };
  have h1 : π (lepoll (cons n n) A)
    { refine ind_eq (eq_sym (succ_def n)) (λ w, lepoll w A) hlep };
  have h2 : π (lepoll (cons n n) (cons a (Diff A (singleton a))))
    { refine lepoll_trans (cons n n) A (cons a (Diff A (singleton a))) h1
        (subset_imp_lepoll A (cons a (Diff A (singleton a))) hsub) };
  refine cons_lepoll_consD n n a (Diff A (singleton a)) h2 (mem_irrefl n) _;
  assume hmem;
  refine DiffD2 a A (singleton a) hmem (singletonI a)
end;

opaque symbol Diff_sing_eqpoll (a A n : τ ι) :
  π (a ∈ A) → π (eqpoll A (succ n)) → π (eqpoll (Diff A (singleton a)) n) ≔
begin
  assume a A n ha he;
  refine eqpollE A (succ n) (eqpoll (Diff A (singleton a)) n) he _;
  assume h1 h2;
  refine eqpollI (Diff A (singleton a)) n
    (Diff_sing_lepoll a A n ha h1)
    (lepoll_Diff_sing n A a h2)
end;

opaque symbol lepoll_1_is_sing (A a : τ ι) :
  π (lepoll A (succ empty)) → π (a ∈ A) → π (A = singleton a) ≔
begin
  assume A a hlep ha;
  have hD : π (Diff A (singleton a) = empty)
    { refine lepoll_0_is_0 (Diff A (singleton a)) (Diff_sing_lepoll a A empty ha hlep) };
  refine equality_iffI A (singleton a) _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine ∨ₑ (em (z = a)) _ _
    { assume he; refine ind_eq he (λ w, w ∈ singleton a) (singletonI a) }
    { assume hne;
      have hzD : π (z ∈ Diff A (singleton a))
        { refine DiffI z A (singleton a) hz _;
          assume hzs;
          refine hne (∧ₑ₁ (singleton_iff z a) hzs) };
      refine ⊥ₑ (emptyE z (ind_eq (eq_sym hD) (λ w, z ∈ w) hzD)) } }
  { assume hz;
    refine ind_eq (∧ₑ₁ (singleton_iff z a) hz) (λ w, w ∈ A) ha }
end;

opaque symbol Un_lepoll_sum (A B : τ ι) :
  π (lepoll (Un A B) (sum A B)) ≔
begin
  assume A B;
  have hBmem : Π x : τ ι, π (x ∈ Un A B) → π (¬ (x ∈ A)) → π (x ∈ B)
    { assume x hx hnA;
      refine ∨ₑ (UnE x A B hx) _ _
      { assume h; refine ⊥ₑ (hnA h) }
      { assume h; refine h } };
  have htype : π (Ball (Un A B) (λ x, If (x ∈ A) (Inl x) (Inr x) ∈ sum A B))
    { assume x hx;
      refine ∨ₑ (em (x ∈ A)) _ _
      { assume hA;
        refine ind_eq (If_P (x ∈ A) (Inl x) (Inr x) hA) (λ w, w ∈ sum A B)
          (InlI x A B hA) }
      { assume hnA;
        refine ind_eq (If_not_P (x ∈ A) (Inl x) (Inr x) hnA) (λ w, w ∈ sum A B)
          (InrI x A B (hBmem x hx hnA)) } };
  rewrite lepoll_def;
  refine ∃ᵢ (Lambda (Un A B) (λ x, If (x ∈ A) (Inl x) (Inr x))) _;
  rewrite inj_def;
  refine CollectI (Lambda (Un A B) (λ x, If (x ∈ A) (Inl x) (Inr x)))
    (Pi (Un A B) (λ _, sum A B))
    (λ h, Ball (Un A B) (λ w, Ball (Un A B) (λ x, fapply h w = fapply h x ⇒ w = x)))
    (lam_type (Un A B) (λ x, If (x ∈ A) (Inl x) (Inr x)) (λ _, sum A B) htype) _;
  assume w hw x hx heq;
  have hbw : π (fapply (Lambda (Un A B) (λ z, If (z ∈ A) (Inl z) (Inr z))) w
      = If (w ∈ A) (Inl w) (Inr w))
    { refine beta (Un A B) (λ z, If (z ∈ A) (Inl z) (Inr z)) w hw };
  have hbx : π (fapply (Lambda (Un A B) (λ z, If (z ∈ A) (Inl z) (Inr z))) x
      = If (x ∈ A) (Inl x) (Inr x))
    { refine beta (Un A B) (λ z, If (z ∈ A) (Inl z) (Inr z)) x hx };
  have heq2 : π (If (w ∈ A) (Inl w) (Inr w) = If (x ∈ A) (Inl x) (Inr x))
    { rewrite left hbw; rewrite left hbx; apply heq };
  refine ∨ₑ (em (w ∈ A)) _ _
  { assume hwA;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      have h3 : π (Inl w = Inl x)
        { refine eq_trans (eq_sym (If_P (w ∈ A) (Inl w) (Inr w) hwA))
            (eq_trans heq2 (If_P (x ∈ A) (Inl x) (Inr x) hxA)) };
      refine Inl_inject w x h3 }
    { assume hnx;
      have h3 : π (Inl w = Inr x)
        { refine eq_trans (eq_sym (If_P (w ∈ A) (Inl w) (Inr w) hwA))
            (eq_trans heq2 (If_not_P (x ∈ A) (Inl x) (Inr x) hnx)) };
      refine Inl_neq_Inr w x (w = x) h3 } }
  { assume hnw;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      have h3 : π (Inl x = Inr w)
        { refine eq_sym (eq_trans (eq_sym (If_not_P (w ∈ A) (Inl w) (Inr w) hnw))
            (eq_trans heq2 (If_P (x ∈ A) (Inl x) (Inr x) hxA))) };
      refine Inl_neq_Inr x w (w = x) h3 }
    { assume hnx;
      have h3 : π (Inr w = Inr x)
        { refine eq_trans (eq_sym (If_not_P (w ∈ A) (Inl w) (Inr w) hnw))
            (eq_trans heq2 (If_not_P (x ∈ A) (Inl x) (Inr x) hnx)) };
      refine Inr_inject w x h3 } }
end;

opaque symbol well_ord_Un (X R Y S : τ ι) :
  π (well_ord X R) → π (well_ord Y S) → π (`∃ (T : τ ι), well_ord (Un X Y) T) ≔
begin
  assume X R Y S hwoX hwoY;
  refine lepoll_well_ord (Un X Y) (sum X Y) (radd X R Y S)
    (Un_lepoll_sum X Y) (well_ord_radd X R Y S hwoX hwoY)
end;

opaque symbol disj_Un_eqpoll_sum (A B : τ ι) :
  π (Int A B = empty) → π (eqpoll (Un A B) (sum A B)) ≔
begin
  assume A B hAB;
  have hBmem : Π x : τ ι, π (x ∈ Un A B) → π (¬ (x ∈ A)) → π (x ∈ B)
    { assume x hx hnA;
      refine ∨ₑ (UnE x A B hx) _ _
      { assume h; refine ⊥ₑ (hnA h) }
      { assume h; refine h } };
  rewrite eqpoll_def;
  refine ∃ᵢ (Lambda (Un A B) (λ x, If (x ∈ A) (Inl x) (Inr x))) _;
  refine lam_bijective (Un A B) (sum A B)
    (λ x, If (x ∈ A) (Inl x) (Inr x))
    (λ z, case_sum (λ a, a) (λ b, b) z) _ _ _ _
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hA;
      refine ind_eq (If_P (x ∈ A) (Inl x) (Inr x) hA) (λ w, w ∈ sum A B)
        (InlI x A B hA) }
    { assume hnA;
      refine ind_eq (If_not_P (x ∈ A) (Inl x) (Inr x) hnA) (λ w, w ∈ sum A B)
        (InrI x A B (hBmem x hx hnA)) } }
  { assume z hz;
    refine sumE z A B (case_sum (λ a, a) (λ b, b) z ∈ Un A B) hz _ _
    { assume a ha hze;
      rewrite hze;
      refine ind_eq (case_Inl (λ a2, a2) (λ b2, b2) a) (λ w, w ∈ Un A B)
        (UnI1 a A B ha) }
    { assume b hb hze;
      rewrite hze;
      refine ind_eq (case_Inr (λ a2, a2) (λ b2, b2) b) (λ w, w ∈ Un A B)
        (UnI2 b A B hb) } }
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hA;
      have h1 : π (If (x ∈ A) (Inl x) (Inr x) = Inl x)
        { refine If_P (x ∈ A) (Inl x) (Inr x) hA };
      rewrite h1;
      refine case_Inl (λ a2, a2) (λ b2, b2) x }
    { assume hnA;
      have h1 : π (If (x ∈ A) (Inl x) (Inr x) = Inr x)
        { refine If_not_P (x ∈ A) (Inl x) (Inr x) hnA };
      rewrite h1;
      refine case_Inr (λ a2, a2) (λ b2, b2) x } }
  { assume z hz;
    refine sumE z A B
      (If (case_sum (λ a, a) (λ b, b) z ∈ A) (Inl (case_sum (λ a, a) (λ b, b) z))
          (Inr (case_sum (λ a, a) (λ b, b) z)) = z) hz _ _
    { assume a ha hze;
      rewrite hze;
      have h1 : π (case_sum (λ a2, a2) (λ b2, b2) (Inl a) = a)
        { refine case_Inl (λ a2, a2) (λ b2, b2) a };
      rewrite h1;
      refine If_P (a ∈ A) (Inl a) (Inr a) ha }
    { assume b hb hze;
      rewrite hze;
      have h1 : π (case_sum (λ a2, a2) (λ b2, b2) (Inr b) = b)
        { refine case_Inr (λ a2, a2) (λ b2, b2) b };
      rewrite h1;
      have hnA : π (¬ (b ∈ A))
        { assume hbA;
          refine equals0D (Int A B) b hAB (IntI b A B hbA hb) };
      refine If_not_P (b ∈ A) (Inl b) (Inr b) hnA } }
end;

// ===========================================================================
// Finite and infinite sets
// ===========================================================================

opaque symbol eqpoll_imp_Finite_iff (A B : τ ι) :
  π (eqpoll A B) → π (Finite A ⇔ Finite B) ≔
begin
  assume A B he;
  apply ∧ᵢ
  { assume hF;
    have hF' : π (Bex omega (λ n, eqpoll A n))
      { refine ind_eq (eq_sym (Finite_def A)) (λ p, p) hF };
    rewrite Finite_def;
    refine ∃ₑ hF' _;
    assume n hn;
    refine ∃ᵢ n (∧ᵢ (∧ₑ₁ hn) (eqpoll_trans B A n (eqpoll_sym A B he) (∧ₑ₂ hn))) }
  { assume hF;
    have hF' : π (Bex omega (λ n, eqpoll B n))
      { refine ind_eq (eq_sym (Finite_def B)) (λ p, p) hF };
    rewrite Finite_def;
    refine ∃ₑ hF' _;
    assume n hn;
    refine ∃ᵢ n (∧ᵢ (∧ₑ₁ hn) (eqpoll_trans A B n he (∧ₑ₂ hn))) }
end;

opaque symbol Finite_0 :
  π (Finite empty) ≔
begin
  rewrite Finite_def;
  refine ∃ᵢ empty (∧ᵢ zero_in_omega (eqpoll_refl empty))
end;

opaque symbol Finite_cons (x y : τ ι) :
  π (Finite x) → π (Finite (cons y x)) ≔
begin
  assume x y hF;
  refine ∨ₑ (em (y ∈ x)) _ _
  { assume hyx;
    have heq : π (cons y x = x)
      { refine equality_iffI (cons y x) x _;
        assume z;
        apply ∧ᵢ
        { assume hz;
          refine ∨ₑ (∧ₑ₁ (cons_iff z y x) hz) _ _
          { assume he; refine ind_eq he (λ w, w ∈ x) hyx }
          { assume h; refine h } }
        { assume hz; refine consI2 z y x hz } };
    refine ind_eq heq (λ w, Finite w) hF }
  { assume hny;
    have hF' : π (Bex omega (λ n, eqpoll x n))
      { refine ind_eq (eq_sym (Finite_def x)) (λ p, p) hF };
    rewrite Finite_def;
    refine ∃ₑ hF' _;
    assume n hn;
    have he2 : π (eqpoll (cons y x) (cons n n))
      { refine cons_eqpoll_cong x n y n (∧ₑ₂ hn) hny (mem_irrefl n) };
    have he3 : π (eqpoll (cons y x) (succ n))
      { refine ind_eq (succ_def n) (λ w, eqpoll (cons y x) w) he2 };
    refine ∃ᵢ (succ n) (∧ᵢ (succ_in_omega n (∧ₑ₁ hn)) he3) }
end;

opaque symbol Finite_succ (x : τ ι) :
  π (Finite x) → π (Finite (succ x)) ≔
begin
  assume x hF;
  refine ind_eq (succ_def x) (λ w, Finite w) (Finite_cons x x hF)
end;

opaque symbol lepoll_nat_imp_Finite (A n : τ ι) :
  π (lepoll A n) → π (n ∈ omega) → π (Finite A) ≔
begin
  assume A n hlep hn;
  have hall : π (Ball omega (λ n2, `∀ (X : τ ι), lepoll X n2 ⇒ Finite X))
    { refine nat_induct (λ n2, `∀ (X : τ ι), lepoll X n2 ⇒ Finite X) _ _
      { simplify rule off;
        assume X hX;
        have h0 : π (X = empty) { refine lepoll_0_is_0 X hX };
        refine ind_eq h0 (λ w, Finite w) Finite_0 }
      { assume m hm IH X hX;
        refine ∨ₑ (lepoll_succ_disj X m hX hm) _ _
        { assume h; refine IH X h }
        { assume he;
          rewrite Finite_def;
          refine ∃ᵢ (succ m) (∧ᵢ (succ_in_omega m hm) he) } } };
  refine bspec omega (λ n2, `∀ (X : τ ι), lepoll X n2 ⇒ Finite X) n hall hn A hlep
end;

opaque symbol lesspoll_nat_is_Finite (A : τ ι) :
  π (lesspoll A omega) → π (Finite A) ≔
begin
  assume A hless;
  have hlt : π (lt (cardinal A) omega)
    { refine lesspoll_cardinal_lt A omega hless Ord_omega };
  have hAcA : π (eqpoll A (cardinal A))
    { refine eqpoll_sym (cardinal A) A (lesspoll_imp_eqpoll A omega hless Ord_omega) };
  rewrite Finite_def;
  refine ∃ᵢ (cardinal A) (∧ᵢ (ltD (cardinal A) omega hlt) hAcA)
end;

opaque symbol lepoll_Finite (Y X : τ ι) :
  π (lepoll Y X) → π (Finite X) → π (Finite Y) ≔
begin
  assume Y X hlep hF;
  have hF' : π (Bex omega (λ n, eqpoll X n))
    { refine ind_eq (eq_sym (Finite_def X)) (λ p, p) hF };
  refine ∃ₑ hF' _;
  assume n hn;
  refine lepoll_nat_imp_Finite Y n
    (lepoll_eq_trans Y X n hlep (∧ₑ₂ hn)) (∧ₑ₁ hn)
end;

// subset_Finite = subset_imp_lepoll [THEN lepoll_Finite] : ⟦A ⊆ B; Finite(B)⟧ ⟹ Finite(A)
opaque symbol subset_Finite (A B : τ ι) :
  π (A ⊆ B) → π (Finite B) → π (Finite A) ≔
begin
  assume A B hsub hF;
  refine lepoll_Finite A B (subset_imp_lepoll A B hsub) hF
end;

opaque symbol Finite_cons_iff (y x : τ ι) :
  π (Finite (cons y x) ⇔ Finite x) ≔
begin
  assume y x;
  apply ∧ᵢ
  { assume hF;
    refine subset_Finite x (cons y x) _ hF;
    assume z hz;
    refine consI2 z y x hz }
  { assume hF; refine Finite_cons x y hF }
end;

opaque symbol Finite_succ_iff (x : τ ι) :
  π (Finite (succ x) ⇔ Finite x) ≔
begin
  assume x;
  apply ∧ᵢ
  { assume hF;
    refine subset_Finite x (succ x) _ hF;
    assume z hz;
    refine succI2 z x hz }
  { assume hF; refine Finite_succ x hF }
end;

opaque symbol Finite_Int (A B : τ ι) :
  π (Finite A ∨ Finite B) → π (Finite (Int A B)) ≔
begin
  assume A B h;
  refine ∨ₑ h _ _
  { assume hA;
    refine subset_Finite (Int A B) A _ hA;
    assume z hz; refine IntD1 z A B hz }
  { assume hB;
    refine subset_Finite (Int A B) B _ hB;
    assume z hz; refine IntD2 z A B hz }
end;

// Finite_Diff = Diff_subset [THEN subset_Finite] : Finite(A) ⟹ Finite(A - B)
opaque symbol Finite_Diff (A B : τ ι) :
  π (Finite A) → π (Finite (Diff A B)) ≔
begin
  assume A B hA;
  refine subset_Finite (Diff A B) A _ hA;
  assume z hz; refine DiffD1 z A B hz
end;

opaque symbol nat_le_infinite_Ord (i : τ ι) :
  π (Ord i) → π (¬ (Finite i)) → π (le omega i) ≔
begin
  assume i hOi hnF;
  refine ∨ₑ (Ord_linear omega i Ord_omega hOi) _ _
  { assume h; refine leI omega i h hOi }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume he; refine le_eqI omega i he hOi }
    { assume hiw;
      refine ⊥ₑ (hnF _);
      rewrite Finite_def;
      refine ∃ᵢ i (∧ᵢ hiw (eqpoll_refl i)) } }
end;

opaque symbol Finite_imp_well_ord (A : τ ι) :
  π (Finite A) → π (`∃ (r : τ ι), well_ord A r) ≔
begin
  assume A hF;
  have hF' : π (Bex omega (λ n, eqpoll A n))
    { refine ind_eq (eq_sym (Finite_def A)) (λ p, p) hF };
  refine ∃ₑ hF' _;
  assume n hn;
  refine lepoll_well_ord A n (Memrel n)
    (eqpoll_imp_lepoll A n (∧ₑ₂ hn))
    (well_ord_Memrel n (nat_into_Ord n (∧ₑ₁ hn)))
end;

opaque symbol succ_lepoll_imp_not_empty (x y : τ ι) :
  π (lepoll (succ x) y) → π (y ≠ empty) ≔
begin
  assume x y hlep he;
  have h0 : π (lepoll (succ x) empty)
    { refine ind_eq (eq_sym he) (λ w, lepoll (succ x) w) hlep };
  refine succ_neq_0 x (lepoll_0_is_0 (succ x) h0)
end;

opaque symbol eqpoll_succ_imp_not_empty (x n : τ ι) :
  π (eqpoll x (succ n)) → π (x ≠ empty) ≔
begin
  assume x n he hx0;
  have h1 : π (eqpoll empty (succ n))
    { refine ind_eq (eq_sym hx0) (λ w, eqpoll w (succ n)) he };
  refine succ_neq_0 n (eqpoll_0_is_0 (succ n) (eqpoll_sym empty (succ n) h1))
end;

// Port-internal: Finite_Fin_lemma before [rule_format]
//   n ∈ nat ⟹ ∀A. (A≈n ∧ A ⊆ X) ⟶ A ∈ Fin(X)
opaque symbol Finite_Fin_lemma_all (n X : τ ι) :
  π (n ∈ omega) → π (`∀ (A : τ ι), (eqpoll A n ∧ A ⊆ X) ⇒ A ∈ Fin X) ≔
begin
  assume n X hn;
  have hall : π (Ball omega (λ n2, `∀ (A : τ ι), (eqpoll A n2 ∧ A ⊆ X) ⇒ A ∈ Fin X))
    { refine nat_induct (λ n2, `∀ (A : τ ι), (eqpoll A n2 ∧ A ⊆ X) ⇒ A ∈ Fin X) _ _
      { simplify rule off;
        assume A h;
        have h0 : π (A = empty) { refine eqpoll_0_is_0 A (∧ₑ₁ h) };
        refine ind_eq h0 (λ w, w ∈ Fin X) (Fin_0I X) }
      { assume m hm IH A h;
        have he : π (eqpoll A (succ m)) { refine ∧ₑ₁ h };
        have hsub : π (A ⊆ X) { refine ∧ₑ₂ h };
        have hne : π (A ≠ empty) { refine eqpoll_succ_imp_not_empty A m he };
        refine not_emptyE A (A ∈ Fin X) hne _;
        assume a ha;
        have hDe : π (eqpoll (Diff A (singleton a)) m)
          { refine Diff_sing_eqpoll a A m ha he };
        have hDsub : π (Diff A (singleton a) ⊆ X)
          { assume z hz; refine hsub z (DiffD1 z A (singleton a) hz) };
        have hDF : π (Diff A (singleton a) ∈ Fin X)
          { refine IH (Diff A (singleton a)) (∧ᵢ hDe hDsub) };
        have hcons : π (cons a (Diff A (singleton a)) ∈ Fin X)
          { refine Fin_consI X a (Diff A (singleton a)) (hsub a ha) hDF };
        have heq : π (cons a (Diff A (singleton a)) = A)
          { refine equality_iffI (cons a (Diff A (singleton a))) A _;
            assume z;
            apply ∧ᵢ
            { assume hz;
              refine ∨ₑ (∧ₑ₁ (cons_iff z a (Diff A (singleton a))) hz) _ _
              { assume he2; refine ind_eq he2 (λ w, w ∈ A) ha }
              { assume h2; refine DiffD1 z A (singleton a) h2 } }
            { assume hz;
              refine ∨ₑ (em (z = a)) _ _
              { assume he2; refine ind_eq he2 (λ w, w ∈ cons a (Diff A (singleton a))) (consI1 a (Diff A (singleton a))) }
              { assume hne2;
                refine consI2 z a (Diff A (singleton a)) (DiffI z A (singleton a) hz _);
                assume hzs;
                refine hne2 (∧ₑ₁ (singleton_iff z a) hzs) } } };
        refine ind_eq (eq_sym heq) (λ w, w ∈ Fin X) hcons } };
  refine bspec omega (λ n2, `∀ (A : τ ι), (eqpoll A n2 ∧ A ⊆ X) ⇒ A ∈ Fin X) n hall hn
end;

// Finite_Fin_lemma [rule_format]: ⟦n ∈ nat; A≈n ∧ A ⊆ X⟧ ⟹ A ∈ Fin(X)
opaque symbol Finite_Fin_lemma (n A X : τ ι) :
  π (n ∈ omega) → π (eqpoll A n ∧ A ⊆ X) → π (A ∈ Fin X) ≔
begin
  assume n A X hn h;
  refine Finite_Fin_lemma_all n X hn A h
end;

opaque symbol Finite_Fin (A X : τ ι) :
  π (Finite A) → π (A ⊆ X) → π (A ∈ Fin X) ≔
begin
  assume A X hF hsub;
  have hF' : π (Bex omega (λ n, eqpoll A n))
    { refine ind_eq (eq_sym (Finite_def A)) (λ p, p) hF };
  refine ∃ₑ hF' _;
  assume n hn;
  refine Finite_Fin_lemma_all n X (∧ₑ₁ hn) A (∧ᵢ (∧ₑ₂ hn) hsub)
end;

// Port-internal: Fin_lemma before [rule_format]
//   n ∈ nat ⟹ ∀A. A ≈ n ⟶ A ∈ Fin(A)
opaque symbol Fin_lemma_all (n : τ ι) :
  π (n ∈ omega) → π (`∀ (A : τ ι), eqpoll A n ⇒ A ∈ Fin A) ≔
begin
  assume n hn A he;
  refine Finite_Fin_lemma_all n A hn A (∧ᵢ he (subset_refl A))
end;

// Fin_lemma [rule_format]: ⟦n ∈ nat; A ≈ n⟧ ⟹ A ∈ Fin(A)
opaque symbol Fin_lemma (n A : τ ι) :
  π (n ∈ omega) → π (eqpoll A n) → π (A ∈ Fin A) ≔
begin
  assume n A hn he;
  refine Fin_lemma_all n hn A he
end;

opaque symbol Finite_into_Fin (A : τ ι) :
  π (Finite A) → π (A ∈ Fin A) ≔
begin
  assume A hF;
  refine Finite_Fin A A hF (subset_refl A)
end;

opaque symbol Fin_into_Finite (A U : τ ι) :
  π (A ∈ Fin U) → π (Finite A) ≔
begin
  assume A U hA;
  refine Fin_induct U A (λ w, Finite w) hA Finite_0 _;
  assume x y hx hy hnxy hFy;
  refine Finite_cons y x hFy
end;

opaque symbol Finite_Fin_iff (A : τ ι) :
  π (Finite A ⇔ A ∈ Fin A) ≔
begin
  assume A;
  apply ∧ᵢ
  { assume h; refine Finite_into_Fin A h }
  { assume h; refine Fin_into_Finite A A h }
end;

opaque symbol Finite_Un (A B : τ ι) :
  π (Finite A) → π (Finite B) → π (Finite (Un A B)) ≔
begin
  assume A B hA hB;
  have hAF : π (A ∈ Fin (Un A B))
    { refine Finite_Fin A (Un A B) hA _;
      assume z hz; refine UnI1 z A B hz };
  have hBF : π (B ∈ Fin (Un A B))
    { refine Finite_Fin B (Un A B) hB _;
      assume z hz; refine UnI2 z A B hz };
  refine Fin_into_Finite (Un A B) (Un A B) (Fin_UnI (Un A B) A B hAF hBF)
end;

opaque symbol Finite_Un_iff (A B : τ ι) :
  π (Finite (Un A B) ⇔ (Finite A ∧ Finite B)) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ _ _
    { refine subset_Finite A (Un A B) _ h;
      assume z hz; refine UnI1 z A B hz }
    { refine subset_Finite B (Un A B) _ h;
      assume z hz; refine UnI2 z A B hz } }
  { assume h; refine Finite_Un A B (∧ₑ₁ h) (∧ₑ₂ h) }
end;

opaque symbol Finite_Union (X : τ ι) :
  π (Ball X (λ y, Finite y)) → π (Finite X) → π (Finite (Union X)) ≔
begin
  assume X hall hFX;
  have hsub : π (X ⊆ Fin (Union X))
    { assume y hy;
      refine Finite_Fin y (Union X) (hall y hy) _;
      assume z hz;
      refine UnionI z y X hz hy };
  have hXF : π (X ∈ Fin (Fin (Union X)))
    { refine Finite_Fin X (Fin (Union X)) hFX hsub };
  refine Fin_into_Finite (Union X) (Union X) (Fin_UnionI (Union X) X hXF)
end;

// Induction principle for Finite(A)
opaque symbol Finite_induct (A : τ ι) (P : τ ι → Prop) :
  π (Finite A) → π (P empty) →
  (Π (x B : τ ι), π (Finite B) → π (x ∉ B) → π (P B) → π (P (cons x B))) →
  π (P A) ≔
begin
  assume A P hF h0 hstep;
  refine Fin_induct A A (λ w, P w) (Finite_into_Fin A hF) h0 _;
  assume x y hx hy hnxy hPy;
  refine hstep x y (Fin_into_Finite y A hy) hnxy hPy
end;

opaque symbol Diff_sing_Finite (A a : τ ι) :
  π (Finite (Diff A (singleton a))) → π (Finite A) ≔
begin
  assume A a hF;
  refine subset_Finite A (cons a (Diff A (singleton a))) _
    (Finite_cons (Diff A (singleton a)) a hF);
  assume z hz;
  refine ∨ₑ (em (z = a)) _ _
  { assume he; refine ind_eq he (λ w, w ∈ cons a (Diff A (singleton a))) (consI1 a (Diff A (singleton a))) }
  { assume hne;
    refine consI2 z a (Diff A (singleton a)) (DiffI z A (singleton a) hz _);
    assume hzs;
    refine hne (∧ₑ₁ (singleton_iff z a) hzs) }
end;

// Port-internal: Diff_Finite before [rule_format]
//   Finite(B) ⟹ Finite(A-B) ⟶ Finite(A)
opaque symbol Diff_Finite_imp (B A : τ ι) :
  π (Finite B) → π (Finite (Diff A B) ⇒ Finite A) ≔
begin
  assume B A hB hD;
  refine subset_Finite A (Un (Diff A B) B) _ (Finite_Un (Diff A B) B hD hB);
  assume z hz;
  refine ∨ₑ (em (z ∈ B)) _ _
  { assume h; refine UnI2 z (Diff A B) B h }
  { assume h; refine UnI1 z (Diff A B) B (DiffI z A B hz h) }
end;

// Diff_Finite [rule_format]: ⟦Finite(B); Finite(A-B)⟧ ⟹ Finite(A)
opaque symbol Diff_Finite (B A : τ ι) :
  π (Finite B) → π (Finite (Diff A B)) → π (Finite A) ≔
begin
  assume B A hB hD;
  refine Diff_Finite_imp B A hB hD
end;

opaque symbol Finite_RepFun (A : τ ι) (f : τ ι → τ ι) :
  π (Finite A) → π (Finite (RepFun A f)) ≔
begin
  assume A f hF;
  refine Finite_induct A (λ B, Finite (RepFun B f)) hF _ _
  { have h0 : π (RepFun empty f = empty)
      { refine equals0I (RepFun empty f) _;
        assume z hz;
        refine ∃ₑ (∧ₑ₁ (RepFun_iff z empty f) hz) _;
        assume x hx;
        refine emptyE x (∧ₑ₁ hx) };
    refine ind_eq h0 (λ w, Finite w) Finite_0 }
  { assume x B hFB hnxB hFR;
    have heq : π (RepFun (cons x B) f = cons (f x) (RepFun B f))
      { refine equality_iffI (RepFun (cons x B) f) (cons (f x) (RepFun B f)) _;
        assume z;
        apply ∧ᵢ
        { assume hz;
          refine ∃ₑ (∧ₑ₁ (RepFun_iff z (cons x B) f) hz) _;
          assume w hw;
          have hze : π (z = f w) { refine ∧ₑ₂ hw };
          refine ∨ₑ (∧ₑ₁ (cons_iff w x B) (∧ₑ₁ hw)) _ _
          { assume hwx;
            have hzfx : π (z = f x)
              { refine eq_trans hze (feq f hwx) };
            refine ind_eq hzfx (λ v, v ∈ cons (f x) (RepFun B f))
              (consI1 (f x) (RepFun B f)) }
          { assume hwB;
            refine consI2 z (f x) (RepFun B f) _;
            refine ∧ₑ₂ (RepFun_iff z B f) (∃ᵢ w (∧ᵢ hwB hze)) } }
        { assume hz;
          refine ∨ₑ (∧ₑ₁ (cons_iff z (f x) (RepFun B f)) hz) _ _
          { assume hze;
            refine ∧ₑ₂ (RepFun_iff z (cons x B) f)
              (∃ᵢ x (∧ᵢ (consI1 x B) hze)) }
          { assume hzR;
            refine ∃ₑ (∧ₑ₁ (RepFun_iff z B f) hzR) _;
            assume w hw;
            refine ∧ₑ₂ (RepFun_iff z (cons x B) f)
              (∃ᵢ w (∧ᵢ (consI2 w x B (∧ₑ₁ hw)) (∧ₑ₂ hw))) } } };
    refine ind_eq heq (λ w, Finite w) (Finite_cons (RepFun B f) (f x) hFR) }
end;

// Port-internal: Finite_RepFun_iff_lemma before [rule_format]
//   ⟦Finite(x); ⋀x y. f(x)=f(y) ⟹ x=y⟧ ⟹ ∀A. x = RepFun(A,f) ⟶ Finite(A)
opaque symbol Finite_RepFun_iff_lemma_all (x : τ ι) (f : τ ι → τ ι) :
  π (Finite x) → (Π (u v : τ ι), π (f u = f v) → π (u = v)) →
  π (`∀ (A : τ ι), (x = RepFun A f) ⇒ Finite A) ≔
begin
  assume x f hF hinj A heq;
  have hFR : π (Finite (RepFun A f))
    { refine ind_eq (eq_sym heq) (λ w, Finite w) hF };
  refine lepoll_Finite A (RepFun A f) _ hFR;
  rewrite lepoll_def;
  refine ∃ᵢ (Lambda A (λ a, f a)) _;
  refine lam_injective A (RepFun A f) (λ a, f a) (λ y, The (λ u, y = f u)) _ _
  { assume a ha;
    refine ∧ₑ₂ (RepFun_iff (f a) A f) (∃ᵢ a (∧ᵢ ha (eq_refl (f a)))) }
  { assume a ha;
    refine the_equality (λ u, f a = f u) a (eq_refl (f a)) _;
    assume z hz;
    refine eq_sym (hinj a z hz) }
end;

// Finite_RepFun_iff_lemma [rule_format]:
//   ⟦Finite(x); ⋀x y. f(x)=f(y) ⟹ x=y; x = RepFun(A,f)⟧ ⟹ Finite(A)
opaque symbol Finite_RepFun_iff_lemma (x : τ ι) (f : τ ι → τ ι) (A : τ ι) :
  π (Finite x) → (Π (u v : τ ι), π (f u = f v) → π (u = v)) →
  π (x = RepFun A f) → π (Finite A) ≔
begin
  assume x f A hF hinj heq;
  refine Finite_RepFun_iff_lemma_all x f hF hinj A heq
end;

opaque symbol Finite_RepFun_iff (f : τ ι → τ ι) (A : τ ι) :
  π (`∀ (u : τ ι), `∀ (v : τ ι), (f u = f v) ⇒ (u = v)) →
  π (Finite (RepFun A f) ⇔ Finite A) ≔
begin
  assume f A hinj;
  apply ∧ᵢ
  { assume h;
    refine Finite_RepFun_iff_lemma_all (RepFun A f) f h _ A (eq_refl (RepFun A f));
    assume u v huv;
    refine hinj u v huv }
  { assume h; refine Finite_RepFun A f h }
end;

opaque symbol Finite_Pow (A : τ ι) :
  π (Finite A) → π (Finite (Pow A)) ≔
begin
  assume A hF;
  refine Finite_induct A (λ B, Finite (Pow B)) hF _ _
  { have h0 : π (Pow empty = singleton empty)
      { refine equality_iffI (Pow empty) (singleton empty) _;
        assume z;
        apply ∧ᵢ
        { assume hz;
          refine ∧ₑ₂ (singleton_iff z empty)
            (subset_empty z (PowD z empty hz)) }
        { assume hz;
          have hze : π (z = empty) { refine ∧ₑ₁ (singleton_iff z empty) hz };
          refine PowI z empty _;
          assume w hw;
          refine ind_eq (eq_sym hze) (λ v, w ∈ v) hw } };
    refine ind_eq h0 (λ w, Finite w)
      (Finite_cons empty empty Finite_0) }
  { assume x B hFB hnxB hFP;
    have heq : π (Pow (cons x B) = Un (Pow B) (RepFun (Pow B) (λ y, cons x y)))
      { refine equality_iffI (Pow (cons x B)) (Un (Pow B) (RepFun (Pow B) (λ y, cons x y))) _;
        assume z;
        apply ∧ᵢ
        { assume hz;
          have hzsub : π (z ⊆ cons x B) { refine PowD z (cons x B) hz };
          refine ∨ₑ (em (x ∈ z)) _ _
          { assume hxz;
            refine UnI2 z (Pow B) (RepFun (Pow B) (λ y, cons x y)) _;
            have hDsub : π (Diff z (singleton x) ⊆ B)
              { assume w hw;
                have hwz : π (w ∈ z) { refine DiffD1 w z (singleton x) hw };
                refine ∨ₑ (∧ₑ₁ (cons_iff w x B) (hzsub w hwz)) _ _
                { assume he;
                  refine ⊥ₑ (DiffD2 w z (singleton x) hw
                    (∧ₑ₂ (singleton_iff w x) he)) }
                { assume h; refine h } };
            have hzeq : π (z = cons x (Diff z (singleton x)))
              { refine equality_iffI z (cons x (Diff z (singleton x))) _;
                assume w;
                apply ∧ᵢ
                { assume hw;
                  refine ∨ₑ (em (w = x)) _ _
                  { assume he;
                    refine ind_eq he (λ v, v ∈ cons x (Diff z (singleton x)))
                      (consI1 x (Diff z (singleton x))) }
                  { assume hne;
                    refine consI2 w x (Diff z (singleton x))
                      (DiffI w z (singleton x) hw _);
                    assume hws;
                    refine hne (∧ₑ₁ (singleton_iff w x) hws) } }
                { assume hw;
                  refine ∨ₑ (∧ₑ₁ (cons_iff w x (Diff z (singleton x))) hw) _ _
                  { assume he; refine ind_eq he (λ v, v ∈ z) hxz }
                  { assume h; refine DiffD1 w z (singleton x) h } } };
            refine ∧ₑ₂ (RepFun_iff z (Pow B) (λ y, cons x y))
              (∃ᵢ (Diff z (singleton x))
                (∧ᵢ (PowI (Diff z (singleton x)) B hDsub) hzeq)) }
          { assume hnxz;
            refine UnI1 z (Pow B) (RepFun (Pow B) (λ y, cons x y)) _;
            refine PowI z B _;
            assume w hw;
            refine ∨ₑ (∧ₑ₁ (cons_iff w x B) (hzsub w hw)) _ _
            { assume he;
              refine ⊥ₑ (hnxz (ind_eq (eq_sym he) (λ v, v ∈ z) hw)) }
            { assume h; refine h } } }
        { assume hz;
          refine ∨ₑ (UnE z (Pow B) (RepFun (Pow B) (λ y, cons x y)) hz) _ _
          { assume hzB;
            refine PowI z (cons x B) _;
            assume w hw;
            refine consI2 w x B (PowD z B hzB w hw) }
          { assume hzR;
            refine ∃ₑ (∧ₑ₁ (RepFun_iff z (Pow B) (λ y, cons x y)) hzR) _;
            assume y hy;
            have hze : π (z = cons x y) { refine ∧ₑ₂ hy };
            refine PowI z (cons x B) _;
            assume w hw;
            have hw2 : π (w ∈ cons x y) { refine ind_eq (eq_sym hze) (λ v, w ∈ v) hw };
            refine ∨ₑ (∧ₑ₁ (cons_iff w x y) hw2) _ _
            { assume he; refine ind_eq he (λ v, v ∈ cons x B) (consI1 x B) }
            { assume h;
              refine consI2 w x B (PowD y B (∧ₑ₁ hy) w h) } } } };
    refine ind_eq heq (λ w, Finite w)
      (Finite_Un (Pow B) (RepFun (Pow B) (λ y, cons x y)) hFP
        (Finite_RepFun (Pow B) (λ y, cons x y) hFP)) }
end;

opaque symbol Finite_Pow_imp_Finite (A : τ ι) :
  π (Finite (Pow A)) → π (Finite A) ≔
begin
  assume A hF;
  refine lepoll_Finite A (Pow A) _ hF;
  rewrite lepoll_def;
  refine ∃ᵢ (Lambda A (λ x, singleton x)) _;
  refine lam_injective A (Pow A) (λ x, singleton x) (λ y, The (λ w, y = singleton w)) _ _
  { assume x hx;
    refine PowI (singleton x) A _;
    assume z hz;
    refine ind_eq (∧ₑ₁ (singleton_iff z x) hz) (λ w, w ∈ A) hx }
  { assume x hx;
    refine the_equality (λ w, singleton x = singleton w) x (eq_refl (singleton x)) _;
    assume z hz;
    refine eq_sym (singleton_inject x z hz) }
end;

opaque symbol Finite_Pow_iff (A : τ ι) :
  π (Finite (Pow A) ⇔ Finite A) ≔
begin
  assume A;
  apply ∧ᵢ
  { assume h; refine Finite_Pow_imp_Finite A h }
  { assume h; refine Finite_Pow A h }
end;

opaque symbol Finite_cardinal_iff (i : τ ι) :
  π (Ord i) → π (Finite (cardinal i) ⇔ Finite i) ≔
begin
  assume i hOi;
  refine eqpoll_imp_Finite_iff (cardinal i) i (Ord_cardinal_eqpoll i hOi)
end;

opaque symbol nat_wf_on_converse_Memrel (n : τ ι) :
  π (n ∈ omega) → π (wf n (converse (Memrel n))) ≔
begin
  assume n hn;
  // maximal-element form: every nonempty Z ⊆ n has an element in no other
  // member of Z. Induct on n.
  have hall : π (Ball omega (λ m, `∀ (Z : τ ι), Z ⊆ m ⇒ Z ≠ empty ⇒
      Bex Z (λ x0, Ball Z (λ y, x0 ∉ y))))
    { refine nat_induct (λ m, `∀ (Z : τ ι), Z ⊆ m ⇒ Z ≠ empty ⇒
        Bex Z (λ x0, Ball Z (λ y, x0 ∉ y))) _ _
      { simplify rule off;
        assume Z hZsub hZne;
        refine ⊥ₑ (hZne (equals0I Z (λ z hz, emptyE z (hZsub z hz)))) }
      { assume m hm IH Z hZsub hZne;
        refine ∨ₑ (em (m ∈ Z)) _ _
        { assume hmZ;
          refine ∃ᵢ m (∧ᵢ hmZ _);
          assume y hyZ hmy;
          have hysm : π (y ∈ succ m) { refine hZsub y hyZ };
          refine ∨ₑ (∧ₑ₁ (succ_iff y m) hysm) _ _
          { assume he;
            refine mem_irrefl m (ind_eq (eq_sym he) (λ w, m ∈ w) hmy) }
          { assume hym;
            refine mem_asym m y hmy hym } }
        { assume hnmZ;
          have hZm : π (Z ⊆ m)
            { assume z hz;
              have hzs : π (z ∈ succ m) { refine hZsub z hz };
              refine ∨ₑ (∧ₑ₁ (succ_iff z m) hzs) _ _
              { assume he;
                refine ⊥ₑ (hnmZ (ind_eq (eq_sym he) (λ w, w ∈ Z) hz)) }
              { assume h; refine h } };
          refine IH Z hZm hZne } } };
  rewrite wf_def;
  assume Z hZsub hZne;
  refine ∃ₑ (bspec omega (λ m, `∀ (Z2 : τ ι), Z2 ⊆ m ⇒ Z2 ≠ empty ⇒
      Bex Z2 (λ x0, Ball Z2 (λ y, x0 ∉ y))) n hall hn Z hZsub hZne) _;
  assume x0 hx0;
  refine ∃ᵢ x0 (∧ᵢ (∧ₑ₁ hx0) _);
  assume y hyZ hconv;
  have hmem : π (Pair x0 y ∈ Memrel n)
    { refine converseD y x0 (Memrel n) hconv };
  have hx0y : π (x0 ∈ y)
    { refine ∧ₑ₂ (∧ₑ₂ (MemrelE x0 y n hmem)) };
  refine (∧ₑ₂ hx0) y hyZ hx0y
end;

opaque symbol nat_well_ord_converse_Memrel (n : τ ι) :
  π (n ∈ omega) → π (well_ord n (converse (Memrel n))) ≔
begin
  assume n hn;
  refine well_ordI n (converse (Memrel n)) (nat_wf_on_converse_Memrel n hn) _;
  refine linear_converse n (Memrel n)
    (well_ord_is_linear n (Memrel n) (well_ord_Memrel n (nat_into_Ord n hn)))
end;

// Local helper: an order-isomorphism is also one of the converse orders.
private opaque symbol ord_iso_converse_iso (f A r B s : τ ι) :
  π (f ∈ ord_iso A r B s) → π (f ∈ ord_iso A (converse r) B (converse s)) ≔
begin
  assume f A r B s hf;
  have hbij : π (f ∈ bij A B) { refine ord_iso_is_bij f A r B s hf };
  have hcond : π (Ball A (λ x, Ball A (λ y,
      (Pair x y ∈ r) ⇔ (Pair (fapply f x) (fapply f y) ∈ s))))
    { refine ord_iso_memD f A r B s hf };
  refine ord_isoI f A (converse r) B (converse s) hbij _;
  assume x hx y hy;
  apply ∧ᵢ
  { assume hc;
    have hyx : π (Pair y x ∈ r) { refine converseD x y r hc };
    have hs : π (Pair (fapply f y) (fapply f x) ∈ s)
      { refine ∧ₑ₁ (hcond y hy x hx) hyx };
    refine converseI (fapply f y) (fapply f x) s hs }
  { assume hc;
    have hyx : π (Pair (fapply f y) (fapply f x) ∈ s)
      { refine converseD (fapply f x) (fapply f y) s hc };
    have hr : π (Pair y x ∈ r) { refine ∧ₑ₂ (hcond y hy x hx) hyx };
    refine converseI y x r hr }
end;

opaque symbol well_ord_converse (A r : τ ι) :
  π (well_ord A r) →
  π (well_ord (ordertype A r) (converse (Memrel (ordertype A r)))) →
  π (well_ord A (converse r)) ≔
begin
  assume A r hwo hwoc;
  have hiso : π (ordermap A r ∈ ord_iso A r (ordertype A r) (Memrel (ordertype A r)))
    { refine ordertype_ord_iso A r hwo };
  have hiso2 : π (ordermap A r
      ∈ ord_iso A (converse r) (ordertype A r) (converse (Memrel (ordertype A r))))
    { refine ord_iso_converse_iso (ordermap A r) A r (ordertype A r)
        (Memrel (ordertype A r)) hiso };
  refine well_ord_ord_iso A (converse r) (ordertype A r)
    (converse (Memrel (ordertype A r))) (ordermap A r) hwoc hiso2
end;

opaque symbol ordertype_eq_n (A r n : τ ι) :
  π (well_ord A r) → π (eqpoll A n) → π (n ∈ omega) →
  π (ordertype A r = n) ≔
begin
  assume A r n hwo he hn;
  have hbij : π (ordermap A r ∈ bij A (ordertype A r))
    { refine ordermap_bij A r hwo };
  have h1 : π (eqpoll (ordertype A r) A)
    { rewrite eqpoll_def;
      refine ∃ᵢ (converse (ordermap A r))
        (bij_converse_bij (ordermap A r) A (ordertype A r) hbij) };
  have h2 : π (eqpoll (ordertype A r) n)
    { refine eqpoll_trans (ordertype A r) A n h1 he };
  refine ∧ₑ₁ (Ord_nat_eqpoll_iff (ordertype A r) n (Ord_ordertype A r hwo) hn) h2
end;

opaque symbol Finite_well_ord_converse (A r : τ ι) :
  π (Finite A) → π (well_ord A r) → π (well_ord A (converse r)) ≔
begin
  assume A r hF hwo;
  have hF' : π (Bex omega (λ n, eqpoll A n))
    { refine ind_eq (eq_sym (Finite_def A)) (λ p, p) hF };
  refine ∃ₑ hF' _;
  assume n hn;
  have hot : π (ordertype A r = n)
    { refine ordertype_eq_n A r n hwo (∧ₑ₂ hn) (∧ₑ₁ hn) };
  have hwocn : π (well_ord n (converse (Memrel n)))
    { refine nat_well_ord_converse_Memrel n (∧ₑ₁ hn) };
  have hwoc : π (well_ord (ordertype A r) (converse (Memrel (ordertype A r))))
    { refine ind_eq hot
        (λ w, well_ord w (converse (Memrel w))) hwocn };
  refine well_ord_converse A r hwo hwoc
end;

opaque symbol nat_into_Finite (n : τ ι) :
  π (n ∈ omega) → π (Finite n) ≔
begin
  assume n hn;
  rewrite Finite_def;
  refine ∃ᵢ n (∧ᵢ hn (eqpoll_refl n))
end;

opaque symbol nat_not_Finite :
  π (¬ (Finite omega)) ≔
begin
  assume hF;
  have hF' : π (Bex omega (λ n, eqpoll omega n))
    { refine ind_eq (eq_sym (Finite_def omega)) (λ p, p) hF };
  refine ∃ₑ hF' _;
  assume n hn;
  refine lt_not_lepoll n omega (ltI n omega (∧ₑ₁ hn) Ord_omega) (∧ₑ₁ hn)
    (eqpoll_imp_lepoll omega n (∧ₑ₂ hn))
end;
