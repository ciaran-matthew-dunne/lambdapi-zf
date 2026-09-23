// Fixedpt: Least and Greatest Fixed Points; the Knaster-Tarski Theorem
//
// Isabelle source: Fixedpt.thy
// Defines: bnd_mono, lfp, gfp
// Proves: the whole of Fixedpt.thy, in its order — monotone-operator rules,
// Knaster-Tarski via lfp (lfp_unfold) and via gfp (gfp_unfold), lfp
// induction (induct), gfp coinduction (weak_coinduct, coinduct), and the
// monotonicity/congruence rules for lfp and gfp.
//
// Isabelle's definitional premises `A ≡ lfp(D,h)` (the def_* lemmas used by
// the (co)inductive package) are ported as object-level equations
// `π (A = lfp D h)`.

require open ZF.ZF_Base ZF.upair ZF.equalities;

// ===========================================================================
// Bounded monotone operators
// ===========================================================================

// bnd_mono(D, h) ≡ h(D) ⊆ D ∧ ∀W X. W ⊆ X → X ⊆ D → h(W) ⊆ h(X)
constant symbol bnd_mono (D : τ ι) (h : τ ι → τ ι) : Prop;
constant symbol bnd_mono_def (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h =
     (h D ⊆ D ∧ (`∀ (W : τ ι), `∀ (X : τ ι), W ⊆ X ⇒ X ⊆ D ⇒ h W ⊆ h X)));

// ===========================================================================
// Least fixed point: lfp(D,h) = ⋂{X ∈ Pow(D) | h(X) ⊆ X}
// ===========================================================================

constant symbol lfp (D : τ ι) (h : τ ι → τ ι) : τ ι;
constant symbol lfp_def (D : τ ι) (h : τ ι → τ ι) :
  π (lfp D h = Inter (Collect (Pow D) (λ X, h X ⊆ X)));

// ===========================================================================
// Greatest fixed point: gfp(D,h) = ⋃{X ∈ Pow(D) | X ⊆ h(X)}
// ===========================================================================

constant symbol gfp (D : τ ι) (h : τ ι → τ ι) : τ ι;
constant symbol gfp_def (D : τ ι) (h : τ ι → τ ι) :
  π (gfp D h = Union (Collect (Pow D) (λ X, X ⊆ h X)));

// port-internal: introduction rule for ⋂ (ZF_Base.thy's InterI, stated with a
// member witness instead of C ≠ 0; not available upstream)
private opaque symbol InterI_h (x c C : τ ι) :
  π (c ∈ C) → (Π (y : τ ι), π (y ∈ C) → π (x ∈ y)) → π (x ∈ Inter C) ≔
begin
  assume x c C hc hall;
  rewrite Inter_def;
  refine CollectI x (Union C) (λ z, Ball C (λ y, z ∈ y))
    (UnionI x c C (hall c hc) hc) _;
  assume y hy;
  refine hall y hy
end;

// ===========================================================================
// Monotone operators
// ===========================================================================

// bnd_monoI_sub (port helper): bnd_monoI with the monotonicity premise
// stated without the (derivable) `W ⊆ D`; Isabelle's bnd_monoI follows.
opaque symbol bnd_monoI_sub (D : τ ι) (h : τ ι → τ ι) :
  π (h D ⊆ D) →
  (Π (W X : τ ι), π (W ⊆ X) → π (X ⊆ D) → π (h W ⊆ h X)) →
  π (bnd_mono D h) ≔
begin
  assume D h h1 h2;
  rewrite bnd_mono_def;
  refine ∧ᵢ h1 _;
  assume W X hWX hXD;
  refine h2 W X hWX hXD
end;

// bnd_monoI: ⟦h(D) ⊆ D; ⋀W X. ⟦W ⊆ D; X ⊆ D; W ⊆ X⟧ ⟹ h(W) ⊆ h(X)⟧ ⟹ bnd_mono(D,h)
opaque symbol bnd_monoI (D : τ ι) (h : τ ι → τ ι) :
  π (h D ⊆ D) →
  (Π (W X : τ ι), π (W ⊆ D) → π (X ⊆ D) → π (W ⊆ X) → π (h W ⊆ h X)) →
  π (bnd_mono D h) ≔
begin
  assume D h h1 h2;
  refine bnd_monoI_sub D h h1 _;
  assume W X hWX hXD;
  refine h2 W X (subset_trans W X D hWX hXD) hXD hWX
end;


// bnd_mono(D,h) ⟹ h(D) ⊆ D
opaque symbol bnd_monoD1 (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (h D ⊆ D) ≔
begin
  assume D h hm;
  refine ∧ₑ₁ (ind_eq (eq_sym (bnd_mono_def D h)) (λ p, p) hm)
end;

// ⟦bnd_mono(D,h); W<=X; X<=D⟧ ⟹ h(W) ⊆ h(X)
opaque symbol bnd_monoD2 (D W X : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (W ⊆ X) → π (X ⊆ D) → π (h W ⊆ h X) ≔
begin
  assume D W X h hm hWX hXD;
  refine ∧ₑ₂ (ind_eq (eq_sym (bnd_mono_def D h)) (λ p, p) hm) W X hWX hXD
end;

// ⟦bnd_mono(D,h); X<=D⟧ ⟹ h(X) ⊆ D
opaque symbol bnd_mono_subset (D X : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (X ⊆ D) → π (h X ⊆ D) ≔
begin
  assume D X h hm hXD;
  refine subset_trans (h X) (h D) D
    (bnd_monoD2 D X D h hm hXD (subset_refl D)) (bnd_monoD1 D h hm)
end;

// ⟦bnd_mono(D,h); A ⊆ D; B ⊆ D⟧ ⟹ h(A) ∪ h(B) ⊆ h(A ∪ B)
opaque symbol bnd_mono_Un (D A B : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (A ⊆ D) → π (B ⊆ D) → π (Un (h A) (h B) ⊆ h (Un A B)) ≔
begin
  assume D A B h hm hA hB;
  have hUD : π (Un A B ⊆ D) { refine Un_least A B D hA hB };
  refine Un_least (h A) (h B) (h (Un A B))
    (bnd_monoD2 D A (Un A B) h hm (Un_upper1 A B) hUD)
    (bnd_monoD2 D B (Un A B) h hm (Un_upper2 A B) hUD)
end;

// ⟦bnd_mono(D,h); ∀i∈I. A(i) ⊆ D⟧ ⟹ (⋃i∈I. h(A(i))) ⊆ h((⋃i∈I. A(i)))
opaque symbol bnd_mono_UN (D I : τ ι) (h : τ ι → τ ι) (A : τ ι → τ ι) :
  π (bnd_mono D h) → π (Ball I (λ i, A i ⊆ D)) →
  π (Union (RepFun I (λ i, h (A i))) ⊆ h (Union (RepFun I A))) ≔
begin
  assume D I h A hm hA;
  // each A(i) lies below ⋃i∈I. A(i), which lies below D
  have hAU : Π (i : τ ι), π (i ∈ I) → π (A i ⊆ Union (RepFun I A))
    { assume i hi w hw;
      refine UnionI w (A i) (RepFun I A) hw (RepFunI i I A hi) };
  have hUD : π (Union (RepFun I A) ⊆ D)
    { assume z hz;
      refine ∃ₑ (UnionE_bex z (RepFun I A) hz) _;
      assume S hS;
      refine ∃ₑ (∧ₑ₁ (RepFun_iff S I A) (∧ₑ₁ hS)) _;
      assume i hi;
      have hzS : π (z ∈ S) { refine ∧ₑ₂ hS };
      have hzA : π (z ∈ A i) { rewrite left (∧ₑ₂ hi); refine hzS };
      refine hA i (∧ₑ₁ hi) z hzA };
  assume z hz;
  refine ∃ₑ (UnionE_bex z (RepFun I (λ i, h (A i))) hz) _;
  assume S hS;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff S I (λ i, h (A i))) (∧ₑ₁ hS)) _;
  assume i hi;
  have hzS : π (z ∈ S) { refine ∧ₑ₂ hS };
  have hzh : π (z ∈ h (A i)) { rewrite left (∧ₑ₂ hi); refine hzS };
  refine bnd_monoD2 D (A i) (Union (RepFun I A)) h hm (hAU i (∧ₑ₁ hi)) hUD z hzh
end;

// ⟦bnd_mono(D,h); A ⊆ D; B ⊆ D⟧ ⟹ h(A ∩ B) ⊆ h(A) ∩ h(B)
opaque symbol bnd_mono_Int (D A B : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (A ⊆ D) → π (B ⊆ D) → π (h (Int A B) ⊆ Int (h A) (h B)) ≔
begin
  assume D A B h hm hA hB;
  refine Int_greatest (h A) (h B) (h (Int A B))
    (bnd_monoD2 D (Int A B) A h hm (Int_lower1 A B) hA)
    (bnd_monoD2 D (Int A B) B h hm (Int_lower2 A B) hB)
end;

// ===========================================================================
// Proof of Knaster-Tarski Theorem using lfp
// ===========================================================================

// lfp is contained in each pre-fixedpoint:
// ⟦h(A) ⊆ A; A<=D⟧ ⟹ lfp(D,h) ⊆ A
opaque symbol lfp_lowerbound (D A : τ ι) (h : τ ι → τ ι) :
  π (h A ⊆ A) → π (A ⊆ D) → π (lfp D h ⊆ A) ≔
begin
  assume D A h hhA hAD;
  rewrite lfp_def;
  rewrite Inter_def;
  assume x hx;
  have hball : π (Ball (Collect (Pow D) (λ X, h X ⊆ X)) (λ Y, x ∈ Y))
    { refine CollectD2 x (Union (Collect (Pow D) (λ X, h X ⊆ X)))
        (λ z, Ball (Collect (Pow D) (λ X, h X ⊆ X)) (λ Y, z ∈ Y)) hx };
  have hAin : π (A ∈ Collect (Pow D) (λ X, h X ⊆ X))
    { refine CollectI A (Pow D) (λ X, h X ⊆ X) (PowI A D hAD) hhA };
  refine hball A hAin
end;

// lfp(D,h) ⊆ D. Faithful to Isabelle lfp_subset: NO bnd_mono premise — unfolding
// Inter/Union shows any x ∈ lfp lies in some X ∈ Pow(D) (so X ⊆ D), hence x ∈ D.
opaque symbol lfp_subset (D : τ ι) (h : τ ι → τ ι) :
  π (lfp D h ⊆ D) ≔
begin
  assume D h;
  rewrite lfp_def;
  rewrite Inter_def;
  assume x hx;
  // lfp D h = Inter (Coll); x ∈ Inter (Coll) → x ∈ Union (Coll), where
  // Coll = Collect (Pow D) (λ X, h X ⊆ X)   and   Inter A = Collect (Union A) (…)
  have hxU : π (x ∈ Union (Collect (Pow D) (λ X, h X ⊆ X)))
    { refine CollectD1 x (Union (Collect (Pow D) (λ X, h X ⊆ X)))
        (λ z, Ball (Collect (Pow D) (λ X, h X ⊆ X)) (λ Y, z ∈ Y)) hx };
  have hbex : π (Bex (Collect (Pow D) (λ X, h X ⊆ X)) (λ Y, x ∈ Y))
    { refine UnionE_bex x (Collect (Pow D) (λ X, h X ⊆ X)) hxU };
  refine ∃ₑ hbex _;
  assume Y hY;
  have hYin : π (Y ∈ Collect (Pow D) (λ X, h X ⊆ X)) { refine ∧ₑ₁ hY };
  have hxY : π (x ∈ Y) { refine ∧ₑ₂ hY };
  have hYD : π (Y ⊆ D) { refine PowD Y D (CollectD1 Y (Pow D) (λ X, h X ⊆ X) hYin) };
  refine hYD x hxY
end;

// A ≡ lfp(D,h) ⟹ A ⊆ D   (used in the datatype package)
opaque symbol def_lfp_subset (A D : τ ι) (h : τ ι → τ ι) :
  π (A = lfp D h) → π (A ⊆ D) ≔
begin
  assume A D h hA;
  rewrite hA;
  refine lfp_subset D h
end;

// ⟦h(D) ⊆ D; ⋀X. ⟦h(X) ⊆ X; X<=D⟧ ⟹ A<=X⟧ ⟹ A ⊆ lfp(D,h)
opaque symbol lfp_greatest (D A : τ ι) (h : τ ι → τ ι) :
  π (h D ⊆ D) →
  (Π (X : τ ι), π (h X ⊆ X) → π (X ⊆ D) → π (A ⊆ X)) →
  π (A ⊆ lfp D h) ≔
begin
  assume D A h hD hstep;
  rewrite lfp_def;
  assume x hx;
  refine InterI_h x D (Collect (Pow D) (λ X, h X ⊆ X)) _ _
  { refine CollectI D (Pow D) (λ X, h X ⊆ X) (PowI D D (subset_refl D)) hD }
  { assume Y hY;
    refine hstep Y (CollectD2 Y (Pow D) (λ X, h X ⊆ X) hY)
      (PowD Y D (CollectD1 Y (Pow D) (λ X, h X ⊆ X) hY)) x hx }
end;

// ⟦bnd_mono(D,h); h(A)<=A; A<=D⟧ ⟹ h(lfp(D,h)) ⊆ A
opaque symbol lfp_lemma1 (D A : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (h A ⊆ A) → π (A ⊆ D) → π (h (lfp D h) ⊆ A) ≔
begin
  assume D A h hm hhA hAD;
  refine subset_trans (h (lfp D h)) (h A) A
    (bnd_monoD2 D (lfp D h) A h hm (lfp_lowerbound D A h hhA hAD) hAD) hhA
end;

// bnd_mono(D,h) ⟹ h(lfp(D,h)) ⊆ lfp(D,h)
opaque symbol lfp_lemma2 (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (h (lfp D h) ⊆ lfp D h) ≔
begin
  assume D h hm;
  refine lfp_greatest D (h (lfp D h)) h (bnd_monoD1 D h hm) _;
  assume X hX hXD;
  refine lfp_lemma1 D X h hm hX hXD
end;

// bnd_mono(D,h) ⟹ lfp(D,h) ⊆ h(lfp(D,h))
opaque symbol lfp_lemma3 (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (lfp D h ⊆ h (lfp D h)) ≔
begin
  assume D h hm;
  refine lfp_lowerbound D (h (lfp D h)) h
    (bnd_monoD2 D (h (lfp D h)) (lfp D h) h hm (lfp_lemma2 D h hm) (lfp_subset D h))
    (bnd_mono_subset D (lfp D h) h hm (lfp_subset D h))
end;

// Knaster-Tarski: bnd_mono(D,h) ⟹ lfp(D,h) = h(lfp(D,h))
opaque symbol lfp_unfold (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (lfp D h = h (lfp D h)) ≔
begin
  assume D h hm;
  refine subset_antisym (lfp D h) (h (lfp D h)) (lfp_lemma3 D h hm) (lfp_lemma2 D h hm)
end;

// Definition form, to control unfolding: ⟦A≡lfp(D,h); bnd_mono(D,h)⟧ ⟹ A = h(A)
opaque symbol def_lfp_unfold (A D : τ ι) (h : τ ι → τ ι) :
  π (A = lfp D h) → π (bnd_mono D h) → π (A = h A) ≔
begin
  assume A D h hA hm;
  rewrite hA;
  refine lfp_unfold D h hm
end;

// ===========================================================================
// General Induction Rule for Least Fixedpoints
// ===========================================================================

// ⟦bnd_mono(D,h); ⋀x. x ∈ h(Collect(lfp(D,h),P)) ⟹ P(x)⟧
//   ⟹ h(Collect(lfp(D,h),P)) ⊆ Collect(lfp(D,h),P)
opaque symbol Collect_is_pre_fixedpt (D : τ ι) (h : τ ι → τ ι) (P : τ ι → Prop) :
  π (bnd_mono D h) →
  (Π (x : τ ι), π (x ∈ h (Collect (lfp D h) P)) → π (P x)) →
  π (h (Collect (lfp D h) P) ⊆ Collect (lfp D h) P) ≔
begin
  assume D h P hm hstep x hx;
  have hsub : π (h (Collect (lfp D h) P) ⊆ h (lfp D h))
    { refine bnd_monoD2 D (Collect (lfp D h) P) (lfp D h) h hm
        (Collect_subset (lfp D h) P) (lfp_subset D h) };
  refine CollectI x (lfp D h) P (lfp_lemma2 D h hm x (hsub x hx)) (hstep x hx)
end;

// induct (Fixedpt.thy): the induction principle for lfp
//   ⟦bnd_mono(D,h); a ∈ lfp(D,h); ⋀x. x ∈ h(Collect(lfp(D,h),P)) ⟹ P(x)⟧ ⟹ P(a)
opaque symbol induct (D : τ ι) (h : τ ι → τ ι) (b : τ ι) (P : τ ι → Prop) :
  π (bnd_mono D h) →
  π (b ∈ lfp D h) →
  (Π (x : τ ι), π (x ∈ h (Collect (lfp D h) P)) → π (P x)) →
  π (P b) ≔
begin
  assume D h b P hm hb hstep;
  have hCD : π (Collect (lfp D h) P ⊆ D)
    { refine subset_trans (Collect (lfp D h) P) (lfp D h) D
        (Collect_subset (lfp D h) P) (lfp_subset D h) };
  have hlow : π (lfp D h ⊆ Collect (lfp D h) P)
    { refine lfp_lowerbound D (Collect (lfp D h) P) h
        (Collect_is_pre_fixedpt D h P hm hstep) hCD };
  refine CollectD2 b (lfp D h) P (hlow b hb)
end;

// Definition form, to control unfolding:
//   ⟦A ≡ lfp(D,h); bnd_mono(D,h); a:A; ⋀x. x ∈ h(Collect(A,P)) ⟹ P(x)⟧ ⟹ P(a)
opaque symbol def_induct (A D a : τ ι) (h : τ ι → τ ι) (P : τ ι → Prop) :
  π (A = lfp D h) →
  π (bnd_mono D h) →
  π (a ∈ A) →
  (Π (x : τ ι), π (x ∈ h (Collect A P)) → π (P x)) →
  π (P a) ≔
begin
  assume A D a h P hA hm ha hstep;
  refine induct D h a P hm (ind_eq (eq_sym hA) (λ w, a ∈ w) ha) _;
  assume x hx;
  refine hstep x (ind_eq hA (λ w, x ∈ h (Collect w P)) hx)
end;

// This version is useful when "A" is not a subset of D:
//   ⟦h(D ∩ A) ⊆ A; bnd_mono(D,h)⟧ ⟹ lfp(D,h) ⊆ A
opaque symbol lfp_Int_lowerbound (D A : τ ι) (h : τ ι → τ ι) :
  π (h (Int D A) ⊆ A) → π (bnd_mono D h) → π (lfp D h ⊆ A) ≔
begin
  assume D A h hhA hm;
  have hpre : π (h (Int D A) ⊆ Int D A)
    { refine Int_greatest D A (h (Int D A))
        (bnd_mono_subset D (Int D A) h hm (Int_lower1 D A)) hhA };
  refine subset_trans (lfp D h) (Int D A) A
    (lfp_lowerbound D (Int D A) h hpre (Int_lower1 D A)) (Int_lower2 D A)
end;

// Monotonicity of lfp, where h precedes i under a domain-like partial order:
//   ⟦bnd_mono(D,h); bnd_mono(E,i); ⋀X. X<=D ⟹ h(X) ⊆ i(X)⟧ ⟹ lfp(D,h) ⊆ lfp(E,i)
opaque symbol lfp_mono (D E : τ ι) (h i : τ ι → τ ι) :
  π (bnd_mono D h) →
  π (bnd_mono E i) →
  (Π (X : τ ι), π (X ⊆ D) → π (h X ⊆ i X)) →
  π (lfp D h ⊆ lfp E i) ≔
begin
  assume D E h i hmono imono subhi;
  refine lfp_greatest E (lfp D h) i (bnd_monoD1 E i imono) _;
  assume X hiX hXE;
  refine lfp_Int_lowerbound D X h _ hmono;
  refine subset_trans (h (Int D X)) (i (Int D X)) X
    (subhi (Int D X) (Int_lower1 D X)) _;
  refine subset_trans (i (Int D X)) (i X) X
    (bnd_monoD2 E (Int D X) X i imono (Int_lower2 D X) hXE) hiX
end;

// Monotonicity is not really needed, but both lfp's must be over the SAME D:
//   ⟦i(D) ⊆ D; ⋀X. X<=D ⟹ h(X) ⊆ i(X)⟧ ⟹ lfp(D,h) ⊆ lfp(D,i)
opaque symbol lfp_mono2 (D : τ ι) (h i : τ ι → τ ι) :
  π (i D ⊆ D) →
  (Π (X : τ ι), π (X ⊆ D) → π (h X ⊆ i X)) →
  π (lfp D h ⊆ lfp D i) ≔
begin
  assume D h i hiD hsub;
  refine lfp_greatest D (lfp D h) i hiD _;
  assume X hiX hXD;
  refine lfp_lowerbound D X h (subset_trans (h X) (i X) X (hsub X hXD) hiX) hXD
end;

// ⟦D=D'; ⋀X. X ⊆ D' ⟹ h(X) = h'(X)⟧ ⟹ lfp(D,h) = lfp(D',h')
opaque symbol lfp_cong (D D' : τ ι) (h h' : τ ι → τ ι) :
  π (D = D') →
  (Π (X : τ ι), π (X ⊆ D') → π (h X = h' X)) →
  π (lfp D h = lfp D' h') ≔
begin
  assume D D' h h' hD hh;
  rewrite hD;
  have hC : π (Collect (Pow D') (λ X, h X ⊆ X) = Collect (Pow D') (λ X, h' X ⊆ X))
    { refine equality_iffI (Collect (Pow D') (λ X, h X ⊆ X))
        (Collect (Pow D') (λ X, h' X ⊆ X)) _;
      assume X;
      apply ∧ᵢ
      { assume hX;
        have hXP : π (X ∈ Pow D') { refine CollectD1 X (Pow D') (λ X, h X ⊆ X) hX };
        refine CollectI X (Pow D') (λ X, h' X ⊆ X) hXP
          (ind_eq (eq_sym (hh X (PowD X D' hXP))) (λ w, w ⊆ X)
            (CollectD2 X (Pow D') (λ X, h X ⊆ X) hX)) }
      { assume hX;
        have hXP : π (X ∈ Pow D') { refine CollectD1 X (Pow D') (λ X, h' X ⊆ X) hX };
        refine CollectI X (Pow D') (λ X, h X ⊆ X) hXP
          (ind_eq (hh X (PowD X D' hXP)) (λ w, w ⊆ X)
            (CollectD2 X (Pow D') (λ X, h' X ⊆ X) hX)) } };
  rewrite (lfp_def D' h);
  rewrite (lfp_def D' h');
  rewrite hC;
  reflexivity
end;

// ===========================================================================
// Proof of Knaster-Tarski Theorem using gfp
// ===========================================================================

// gfp contains each post-fixedpoint that is contained in D:
// ⟦A ⊆ h(A); A<=D⟧ ⟹ A ⊆ gfp(D,h)
opaque symbol gfp_upperbound (D A : τ ι) (h : τ ι → τ ι) :
  π (A ⊆ h A) → π (A ⊆ D) → π (A ⊆ gfp D h) ≔
begin
  assume D A h hAhA hAD;
  rewrite gfp_def;
  assume x hx;
  // Need: x ∈ Union(Collect(Pow D, λ X. X ⊆ h X))
  // A ∈ Collect(Pow D, λ X. X ⊆ h X) since A ∈ Pow D and A ⊆ h A
  have hAin : π (A ∈ Collect (Pow D) (λ X, X ⊆ h X))
    { refine CollectI A (Pow D) (λ X, X ⊆ h X) (PowI A D hAD) hAhA };
  refine UnionI x A (Collect (Pow D) (λ X, X ⊆ h X)) hx hAin
end;

// gfp(D,h) ⊆ D. Faithful to Isabelle gfp_subset: no bnd_mono premise.
opaque symbol gfp_subset (D : τ ι) (h : τ ι → τ ι) :
  π (gfp D h ⊆ D) ≔
begin
  assume D h;
  rewrite gfp_def;
  assume x hx;
  // x ∈ gfp D h = Union (Collect (Pow D) (λ X, X ⊆ h X))
  have hbex : π (Bex (Collect (Pow D) (λ X, X ⊆ h X)) (λ Y, x ∈ Y))
    { refine UnionE_bex x (Collect (Pow D) (λ X, X ⊆ h X)) hx };
  refine ∃ₑ hbex _;
  assume Y hY;
  have hYin : π (Y ∈ Collect (Pow D) (λ X, X ⊆ h X)) { refine ∧ₑ₁ hY };
  have hxY : π (x ∈ Y) { refine ∧ₑ₂ hY };
  have hYD : π (Y ⊆ D) { refine PowD Y D (CollectD1 Y (Pow D) (λ X, X ⊆ h X) hYin) };
  refine hYD x hxY
end;

// A≡gfp(D,h) ⟹ A ⊆ D   (used in the datatype package)
opaque symbol def_gfp_subset (A D : τ ι) (h : τ ι → τ ι) :
  π (A = gfp D h) → π (A ⊆ D) ≔
begin
  assume A D h hA;
  rewrite hA;
  refine gfp_subset D h
end;

// ⟦bnd_mono(D,h); ⋀X. ⟦X ⊆ h(X); X<=D⟧ ⟹ X<=A⟧ ⟹ gfp(D,h) ⊆ A
opaque symbol gfp_least (D A : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) →
  (Π (X : τ ι), π (X ⊆ h X) → π (X ⊆ D) → π (X ⊆ A)) →
  π (gfp D h ⊆ A) ≔
begin
  assume D A h hm hstep;
  rewrite gfp_def;
  assume x hx;
  refine ∃ₑ (UnionE_bex x (Collect (Pow D) (λ X, X ⊆ h X)) hx) _;
  assume Y hY;
  have hYC : π (Y ∈ Collect (Pow D) (λ X, X ⊆ h X)) { refine ∧ₑ₁ hY };
  refine hstep Y (CollectD2 Y (Pow D) (λ X, X ⊆ h X) hYC)
    (PowD Y D (CollectD1 Y (Pow D) (λ X, X ⊆ h X) hYC)) x (∧ₑ₂ hY)
end;

// ⟦bnd_mono(D,h); A<=h(A); A<=D⟧ ⟹ A ⊆ h(gfp(D,h))
opaque symbol gfp_lemma1 (D A : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (A ⊆ h A) → π (A ⊆ D) → π (A ⊆ h (gfp D h)) ≔
begin
  assume D A h hm hAhA hAD;
  refine subset_trans A (h A) (h (gfp D h)) hAhA
    (bnd_monoD2 D A (gfp D h) h hm (gfp_upperbound D A h hAhA hAD) (gfp_subset D h))
end;

// bnd_mono(D,h) ⟹ gfp(D,h) ⊆ h(gfp(D,h))
opaque symbol gfp_lemma2 (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (gfp D h ⊆ h (gfp D h)) ≔
begin
  assume D h hm;
  refine gfp_least D (h (gfp D h)) h hm _;
  assume X hX hXD;
  refine gfp_lemma1 D X h hm hX hXD
end;

// bnd_mono(D,h) ⟹ h(gfp(D,h)) ⊆ gfp(D,h)
opaque symbol gfp_lemma3 (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (h (gfp D h) ⊆ gfp D h) ≔
begin
  assume D h hm;
  have hhD : π (h (gfp D h) ⊆ D)
    { refine bnd_mono_subset D (gfp D h) h hm (gfp_subset D h) };
  refine gfp_upperbound D (h (gfp D h)) h
    (bnd_monoD2 D (gfp D h) (h (gfp D h)) h hm (gfp_lemma2 D h hm) hhD) hhD
end;

// Knaster-Tarski: bnd_mono(D,h) ⟹ gfp(D,h) = h(gfp(D,h))
opaque symbol gfp_unfold (D : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) → π (gfp D h = h (gfp D h)) ≔
begin
  assume D h hm;
  refine subset_antisym (gfp D h) (h (gfp D h)) (gfp_lemma2 D h hm) (gfp_lemma3 D h hm)
end;

// Definition form, to control unfolding: ⟦A≡gfp(D,h); bnd_mono(D,h)⟧ ⟹ A = h(A)
opaque symbol def_gfp_unfold (A D : τ ι) (h : τ ι → τ ι) :
  π (A = gfp D h) → π (bnd_mono D h) → π (A = h A) ≔
begin
  assume A D h hA hm;
  rewrite hA;
  refine gfp_unfold D h hm
end;

// ===========================================================================
// Coinduction Rules for Greatest Fixed Points
// ===========================================================================

// weak version: ⟦a: X; X ⊆ h(X); X ⊆ D⟧ ⟹ a ∈ gfp(D,h)
opaque symbol weak_coinduct (a X D : τ ι) (h : τ ι → τ ι) :
  π (a ∈ X) → π (X ⊆ h X) → π (X ⊆ D) → π (a ∈ gfp D h) ≔
begin
  assume a X D h ha hXh hXD;
  refine gfp_upperbound D X h hXh hXD a ha
end;

// ⟦X ⊆ h(X ∪ gfp(D,h)); X ⊆ D; bnd_mono(D,h)⟧ ⟹
//   X ∪ gfp(D,h) ⊆ h(X ∪ gfp(D,h))
opaque symbol coinduct_lemma (X D : τ ι) (h : τ ι → τ ι) :
  π (X ⊆ h (Un X (gfp D h))) → π (X ⊆ D) → π (bnd_mono D h) →
  π (Un X (gfp D h) ⊆ h (Un X (gfp D h))) ≔
begin
  assume X D h hXh hXD hm;
  refine Un_least X (gfp D h) (h (Un X (gfp D h))) hXh _;
  refine subset_trans (gfp D h) (h (gfp D h)) (h (Un X (gfp D h)))
    (gfp_lemma2 D h hm) _;
  refine bnd_monoD2 D (gfp D h) (Un X (gfp D h)) h hm (Un_upper2 X (gfp D h))
    (Un_least X (gfp D h) D hXD (gfp_subset D h))
end;

// strong version:
//   ⟦bnd_mono(D,h); a: X; X ⊆ h(X ∪ gfp(D,h)); X ⊆ D⟧ ⟹ a ∈ gfp(D,h)
opaque symbol coinduct (D X a : τ ι) (h : τ ι → τ ι) :
  π (bnd_mono D h) →
  π (a ∈ X) →
  π (X ⊆ h (Un X (gfp D h))) →
  π (X ⊆ D) →
  π (a ∈ gfp D h) ≔
begin
  assume D X a h hm ha hXh hXD;
  refine weak_coinduct a (Un X (gfp D h)) D h (Un_upper1 X (gfp D h) a ha)
    (coinduct_lemma X D h hXh hXD hm) (Un_least X (gfp D h) D hXD (gfp_subset D h))
end;

// Definition form, to control unfolding:
//   ⟦A ≡ gfp(D,h); bnd_mono(D,h); a: X; X ⊆ h(X ∪ A); X ⊆ D⟧ ⟹ a ∈ A
opaque symbol def_coinduct (A D a X : τ ι) (h : τ ι → τ ι) :
  π (A = gfp D h) →
  π (bnd_mono D h) →
  π (a ∈ X) →
  π (X ⊆ h (Un X A)) →
  π (X ⊆ D) →
  π (a ∈ A) ≔
begin
  assume A D a X h hA hm ha hXh hXD;
  rewrite hA;
  refine coinduct D X a h hm ha
    (ind_eq (eq_sym hA) (λ w, X ⊆ h (Un X w)) hXh) hXD
end;

// The version used in the induction/coinduction package:
//   ⟦A ≡ gfp(D, λw. Collect(D,P(w))); bnd_mono(D, λw. Collect(D,P(w)));
//    a: X; X ⊆ D; ⋀z. z: X ⟹ P(X ∪ A, z)⟧ ⟹ a ∈ A
opaque symbol def_Collect_coinduct (A D a X : τ ι) (P : τ ι → τ ι → Prop) :
  π (A = gfp D (λ w, Collect D (P w))) →
  π (bnd_mono D (λ w, Collect D (P w))) →
  π (a ∈ X) →
  π (X ⊆ D) →
  (Π (z : τ ι), π (z ∈ X) → π (P (Un X A) z)) →
  π (a ∈ A) ≔
begin
  assume A D a X P hA hm ha hXD hP;
  refine def_coinduct A D a X (λ w, Collect D (P w)) hA hm ha _ hXD;
  assume z hz;
  refine CollectI z D (P (Un X A)) (hXD z hz) (hP z hz)
end;

// Monotonicity of gfp:
//   ⟦bnd_mono(D,h); D ⊆ E; ⋀X. X<=D ⟹ h(X) ⊆ i(X)⟧ ⟹ gfp(D,h) ⊆ gfp(E,i)
opaque symbol gfp_mono (D E : τ ι) (h i : τ ι → τ ι) :
  π (bnd_mono D h) →
  π (D ⊆ E) →
  (Π (X : τ ι), π (X ⊆ D) → π (h X ⊆ i X)) →
  π (gfp D h ⊆ gfp E i) ≔
begin
  assume D E h i hm hDE hsub;
  refine gfp_upperbound E (gfp D h) i _ _
  { refine subset_trans (gfp D h) (h (gfp D h)) (i (gfp D h))
      (gfp_lemma2 D h hm) (hsub (gfp D h) (gfp_subset D h)) }
  { refine subset_trans (gfp D h) D E (gfp_subset D h) hDE }
end;
