// Ordinal: Ordinal numbers in ZF
//
// Isabelle source: Ordinal.thy
// Defines: Transset, Ord, lt, Limit, succ_ord
// Key: ordinals are transitive sets well-ordered by ∈

require open ZF.ZF_Base ZF.upair ZF.pair ZF.Trancl ZF.WF ZF.equalities ZF.Bool_ZF;

// ===========================================================================
// Transitive sets
// ===========================================================================

// Transset(A): A is a transitive set (every member is a subset)
constant symbol Transset (A : τ ι) : Prop;
constant symbol Transset_def (A : τ ι) :
  π (Transset A = Ball A (λ x, x ⊆ A));

// TranssetD: elimination
opaque symbol TranssetD (A x : τ ι) :
  π (Transset A) → π (x ∈ A) → π (x ⊆ A) ≔
begin
  assume A x h hx;
  have h' : π (Ball A (λ y, y ⊆ A))
    { refine ind_eq (eq_sym (Transset_def A)) (λ p, p) h };
  refine h' x hx
end;

// TranssetI: introduction
opaque symbol TranssetI (A : τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (x ⊆ A)) → π (Transset A) ≔
begin
  assume A h;
  rewrite Transset_def;
  assume x hx;
  refine h x hx
end;

// ===========================================================================
// Ordinal numbers
// ===========================================================================

// Ord(i): i is an ordinal iff i is transitive and ∈ is well-founded on i
// (In Isabelle: Transset(i) ∧ ∀x∈i. Transset(x))
// Equivalent: transitive set whose members are all transitive sets
constant symbol Ord (i : τ ι) : Prop;
constant symbol Ord_def (i : τ ι) :
  π (Ord i = (Transset i ∧ Ball i (λ x, Transset x)));

// OrdD: unfold Ord into its two conjuncts
opaque symbol OrdD (i : τ ι) :
  π (Ord i) → π (Transset i ∧ Ball i (λ x, Transset x)) ≔
begin
  assume i h;
  refine ind_eq (eq_sym (Ord_def i)) (λ p, p) h
end;

// ===========================================================================
// Ordinal ordering: i < j iff i ∈ j (for ordinals)
// ===========================================================================

// lt: i < j  ≡  i ∈ j ∧ Ord(j)   (Isabelle/ZF definition)
constant symbol lt (i j : τ ι) : Prop;
constant symbol lt_def (i j : τ ι) :
  π (lt i j = (i ∈ j ∧ Ord j));

// ltD2 (unfold): lt i j → i ∈ j ∧ Ord j
opaque symbol ltD2 (i j : τ ι) :
  π (lt i j) → π (i ∈ j ∧ Ord j) ≔
begin
  assume i j h;
  refine ind_eq (eq_sym (lt_def i j)) (λ p, p) h
end;

// lt_Ord2 (Isabelle): j < i → Ord(i)
opaque symbol lt_Ord2 (j i : τ ι) :
  π (lt j i) → π (Ord i) ≔
begin
  assume j i h;
  refine ∧ₑ₂ (ltD2 j i h)
end;

// le: i ≤ j  ≡  i < succ(j)        (Isabelle/ZF abbreviation — stays transparent)
symbol le (i j : τ ι) : Prop ≔ lt i (succ j);

// ===========================================================================
// Basic ordinal properties
// ===========================================================================

// 0 is an ordinal
opaque symbol Ord_0 : π (Ord empty) ≔
begin
  rewrite Ord_def;
  apply ∧ᵢ
  { // Transset(empty): vacuously true
    rewrite Transset_def;
    assume x hx;
    refine ⊥ₑ (not_mem_empty x hx) }
  { // Ball empty (λ x, Transset x): vacuously true
    assume x hx;
    refine ⊥ₑ (not_mem_empty x hx) }
end;

// Members of ordinals are ordinals
opaque symbol Ord_in_Ord (i j : τ ι) :
  π (Ord i) → π (j ∈ i) → π (Ord j) ≔
begin
  assume i j hOi hji;
  // Ord(i) = Transset(i) ∧ Ball(i, Transset)
  have hTi : π (Transset i) { refine ∧ₑ₁ (OrdD i hOi) };
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  // Transset(j): from Ball(i, Transset) and j ∈ i
  have hTj : π (Transset j) { refine hBi j hji };
  // Ball(j, Transset): for any x ∈ j, show Transset(x)
  // Since Transset(i) and j ∈ i, j ⊆ i. So x ∈ j → x ∈ i → Transset(x).
  have hBj : π (Ball j (λ x, Transset x)) {
    assume x hxj;
    // j ⊆ i from Transset(i): Transset(i) = Ball(i, λ x, x ⊆ i), so j ∈ i gives j ⊆ i
    have hjsub : π (j ⊆ i) { refine TranssetD i j hTi hji };
    have hxi : π (x ∈ i) { refine hjsub x hxj };
    refine hBi x hxi
  };
  rewrite Ord_def;
  apply ∧ᵢ hTj hBj
end;

// succ of an ordinal is an ordinal
opaque symbol Ord_succ (i : τ ι) :
  π (Ord i) → π (Ord (succ i)) ≔
begin
  assume i hOi;
  have hTi : π (Transset i) { refine ∧ₑ₁ (OrdD i hOi) };
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  // Need: Transset(succ(i)) ∧ Ball(succ(i), Transset)
  rewrite Ord_def;
  apply ∧ᵢ
  { // Transset(succ(i)): ∀x ∈ succ(i). x ⊆ succ(i)
    rewrite Transset_def;
    assume x hxs;
    // x ∈ succ(i) means x = i ∨ x ∈ i
    have hdisj : π (x = i ∨ x ∈ i) { refine ∧ₑ₁ (succ_iff x i) hxs };
    // Need: x ⊆ succ(i), i.e., ∀z ∈ x. z ∈ succ(i)
    assume z hzx;
    refine ∨ₑ hdisj _ _
    { // x = i: z ∈ x = i, so z ∈ i, so z ∈ succ(i) by succI2
      assume hxi;
      have hzi : π (z ∈ i) { refine ind_eq (eq_sym hxi) (λ w, z ∈ w) hzx };
      refine succI2 z i hzi }
    { // x ∈ i: Transset(i) gives x ⊆ i (wait, we need x ⊆ i)
      // Actually Transset(i) = Ball(i, λ x, x ⊆ i), so x ∈ i gives x ⊆ i
      assume hxi;
      have hxsub : π (x ⊆ i) { refine TranssetD i x hTi hxi };
      have hzi : π (z ∈ i) { refine hxsub z hzx };
      refine succI2 z i hzi } }
  { // Ball(succ(i), Transset): ∀x ∈ succ(i). Transset(x)
    assume x hxs;
    have hdisj : π (x = i ∨ x ∈ i) { refine ∧ₑ₁ (succ_iff x i) hxs };
    refine ∨ₑ hdisj _ _
    { // x = i: Transset(i)
      assume hxi;
      refine ind_eq hxi (λ w, Transset w) hTi }
    { // x ∈ i: Ball(i, Transset) gives Transset(x)
      assume hxi;
      refine hBi x hxi } }
end;

// Ord_linear is defined after trans_induct (below)

// ===========================================================================
// Limit ordinals
// ===========================================================================

// A limit ordinal is a nonzero ordinal that is not a successor
constant symbol Limit (i : τ ι) : Prop;
// Limit(i) ≡ Ord(i) ∧ 0<i ∧ (∀y. y<i ⟶ succ(y)<i)
constant symbol Limit_def (i : τ ι) :
  π (Limit i = (Ord i ∧ lt empty i ∧ (`∀ (y : τ ι), lt y i ⇒ lt (succ y) i)));

// ===========================================================================
// Ordinal arithmetic (basic)
// ===========================================================================

// Union of a set of ordinals is an ordinal
opaque symbol Ord_Union (A : τ ι) :
  π (Ball A (λ x, Ord x)) → π (Ord (Union A)) ≔
begin
  assume A hAll;
  rewrite Ord_def;
  apply ∧ᵢ
  { // Transset(Union A): ∀x ∈ Union(A). x ⊆ Union(A)
    rewrite Transset_def;
    assume x hxU;
    // x ∈ Union(A) means ∃B ∈ A. x ∈ B
    have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
    // Need: x ⊆ Union(A), i.e., ∀z ∈ x. z ∈ Union(A)
    assume z hzx;
    refine ∃ₑ hbex _;
    assume B hB;
    have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    // Ord(B), so Transset(B), so x ∈ B gives x ⊆ B
    have hOB : π (Ord B) { refine hAll B hBA };
    have hTB : π (Transset B) { refine ∧ₑ₁ (OrdD B hOB) };
    have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
    have hzB : π (z ∈ B) { refine hxsubB z hzx };
    // z ∈ B and B ∈ A, so z ∈ Union(A)
    refine UnionI z B A hzB hBA }
  { // Ball(Union A, Transset): ∀x ∈ Union(A). Transset(x)
    assume x hxU;
    have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    // Ord(B) and x ∈ B gives Transset(x) via Ball(B, Transset)
    have hOB : π (Ord B) { refine hAll B hBA };
    have hBallB : π (Ball B (λ y, Transset y)) { refine ∧ₑ₂ (OrdD B hOB) };
    refine hBallB x hxB }
end;

// Intersection of a set of ordinals is an ordinal.
// (Faithful to Isabelle Ord_Inter, which needs no A≠0 premise: Inter(empty)=empty
//  and Ord(empty) holds, so the proof is uniform in A.)
opaque symbol Ord_Inter (A : τ ι) :
  π (Ball A (λ x, Ord x)) → π (Ord (Inter A)) ≔
begin
  assume A hAll;
  // Inter(A) = Collect(Union A)(λ x, Ball A (λ y, x ∈ y))
  // x ∈ Inter(A) iff x ∈ Union(A) ∧ ∀y∈A. x∈y
  rewrite Inter_def;
  rewrite Ord_def;
  apply ∧ᵢ
  { // Transset(Inter A): ∀x ∈ Inter(A). x ⊆ Inter(A)
    rewrite Transset_def;
    assume x hxI;
    // x ∈ Inter(A) means x ∈ Union(A) ∧ Ball(A, λ y, x ∈ y)
    have hxU : π (x ∈ Union A) { refine CollectD1 x (Union A) (λ w, Ball A (λ y, w ∈ y)) hxI };
    have hball : π (Ball A (λ y, x ∈ y)) { refine CollectD2 x (Union A) (λ w, Ball A (λ y, w ∈ y)) hxI };
    // Need: x ⊆ Inter(A), i.e., ∀z ∈ x. z ∈ Inter(A)
    assume z hzx;
    // z ∈ Inter(A) means z ∈ Union(A) ∧ ∀y∈A. z∈y
    refine CollectI z (Union A) (λ w, Ball A (λ y, w ∈ y)) _ _
    { // z ∈ Union(A): pick any B ∈ A, x ∈ B, Transset(B) gives x ⊆ B, so z ∈ B
      have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
      refine ∃ₑ hbex _;
      assume B hB;
      have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
      have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
      have hOB : π (Ord B) { refine hAll B hBA };
      have hTB : π (Transset B) { refine ∧ₑ₁ (OrdD B hOB) };
      have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
      have hzB : π (z ∈ B) { refine hxsubB z hzx };
      refine UnionI z B A hzB hBA }
    { // ∀y∈A. z∈y: for y ∈ A, x ∈ y (from hball), Transset(y) gives x ⊆ y, so z ∈ y
      assume y hyA;
      have hxy : π (x ∈ y) { refine hball y hyA };
      have hOy : π (Ord y) { refine hAll y hyA };
      have hTy : π (Transset y) { refine ∧ₑ₁ (OrdD y hOy) };
      have hxsuby : π (x ⊆ y) { refine TranssetD y x hTy hxy };
      refine hxsuby z hzx } }
  { // Ball(Inter A, Transset): ∀x ∈ Inter(A). Transset(x)
    assume x hxI;
    have hxU : π (x ∈ Union A) { refine CollectD1 x (Union A) (λ w, Ball A (λ y, w ∈ y)) hxI };
    // x ∈ Union(A) means ∃B∈A. x∈B. Pick B. Ord(B) gives Transset(x).
    have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    have hOB : π (Ord B) { refine hAll B hBA };
    have hBallB : π (Ball B (λ y, Transset y)) { refine ∧ₑ₂ (OrdD B hOB) };
    refine hBallB x hxB }
end;

// ===========================================================================
// Transfinite induction
// ===========================================================================

opaque symbol trans_induct (i : τ ι) (P : τ ι → Prop) :
  π (Ord i) →
  π (`∀ (x : τ ι), Ord x ⇒ Ball x (λ y, P y) ⇒ P x) →
  π (P i) ≔
begin
  assume i P hOi hstep;
  // By contradiction using classical logic
  refine ¬¬ₑ _ _;
  assume hnPi;
  // Ord(succ(i))
  have hOsi : π (Ord (succ i)) { refine Ord_succ i hOi };
  // S = Collect(succ(i), λ x, Ord(x) ∧ ¬P(x))
  // S is nonempty: i ∈ succ(i), Ord(i), ¬P(i)
  have hiS : π (i ∈ Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) {
    refine CollectI i (succ i) (λ x, Ord x ∧ ¬ (P x)) (succI1 i) (∧ᵢ hOi hnPi)
  };
  have hSne : π (Collect (succ i) (λ x, Ord x ∧ ¬ (P x)) ≠ empty) {
    refine ne_empty (Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) i hiS
  };
  // By foundation, S = empty ∨ ∃x₀∈S. ∀y∈x₀. y∉S
  have hfound : π (Collect (succ i) (λ x, Ord x ∧ ¬ (P x)) = empty
    ∨ Bex (Collect (succ i) (λ x, Ord x ∧ ¬ (P x)))
        (λ x, Ball x (λ y, y ∉ Collect (succ i) (λ x, Ord x ∧ ¬ (P x)))))
    { refine foundation (Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) };
  refine ∨ₑ hfound _ _
  { // S = empty: contradiction since i ∈ S
    assume heq;
    refine not_mem_empty i _;
    rewrite left heq;
    apply hiS }
  { // ∃x₀∈S. ∀y∈x₀. y∉S
    assume hbex;
    refine ∃ₑ hbex _;
    assume x0 hx0;
    have hx0S : π (x0 ∈ Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) { refine ∧ₑ₁ hx0 };
    have hx0min : π (Ball x0 (λ y, y ∉ Collect (succ i) (λ x, Ord x ∧ ¬ (P x)))) { refine ∧ₑ₂ hx0 };
    // x0 ∈ succ(i), Ord(x0), ¬P(x0)
    have hx0si : π (x0 ∈ succ i) { refine CollectD1 x0 (succ i) (λ x, Ord x ∧ ¬ (P x)) hx0S };
    have hx0prop : π (Ord x0 ∧ ¬ (P x0)) { refine CollectD2 x0 (succ i) (λ x, Ord x ∧ ¬ (P x)) hx0S };
    have hOx0 : π (Ord x0) { refine ∧ₑ₁ hx0prop };
    have hnPx0 : π (¬ (P x0)) { refine ∧ₑ₂ hx0prop };
    // Transset(succ(i)) gives x0 ⊆ succ(i)
    have hTsi : π (Transset (succ i)) { refine ∧ₑ₁ (OrdD (succ i) hOsi) };
    have hx0sub : π (x0 ⊆ succ i) { refine TranssetD (succ i) x0 hTsi hx0si };
    // Ball(x0, P): for y ∈ x0, show P(y)
    have hBallP : π (Ball x0 (λ y, P y)) {
      assume y hyx0;
      // y ∈ x0 and Ord(x0), so Ord(y)
      have hOy : π (Ord y) { refine Ord_in_Ord x0 y hOx0 hyx0 };
      // y ∈ succ(i) since x0 ⊆ succ(i)
      have hysi : π (y ∈ succ i) { refine hx0sub y hyx0 };
      // y ∉ S (from minimality: hx0min)
      have hynotS : π (y ∉ Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) { refine hx0min y hyx0 };
      // y ∉ S means ¬(y ∈ succ(i) ∧ Ord(y) ∧ ¬P(y))
      // We know y ∈ succ(i) and Ord(y), so ¬¬P(y), hence P(y)
      refine ¬¬ₑ _ _;
      assume hnPy;
      have hyS : π (y ∈ Collect (succ i) (λ x, Ord x ∧ ¬ (P x))) {
        refine CollectI y (succ i) (λ x, Ord x ∧ ¬ (P x)) hysi (∧ᵢ hOy hnPy)
      };
      refine hynotS hyS
    };
    // By hstep: Ord(x0) → Ball(x0, P) → P(x0)
    have hPx0 : π (P x0) { refine hstep x0 hOx0 hBallP };
    refine hnPx0 hPx0 }
end;

// ===========================================================================
// Ordinal linearity (requires trans_induct)
// ===========================================================================

// Helper: Ord_trans — if i ∈ j, j ∈ k, Ord(k), then i ∈ k
opaque symbol Ord_trans (i j k : τ ι) :
  π (i ∈ j) → π (j ∈ k) → π (Ord k) → π (i ∈ k) ≔
begin
  assume i j k hij hjk hOk;
  have hTk : π (Transset k) { refine ∧ₑ₁ (OrdD k hOk) };
  have hjsub : π (j ⊆ k) { refine TranssetD k j hTk hjk };
  refine hjsub i hij
end;

// Ordinals are linearly ordered
opaque symbol Ord_linear (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (i ∈ j ∨ i = j ∨ j ∈ i) ≔
begin
  assume i j hOi hOj;
  // By trans_induct on i: P(i) = ∀j. Ord(j) → i ∈ j ∨ i = j ∨ j ∈ i
  refine trans_induct i (λ i, `∀ (j : τ ι), Ord j ⇒ (i ∈ j ∨ i = j ∨ j ∈ i)) hOi _ j hOj;
  // Step: assume Ord(x), Ball(x, λ k, ∀j. Ord(j) → k ∈ j ∨ k = j ∨ j ∈ k)
  assume x hOx hIH_outer;
  // For j1: inner trans_induct
  assume j1 hOj1;
  refine trans_induct j1 (λ j, x ∈ j ∨ x = j ∨ j ∈ x) hOj1 _;
  assume y hOy hIH_inner;
  // By excluded middle on x ∈ y
  have hem_xy : π (x ∈ y ∨ ¬ (x ∈ y)) { refine em (x ∈ y) };
  refine ∨ₑ hem_xy _ _
  { assume hxy; refine ∨ᵢ₁ hxy }
  { assume hnxy;
    have hem_yx : π (y ∈ x ∨ ¬ (y ∈ x)) { refine em (y ∈ x) };
    refine ∨ₑ hem_yx _ _
    { assume hyx; refine ∨ᵢ₂ (∨ᵢ₂ hyx) }
    { assume hnyx;
      // y ⊆ x: for k ∈ y, inner IH gives x ∈ k ∨ x = k ∨ k ∈ x
      have hysub : π (y ⊆ x) {
        assume k hky;
        have hd : π (x ∈ k ∨ x = k ∨ k ∈ x) { refine hIH_inner k hky };
        refine ∨ₑ hd _ _
        { assume hxk;
          refine ⊥ₑ _;
          refine hnxy (Ord_trans x k y hxk hky hOy) }
        { assume hd2;
          refine ∨ₑ hd2 _ _
          { assume hxk;
            refine ⊥ₑ _;
            refine hnxy (ind_eq hxk (λ w, w ∈ y) hky) }
          { assume hkx; apply hkx } }
      };
      // x ⊆ y: for k ∈ x, outer IH gives k ∈ y ∨ k = y ∨ y ∈ k
      have hxsub : π (x ⊆ y) {
        assume k hkx;
        have hOk : π (Ord k) { refine Ord_in_Ord x k hOx hkx };
        have hd : π (k ∈ y ∨ k = y ∨ y ∈ k) { refine hIH_outer k hkx y hOy };
        refine ∨ₑ hd _ _
        { assume hky; apply hky }
        { assume hd2;
          refine ∨ₑ hd2 _ _
          { assume hky;
            refine ⊥ₑ _;
            refine hnyx (ind_eq (eq_sym hky) (λ w, w ∈ x) hkx) }
          { assume hyk;
            refine ⊥ₑ _;
            refine hnyx (Ord_trans y k x hyk hkx hOx) } }
      };
      refine ∨ᵢ₂ (∨ᵢ₁ (subset_antisym x y hxsub hysub)) } }
end;

// ===========================================================================
// Phase 2c: Transset lemmas
// ===========================================================================

// Transset(0): empty is transitive (vacuously)
opaque symbol Transset_0 : π (Transset empty) ≔
begin
  rewrite Transset_def;
  assume x hx;
  refine ⊥ₑ (not_mem_empty x hx)
end;

// Transset(i) → Transset(succ(i))
opaque symbol Transset_succ (i : τ ι) :
  π (Transset i) → π (Transset (succ i)) ≔
begin
  assume i hTi;
  // Transset(succ(i)): ∀x ∈ succ(i). x ⊆ succ(i)
  rewrite Transset_def;
  assume x hxs;
  have hdisj : π (x = i ∨ x ∈ i) { refine ∧ₑ₁ (succ_iff x i) hxs };
  assume z hzx;
  refine ∨ₑ hdisj _ _
  { assume hxi;
    have hzi : π (z ∈ i) { refine ind_eq (eq_sym hxi) (λ w, z ∈ w) hzx };
    refine succI2 z i hzi }
  { assume hxi;
    have hxsub : π (x ⊆ i) { refine TranssetD i x hTi hxi };
    have hzi : π (z ∈ i) { refine hxsub z hzx };
    refine succI2 z i hzi }
end;

// Transset(A) → Transset(B) → Transset(A ∪ B)
opaque symbol Transset_Un (A B : τ ι) :
  π (Transset A) → π (Transset B) → π (Transset (Un A B)) ≔
begin
  assume A B hTA hTB;
  rewrite Transset_def;
  assume x hxU;
  have hdisj : π (x ∈ A ∨ x ∈ B) { refine ∧ₑ₁ (Un_iff x A B) hxU };
  assume z hzx;
  refine ∨ₑ hdisj _ _
  { assume hxA;
    have hxsub : π (x ⊆ A) { refine TranssetD A x hTA hxA };
    have hzA : π (z ∈ A) { refine hxsub z hzx };
    refine UnI1 z A B hzA }
  { assume hxB;
    have hxsub : π (x ⊆ B) { refine TranssetD B x hTB hxB };
    have hzB : π (z ∈ B) { refine hxsub z hzx };
    refine UnI2 z A B hzB }
end;

// Transset(A) → Transset(B) → Transset(A ∩ B)
opaque symbol Transset_Int (A B : τ ι) :
  π (Transset A) → π (Transset B) → π (Transset (Int A B)) ≔
begin
  assume A B hTA hTB;
  rewrite Transset_def;
  assume x hxI;
  have hxA : π (x ∈ A) { refine IntD1 x A B hxI };
  have hxB : π (x ∈ B) { refine IntD2 x A B hxI };
  assume z hzx;
  have hxsubA : π (x ⊆ A) { refine TranssetD A x hTA hxA };
  have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
  have hzA : π (z ∈ A) { refine hxsubA z hzx };
  have hzB : π (z ∈ B) { refine hxsubB z hzx };
  refine IntI z A B hzA hzB
end;

// ∀x∈A. Transset(x) → Transset(⋃A)
opaque symbol Transset_Union_family (A : τ ι) :
  π (Ball A (λ x, Transset x)) → π (Transset (Union A)) ≔
begin
  assume A hAll;
  rewrite Transset_def;
  assume x hxU;
  have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
  assume z hzx;
  refine ∃ₑ hbex _;
  assume B hB;
  have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
  have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
  have hTB : π (Transset B) { refine hAll B hBA };
  have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
  have hzB : π (z ∈ B) { refine hxsubB z hzx };
  refine UnionI z B A hzB hBA
end;

// Transset(A) → ⋃A ⊆ A
opaque symbol Transset_iff_Union_subset_fwd (A : τ ι) :
  π (Transset A) → π (Union A ⊆ A) ≔
begin
  assume A hTA;
  assume x hxU;
  have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
  refine ∃ₑ hbex _;
  assume B hB;
  have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
  have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
  have hBsub : π (B ⊆ A) { refine TranssetD A B hTA hBA };
  refine hBsub x hxB
end;

// ⋃A ⊆ A → Transset(A)
opaque symbol Transset_iff_Union_subset_bwd (A : τ ι) :
  π (Union A ⊆ A) → π (Transset A) ≔
begin
  assume A hUsub;
  rewrite Transset_def;
  assume x hxA;
  assume z hzx;
  have hzU : π (z ∈ Union A) { refine UnionI z x A hzx hxA };
  refine hUsub z hzU
end;

// Transset_iff_Union_subset: Transset(A) ⟷ ⋃(A) ⊆ A
opaque symbol Transset_iff_Union_subset (A : τ ι) :
  π (Transset A ⇔ Union A ⊆ A) ≔
begin
  assume A;
  refine ∧ᵢ (Transset_iff_Union_subset_fwd A) (Transset_iff_Union_subset_bwd A)
end;

// Transset(A) → A ⊆ Pow(A)
opaque symbol Transset_iff_Pow_fwd (A : τ ι) :
  π (Transset A) → π (A ⊆ Pow A) ≔
begin
  assume A hTA;
  assume x hxA;
  have hxsub : π (x ⊆ A) { refine TranssetD A x hTA hxA };
  refine PowI x A hxsub
end;

// A ⊆ Pow(A) → Transset(A)
opaque symbol Transset_iff_Pow_bwd (A : τ ι) :
  π (A ⊆ Pow A) → π (Transset A) ≔
begin
  assume A hAsub;
  rewrite Transset_def;
  assume x hxA;
  have hxP : π (x ∈ Pow A) { refine hAsub x hxA };
  refine PowD x A hxP
end;

// Transset_iff_Pow: Transset(A) ⟷ A ⊆ Pow(A)
opaque symbol Transset_iff_Pow (A : τ ι) :
  π (Transset A ⇔ A ⊆ Pow A) ≔
begin
  assume A;
  refine ∧ᵢ (Transset_iff_Pow_fwd A) (Transset_iff_Pow_bwd A)
end;

// ===========================================================================
// Phase 2d: Ord lemmas
// ===========================================================================

// OrdI: Transset(i) → Ball(i, Transset) → Ord(i)
opaque symbol OrdI (i : τ ι) :
  π (Transset i) → π (Ball i (λ x, Transset x)) → π (Ord i) ≔
begin
  assume i hTi hBi;
  rewrite Ord_def;
  apply ∧ᵢ hTi hBi
end;

// Ord_is_Transset: Ord(i) → Transset(i)
opaque symbol Ord_is_Transset (i : τ ι) :
  π (Ord i) → π (Transset i) ≔
begin
  assume i hOi;
  refine ∧ₑ₁ (OrdD i hOi)
end;

// Ord_contains_Transset: Ord(i) → j ∈ i → Transset(j)
opaque symbol Ord_contains_Transset (i j : τ ι) :
  π (Ord i) → π (j ∈ i) → π (Transset j) ≔
begin
  assume i j hOi hji;
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  refine hBi j hji
end;

// OrdmemD: j ∈ i → Ord(i) → j ⊆ i
opaque symbol OrdmemD (i j : τ ι) :
  π (j ∈ i) → π (Ord i) → π (j ⊆ i) ≔
begin
  assume i j hji hOi;
  have hTi : π (Transset i) { refine ∧ₑ₁ (OrdD i hOi) };
  refine TranssetD i j hTi hji
end;

// Ord_succ_subsetI: i ∈ j → Ord(j) → succ(i) ⊆ j
opaque symbol Ord_succ_subsetI (i j : τ ι) :
  π (i ∈ j) → π (Ord j) → π (succ i ⊆ j) ≔
begin
  assume i j hij hOj;
  have hisub : π (i ⊆ j) { refine OrdmemD j i hij hOj };
  assume x hxs;
  have hdisj : π (x = i ∨ x ∈ i) { refine ∧ₑ₁ (succ_iff x i) hxs };
  refine ∨ₑ hdisj _ _
  { assume hxi;
    refine ind_eq hxi (λ w, w ∈ j) hij }
  { assume hxi;
    refine hisub x hxi }
end;

// Ord_succD (Isabelle: lemmas Ord_succD = Ord_in_Ord [OF _ succI1]):
// Ord(succ(i)) ⟹ Ord(i)
opaque symbol Ord_succD (i : τ ι) :
  π (Ord (succ i)) → π (Ord i) ≔
begin
  assume i hOsi;
  refine Ord_in_Ord (succ i) i hOsi (succI1 i)
end;

// succ(i) ∈ succ(j) → i ∈ j   (Isabelle Ord_succ_mem_iff needs only Ord j)
opaque symbol Ord_succ_mem_iff_fwd (i j : τ ι) :
  π (Ord j) → π (succ i ∈ succ j) → π (i ∈ j) ≔
begin
  assume i j hOj hsis;
  have hdisj : π (succ i = j ∨ succ i ∈ j) { refine ∧ₑ₁ (succ_iff (succ i) j) hsis };
  refine ∨ₑ hdisj _ _
  { assume hsi_eq_j;
    have hi_in_si : π (i ∈ succ i) { refine succI1 i };
    refine ind_eq (eq_sym hsi_eq_j) (λ w, i ∈ w) hi_in_si }
  { assume hsi_in_j;
    have hsi_sub : π (succ i ⊆ j) { refine OrdmemD j (succ i) hsi_in_j hOj };
    refine hsi_sub i (succI1 i) }
end;

// i ∈ j → succ(i) ∈ succ(j)   (needs only Ord j; Ord i derived from i∈j)
opaque symbol Ord_succ_mem_iff_bwd (i j : τ ι) :
  π (Ord j) → π (i ∈ j) → π (succ i ∈ succ j) ≔
begin
  assume i j hOj hij;
  have hOi : π (Ord i) { refine Ord_in_Ord j i hOj hij };
  have hOsi : π (Ord (succ i)) { refine Ord_succ i hOi };
  have hlin : π (succ i ∈ j ∨ succ i = j ∨ j ∈ succ i)
    { refine Ord_linear (succ i) j hOsi hOj };
  refine ∨ₑ hlin _ _
  { assume h; refine succI2 (succ i) j h }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq;
      refine ∧ₑ₂ (succ_iff (succ i) j) (∨ᵢ₁ heq) }
    { assume hjsi;
      have hd2 : π (j = i ∨ j ∈ i) { refine ∧ₑ₁ (succ_iff j i) hjsi };
      refine ∨ₑ hd2 _ _
      { assume hji;
        refine ⊥ₑ _;
        have hii : π (i ∈ i) { refine ind_eq (eq_sym hji) (λ w, i ∈ w) hij };
        refine mem_not_refl i hii }
      { assume hji;
        refine ⊥ₑ _;
        refine mem_asymD i j hij hji } } }
end;

// Ord_succ_mem_iff: Ord(j) ⟹ succ(i) ∈ succ(j) ⟷ i ∈ j
opaque symbol Ord_succ_mem_iff (i j : τ ι) :
  π (Ord j) → π (succ i ∈ succ j ⇔ i ∈ j) ≔
begin
  assume i j hOj;
  refine ∧ᵢ (Ord_succ_mem_iff_fwd i j hOj) (Ord_succ_mem_iff_bwd i j hOj)
end;

// ===========================================================================
// Phase 2e: lt/le lemmas
// ===========================================================================

// ltI: i ∈ j → lt(i, j) (trivial from definition: lt ≔ ∈)
opaque symbol ltI (i j : τ ι) :
  π (i ∈ j) → π (Ord j) → π (lt i j) ≔
begin
  assume i j h hOj;
  rewrite lt_def;
  refine ∧ᵢ h hOj
end;

// ltD: lt(i, j) → i ∈ j
opaque symbol ltD (i j : τ ι) :
  π (lt i j) → π (i ∈ j) ≔
begin
  assume i j h; refine ∧ₑ₁ (ltD2 i j h)
end;

// ltE: lt(i, j) → (i ∈ j → P) → P
opaque symbol ltE (i j : τ ι) (P : Prop) :
  π (lt i j) → (π (i ∈ j) → π (Ord i) → π (Ord j) → π P) → π P ≔
begin
  assume i j P h f;
  refine f (∧ₑ₁ (ltD2 i j h))
    (Ord_in_Ord j i (∧ₑ₂ (ltD2 i j h)) (∧ₑ₁ (ltD2 i j h)))
    (∧ₑ₂ (ltD2 i j h))
end;

// not_lt0: ¬ lt(i, 0) (nothing in empty)
opaque symbol not_lt0 (i : τ ι) : π (¬ (lt i empty)) ≔
begin
  assume i h;
  refine not_mem_empty i (ltD i empty h)
end;

// lt_Ord: lt(i, j) → Ord(i)   (Ord j is derivable from lt i j, not a premise)
opaque symbol lt_Ord (i j : τ ι) :
  π (lt i j) → π (Ord i) ≔
begin
  assume i j hij;
  refine Ord_in_Ord j i (∧ₑ₂ (ltD2 i j hij)) (ltD i j hij)
end;

// lt_trans: lt(i,j) → lt(j,k) → lt(i,k)   (Ord k derived from lt j k)
opaque symbol lt_trans (i j k : τ ι) :
  π (lt i j) → π (lt j k) → π (lt i k) ≔
begin
  assume i j k hij hjk;
  have hOk : π (Ord k) { refine lt_Ord2 j k hjk };
  refine ltI i k (Ord_trans i j k (ltD i j hij) (ltD j k hjk) hOk) hOk
end;

// lt_not_sym: lt(i,j) → ¬ lt(j,i)
opaque symbol lt_not_sym (i j : τ ι) :
  π (lt i j) → π (¬ (lt j i)) ≔
begin
  assume i j hij;
  assume hji;
  refine mem_asymD i j (ltD i j hij) (ltD j i hji)
end;

// lt_irrefl_neg: ¬ lt(i,i)   (no Ord premise, matching lt_not_refl)
opaque symbol lt_irrefl_neg (i : τ ι) :
  π (¬ (lt i i)) ≔
begin
  assume i hii;
  refine mem_not_refl i (ltD i i hii)
end;

// lt_irrefl [elim!]: i<i ⟹ P
opaque symbol lt_irrefl (i : τ ι) (P : Prop) : π (lt i i) → π P ≔
begin
  assume i P h; refine ⊥ₑ (lt_irrefl_neg i h)
end;


// leI_mem: i ∈ j → le(i, j)
opaque symbol leI_mem (i j : τ ι) :
  π (i ∈ j) → π (Ord j) → π (le i j) ≔
begin
  assume i j h hOj;
  refine ltI i (succ j) (succI2 i j h) (Ord_succ j hOj)
end;

// leI: i<j ⟹ i ≤ j
opaque symbol leI (i j : τ ι) : π (lt i j) → π (le i j) ≔
begin
  assume i j h; refine leI_mem i j (ltD i j h) (lt_Ord2 i j h)
end;


// le_eqI: i = j → le(i, j)
opaque symbol le_eqI (i j : τ ι) :
  π (i = j) → π (Ord j) → π (le i j) ≔
begin
  assume i j h hOj;
  refine ltI i (succ j) (ind_eq h (λ w, w ∈ succ j) (succI1 j)) (Ord_succ j hOj)
end;

// le_refl: Ord(i) → le(i, i)
opaque symbol le_refl (i : τ ι) : π (Ord i) → π (le i i) ≔
begin
  assume i hOi;
  refine ltI i (succ i) (succI1 i) (Ord_succ i hOi)
end;

// leD_or: le(i, j) → i ∈ j ∨ i = j  (recover the disjunction)
opaque symbol leD_or (i j : τ ι) : π (le i j) → π (i ∈ j ∨ i = j) ≔
begin
  assume i j h;
  have hd : π (i = j ∨ i ∈ j) { refine ∧ₑ₁ (succ_iff i j) (ltD i (succ j) h) };
  refine ∨ₑ hd _ _
  { assume he; refine ∨ᵢ₂ he }
  { assume hm; refine ∨ᵢ₁ hm }
end;

// le_Ord2: le(i, j) → Ord(j)
opaque symbol le_Ord2 (i j : τ ι) : π (le i j) → π (Ord j) ≔
begin
  assume i j h;
  refine Ord_in_Ord (succ j) j (lt_Ord2 i (succ j) h) (succI1 j)
end;

// leE: ⟦i ≤ j; i<j ⟹ P; ⟦i=j; Ord(j)⟧ ⟹ P⟧ ⟹ P
opaque symbol leE (i j : τ ι) (P : Prop) :
  π (le i j) → (π (lt i j) → π P) → (π (i = j) → π (Ord j) → π P) → π P ≔
begin
  assume i j P h hlt heq;
  have hOj : π (Ord j) { refine le_Ord2 i j h };
  refine ∨ₑ (leD_or i j h) _ _
  { assume hij; refine hlt (ltI i j hij hOj) }
  { assume hij; refine heq hij hOj }
end;


// le_anti_sym: le(i,j) → le(j,i) → i = j
opaque symbol le_anti_sym (i j : τ ι) :
  π (le i j) → π (le j i) → π (i = j) ≔
begin
  assume i j hij hji;
  // le(i,j) gives i ∈ j ∨ i = j
  refine ∨ₑ (leD_or i j hij) _ _
  { assume h_ij;
    refine ∨ₑ (leD_or j i hji) _ _
    { assume h_ji;
      refine ⊥ₑ _;
      refine mem_asymD i j h_ij h_ji }
    { assume h_eq;
      refine eq_sym h_eq } }
  { assume h_eq;
    apply h_eq }
end;

// not_lt_iff_le forward: Ord(i) → Ord(j) → ¬lt(i,j) → le(j,i)
opaque symbol not_lt_imp_le_ord (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (¬ (lt i j)) → π (le j i) ≔
begin
  assume i j hOi hOj hnij;
  // By Ord_linear: i ∈ j ∨ i = j ∨ j ∈ i
  have hlin : π (i ∈ j ∨ i = j ∨ j ∈ i) { refine Ord_linear i j hOi hOj };
  refine ∨ₑ hlin _ _
  { assume hij;
    refine ⊥ₑ (hnij (ltI i j hij hOj)) }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq; refine le_eqI j i (eq_sym heq) hOi }
    { assume hji; refine leI_mem j i hji hOi } }
end;

// not_lt_imp_le: ⟦¬ i<j; Ord(i); Ord(j)⟧ ⟹ j ≤ i
opaque symbol not_lt_imp_le (i j : τ ι) :
  π (¬ (lt i j)) → π (Ord i) → π (Ord j) → π (le j i) ≔
begin
  assume i j hn hi hj; refine not_lt_imp_le_ord i j hi hj hn
end;


// le_imp_not_lt: le(j,i) → ¬lt(i,j)
opaque symbol le_imp_not_lt (i j : τ ι) :
  π (le j i) → π (¬ (lt i j)) ≔
begin
  assume i j hji;
  assume hij;
  refine ∨ₑ (leD_or j i hji) _ _
  { assume h; refine mem_asymD i j (ltD i j hij) h }
  { assume h;
    have hii : π (i ∈ i) { refine ind_eq (eq_sym h) (λ w, i ∈ w) (ltD i j hij) };
    refine mem_not_refl i hii }
end;

// Ord_0_le: Ord(i) → le(0, i)
opaque symbol Ord_0_le (i : τ ι) :
  π (Ord i) → π (le empty i) ≔
begin
  assume i hOi;
  // not_lt_imp_le_ord: ¬(i ∈ 0) → le(0, i)
  // But simpler: either i = 0 or i ≠ 0
  have hem : π (i = empty ∨ ¬ (i = empty)) { refine em (i = empty) };
  refine ∨ₑ hem _ _
  { assume heq;
    refine le_eqI empty i (eq_sym heq) hOi }
  { assume hne;
    // Ord_linear: empty ∈ i ∨ empty = i ∨ i ∈ empty
    have hlin : π (empty ∈ i ∨ empty = i ∨ i ∈ empty) { refine Ord_linear empty i Ord_0 hOi };
    refine ∨ₑ hlin _ _
    { assume h; refine leI_mem empty i h hOi }
    { assume hd;
      refine ∨ₑ hd _ _
      { assume heq; refine le_eqI empty i heq hOi }
      { assume h; refine ⊥ₑ (not_mem_empty i h) } } }
end;

// Ord_0_lt: Ord(i) → i ≠ 0 → lt(0, i)
opaque symbol Ord_0_lt (i : τ ι) :
  π (Ord i) → π (i ≠ empty) → π (lt empty i) ≔
begin
  assume i hOi hne;
  have hle : π (le empty i) { refine Ord_0_le i hOi };
  refine ∨ₑ (leD_or empty i hle) _ _
  { assume h; refine ltI empty i h hOi }
  { assume heq;
    refine ⊥ₑ _;
    refine hne (eq_sym heq) }
end;

// Limit with 0<i and < unfolded to i≠0 and ∈ (port helper)
opaque symbol Limit_unfold (i : τ ι) :
  π (Limit i = (Ord i ∧ i ≠ empty ∧ (`∀ (y : τ ι), y ∈ i ⇒ succ y ∈ i))) ≔
begin
  assume i;
  refine Stdlib.PropExt.propExt _ _ _ _
  { assume h;
    have h' : π (Ord i ∧ lt empty i ∧ (`∀ (y : τ ι), lt y i ⇒ lt (succ y) i))
      { refine ind_eq (eq_sym (Limit_def i)) (λ p, p) h };
    have hOi : π (Ord i) { refine ∧ₑ₁ h' };
    refine ∧ᵢ hOi (∧ᵢ _ _)
    { assume h0; refine not_mem_empty empty _;
      refine ind_eq (eq_sym h0) (λ w, empty ∈ w) (ltD empty i (∧ₑ₁ (∧ₑ₂ h'))) }
    { assume y hy; refine ltD (succ y) i ((∧ₑ₂ (∧ₑ₂ h')) y (ltI y i hy hOi)) } }
  { assume h;
    rewrite Limit_def;
    have hOi : π (Ord i) { refine ∧ₑ₁ h };
    refine ∧ᵢ hOi (∧ᵢ (Ord_0_lt i hOi (∧ₑ₁ (∧ₑ₂ h))) _);
    assume y hy;
    refine ltI (succ y) i ((∧ₑ₂ (∧ₑ₂ h)) y (ltD y i hy)) hOi }
end;

// LimitD: unfold Limit into its three conjuncts
opaque symbol LimitD (i : τ ι) :
  π (Limit i) →
  π (Ord i ∧ i ≠ empty ∧ (`∀ (y : τ ι), y ∈ i ⇒ succ y ∈ i)) ≔
begin
  assume i h;
  refine ind_eq (eq_sym (Limit_unfold i)) (λ p, p) h
end;

// LimitI: introduction
opaque symbol LimitI (i : τ ι) :
  π (Ord i) → π (i ≠ empty) → π (`∀ (y : τ ι), y ∈ i ⇒ succ y ∈ i) →
  π (Limit i) ≔
begin
  assume i h1 h2 h3;
  rewrite Limit_unfold;
  refine ∧ᵢ h1 (∧ᵢ h2 h3)
end;


// succ_leI_mem: Ord(j) → i ∈ j → le(succ(i), j)
// i.e., succ(i) ∈ j ∨ succ(i) = j
opaque symbol succ_leI_mem (i j : τ ι) :
  π (Ord j) → π (i ∈ j) → π (le (succ i) j) ≔
begin
  assume i j hOj hij;
  // By Ord_linear on succ(i) and j
  have hOi : π (Ord i) { refine Ord_in_Ord j i hOj hij };
  have hOsi : π (Ord (succ i)) { refine Ord_succ i hOi };
  have hlin : π (succ i ∈ j ∨ succ i = j ∨ j ∈ succ i)
    { refine Ord_linear (succ i) j hOsi hOj };
  refine ∨ₑ hlin _ _
  { assume h; refine leI_mem (succ i) j h hOj }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heq; refine le_eqI (succ i) j heq hOj }
    { assume hjsi;
      // j ∈ succ(i) means j = i ∨ j ∈ i
      have hd2 : π (j = i ∨ j ∈ i) { refine ∧ₑ₁ (succ_iff j i) hjsi };
      refine ∨ₑ hd2 _ _
      { assume hji;
        // j = i but i ∈ j, contradiction
        refine ⊥ₑ _;
        have hii : π (i ∈ i) { refine ind_eq (eq_sym hji) (λ w, i ∈ w) hij };
        refine mem_not_refl i hii }
      { assume hji;
        // j ∈ i and i ∈ j, contradiction
        refine ⊥ₑ _;
        refine mem_asymD i j hij hji } } }
end;

// succ_leI: i<j ⟹ succ(i) ≤ j
opaque symbol succ_leI (i j : τ ι) : π (lt i j) → π (le (succ i) j) ≔
begin
  assume i j h; refine succ_leI_mem i j (lt_Ord2 i j h) (ltD i j h)
end;


// lt_succ: Ord(i) → lt(i, succ(i))
opaque symbol lt_succ (i : τ ι) :
  π (Ord i) → π (lt i (succ i)) ≔
begin
  assume i hOi;
  refine ltI i (succ i) (succI1 i) (Ord_succ i hOi)
end;

// le_imp_subset: le(i, j) → i ⊆ j   (Ord j derived from le i j)
opaque symbol le_imp_subset (i j : τ ι) :
  π (le i j) → π (i ⊆ j) ≔
begin
  assume i j hle;
  have hOj : π (Ord j) { refine le_Ord2 i j hle };
  refine ∨ₑ (leD_or i j hle) _ _
  { assume hij;
    // i ∈ j and Ord(j) → i ⊆ j
    refine OrdmemD j i hij hOj }
  { assume heq;
    // i = j → i ⊆ j
    assume x hx;
    refine ind_eq (eq_sym heq) (λ w, x ∈ w) hx }
end;

// subset_imp_le: j ⊆ i → Ord(i) → Ord(j) → le(j, i)
opaque symbol subset_imp_le (i j : τ ι) :
  π (j ⊆ i) → π (Ord i) → π (Ord j) → π (le j i) ≔
begin
  assume i j hjsub hOi hOj;
  // ¬(i ∈ j), because i ∈ j → i ∈ i (via hjsub) → ⊥
  have hnij : π (¬ (lt i j)) {
    assume hij;
    have hii : π (i ∈ i) { refine hjsub i (ltD i j hij) };
    refine mem_not_refl i hii };
  refine not_lt_imp_le_ord i j hOi hOj hnij
end;

// ===========================================================================
// Phase 2f: Memrel
// ===========================================================================

// Memrel(A) = {z ∈ A×A | ∃x y. z = ⟨x,y⟩ ∧ x ∈ y}   (Isabelle body verbatim)
constant symbol Memrel (A : τ ι) : τ ι;
constant symbol Memrel_def (A : τ ι) :
  π (Memrel A = Collect (Sigma A (λ _, A))
     (λ z, `∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y ∧ x ∈ y));

// port-internal: unfold a Memrel membership into its two Collect conjuncts
private opaque symbol MemrelD_h (z A : τ ι) :
  π (z ∈ Memrel A) →
  π (z ∈ Sigma A (λ _, A) ∧ (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y ∧ x ∈ y)) ≔
begin
  assume z A hz;
  have hz' : π (z ∈ Collect (Sigma A (λ _, A))
                  (λ w, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ x ∈ y))
    { refine ind_eq (eq_sym (Memrel_def A)) (λ w, z ∈ w) hz };
  refine ∧ᵢ
    (CollectD1 z (Sigma A (λ _, A))
       (λ w, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ x ∈ y) hz')
    (CollectD2 z (Sigma A (λ _, A))
       (λ w, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ x ∈ y) hz')
end;

// MemrelI: a ∈ b → a ∈ A → b ∈ A → Pair(a,b) ∈ Memrel(A)
opaque symbol MemrelI (a b A : τ ι) :
  π (a ∈ b) → π (a ∈ A) → π (b ∈ A) → π (Pair a b ∈ Memrel A) ≔
begin
  assume a b A hab haA hbA;
  rewrite Memrel_def;
  refine CollectI (Pair a b) (Sigma A (λ _, A))
    (λ w, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y ∧ x ∈ y)
    (SigmaI a b A (λ _, A) haA hbA) _;
  refine ∃ᵢ a (∃ᵢ b (∧ᵢ (eq_refl (Pair a b)) hab))
end;

// MemrelD_conj: Pair(a,b) ∈ Memrel(A) → a ∈ A ∧ b ∈ A ∧ a ∈ b
opaque symbol MemrelD_conj (a b A : τ ι) :
  π (Pair a b ∈ Memrel A) →
  π (a ∈ A ∧ b ∈ A ∧ a ∈ b) ≔
begin
  assume a b A hm;
  have hd : π (Pair a b ∈ Sigma A (λ _, A) ∧
               (`∃ (x : τ ι), `∃ (y : τ ι), Pair a b = Pair x y ∧ x ∈ y))
    { refine MemrelD_h (Pair a b) A hm };
  // a ∈ b, from the witness pair
  have hab : π (a ∈ b) {
    refine ∃ₑ (∧ₑ₂ hd) _;
    assume x hx;
    refine ∃ₑ hx _;
    assume y hy;
    have hpeq : π (Pair a b = Pair x y) { refine ∧ₑ₁ hy };
    rewrite (Pair_inject1 a b x y hpeq);
    rewrite (Pair_inject2 a b x y hpeq);
    refine ∧ₑ₂ hy };
  // a ∈ A and b ∈ A, from Pair a b ∈ A × A
  have hbex : π (Bex A (λ x, Bex A (λ y, Pair a b = Pair x y)))
    { refine SigmaD (Pair a b) A (λ _, A) (∧ₑ₁ hd) };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hbex2 : π (Bex A (λ y, Pair a b = Pair x y)) { refine ∧ₑ₂ hx };
  refine ∃ₑ hbex2 _;
  assume y hy;
  have hyA : π (y ∈ A) { refine ∧ₑ₁ hy };
  have hpeq : π (Pair a b = Pair x y) { refine ∧ₑ₂ hy };
  have hax : π (a = x) { refine Pair_inject1 a b x y hpeq };
  have hby : π (b = y) { refine Pair_inject2 a b x y hpeq };
  have haA : π (a ∈ A) { refine ind_eq hax (λ w, w ∈ A) hxA };
  have hbA : π (b ∈ A) { refine ind_eq hby (λ w, w ∈ A) hyA };
  refine ∧ᵢ haA (∧ᵢ hbA hab)
end;

// MemrelE [elim!]: ⟦⟨a,b⟩ ∈ Memrel(A); ⟦a ∈ A; b ∈ A; a∈b⟧ ⟹ P⟧ ⟹ P
opaque symbol MemrelE (a b A : τ ι) (P : Prop) :
  π (Pair a b ∈ Memrel A) → (π (a ∈ A) → π (b ∈ A) → π (a ∈ b) → π P) → π P ≔
begin
  assume a b A P h hP;
  have hc : π (a ∈ A ∧ b ∈ A ∧ a ∈ b) { refine MemrelD_conj a b A h };
  refine hP (∧ₑ₁ hc) (∧ₑ₁ (∧ₑ₂ hc)) (∧ₑ₂ (∧ₑ₂ hc))
end;


// Memrel_iff: ⟨a,b⟩ ∈ Memrel(A) ⟷ a∈b ∧ a∈A ∧ b∈A
opaque symbol Memrel_iff (a b A : τ ι) :
  π (Pair a b ∈ Memrel A ⇔ (a ∈ b ∧ a ∈ A ∧ b ∈ A)) ≔
begin
  assume a b A;
  apply ∧ᵢ
  { assume h;
    have h2 : π (a ∈ A ∧ b ∈ A ∧ a ∈ b) { refine MemrelD_conj a b A h };
    refine ∧ᵢ (∧ₑ₂ (∧ₑ₂ h2)) (∧ᵢ (∧ₑ₁ h2) (∧ₑ₁ (∧ₑ₂ h2))) }
  { assume h;
    refine MemrelI a b A (∧ₑ₁ h) (∧ₑ₁ (∧ₑ₂ h)) (∧ₑ₂ (∧ₑ₂ h)) }
end;

// Memrel_type: Memrel(A) ⊆ A × A
opaque symbol Memrel_type (A : τ ι) :
  π (Memrel A ⊆ Sigma A (λ _, A)) ≔
begin
  assume A z hz;
  refine ∧ₑ₁ (MemrelD_h z A hz)
end;

// wf_Memrel: the membership relation Memrel(A) is well-founded (globally).
// This is just the foundation axiom: a nonempty set Z has an ∈-minimal
// element x; that same x is Memrel(A)-minimal, since Pair y x ∈ Memrel A
// entails y ∈ x.
opaque symbol wf_Memrel (A : τ ι) : π (wf (Memrel A)) ≔
begin
  assume A;
  rewrite wf_def;
  assume Z;
  have hf : π (Z = empty ∨ Bex Z (λ x, Ball x (λ y, y ∉ Z)))
    { refine foundation Z };
  refine ∨ₑ hf _ _
  { assume heq; refine ∨ᵢ₁ heq }
  { assume hbex;
    refine ∨ᵢ₂ _;
    refine ∃ₑ hbex _;
    assume x hx;
    have hxZ : π (x ∈ Z) { refine ∧ₑ₁ hx };
    have hmin : π (Ball x (λ y, y ∉ Z)) { refine ∧ₑ₂ hx };
    refine ∃ᵢ x (∧ᵢ hxZ _);
    assume y hyx;
    have hmem : π (y ∈ A ∧ x ∈ A ∧ y ∈ x) { refine MemrelD_conj y x A hyx };
    refine hmin y (∧ₑ₂ (∧ₑ₂ hmem)) }
end;

// ===========================================================================
// Phase 2g: Limit lemmas
// ===========================================================================

// Limit_is_Ord: Limit(i) → Ord(i)
opaque symbol Limit_is_Ord (i : τ ι) :
  π (Limit i) → π (Ord i) ≔
begin
  assume i hL;
  refine ∧ₑ₁ (LimitD i hL)
end;

// Limit_has_0: Limit(i) → 0 ∈ i (i.e., lt(0, i))
opaque symbol Limit_has_0 (i : τ ι) :
  π (Limit i) → π (lt empty i) ≔
begin
  assume i hL;
  have hOi : π (Ord i) { refine ∧ₑ₁ (LimitD i hL) };
  have hne : π (i ≠ empty) { refine ∧ₑ₁ (∧ₑ₂ (LimitD i hL)) };
  refine Ord_0_lt i hOi hne
end;

// Limit_nonzero: Limit(i) → i ≠ 0
opaque symbol Limit_nonzero (i : τ ι) :
  π (Limit i) → π (i ≠ empty) ≔
begin
  assume i hL;
  have h0i : π (empty ∈ i) { refine ltD empty i (Limit_has_0 i hL) };
  assume heq;
  have h0_in_0 : π (empty ∈ empty) { refine ind_eq (eq_sym heq) (λ w, empty ∈ w) h0i };
  refine not_mem_empty empty h0_in_0
end;

// Limit_has_succ_mem: Limit(i) → j ∈ i → succ(j) ∈ i
opaque symbol Limit_has_succ_mem (i j : τ ι) :
  π (Limit i) → π (j ∈ i) → π (succ j ∈ i) ≔
begin
  assume i j hL hji;
  have hsucc_closed : π (`∀ (y : τ ι), y ∈ i ⇒ succ y ∈ i) { refine ∧ₑ₂ (∧ₑ₂ (LimitD i hL)) };
  refine hsucc_closed j hji
end;

// Limit_has_succ: ⟦Limit(i); j<i⟧ ⟹ succ(j) < i
opaque symbol Limit_has_succ (i j : τ ι) :
  π (Limit i) → π (lt j i) → π (lt (succ j) i) ≔
begin
  assume i j hL h;
  refine ltI (succ j) i (Limit_has_succ_mem i j hL (ltD j i h)) (Limit_is_Ord i hL)
end;


// Limit_Union_eq: Limit(i) → ⋃i = i
opaque symbol Limit_Union_eq (i : τ ι) :
  π (Limit i) → π (Union i = i) ≔
begin
  assume i hL;
  have hOi : π (Ord i) { refine Limit_is_Ord i hL };
  refine subset_antisym (Union i) i _ _
  { // ⋃i ⊆ i: from Transset(i) via Transset_iff_Union_subset_fwd
    refine Transset_iff_Union_subset_fwd i (Ord_is_Transset i hOi) }
  { // i ⊆ ⋃i: for x ∈ i, succ(x) ∈ i (Limit), and x ∈ succ(x), so x ∈ ⋃i
    assume x hxi;
    have hsx : π (succ x ∈ i) { refine Limit_has_succ_mem i x hL hxi };
    have hx_in_sx : π (x ∈ succ x) { refine succI1 x };
    refine UnionI x (succ x) i hx_in_sx hsx }
end;

// Ord_cases_bex: Ord(i) → (i = 0 → P) → (∃j. Ord(j) ∧ i = succ(j) → P) → (Limit(i) → P) → P
opaque symbol Ord_cases_bex (i : τ ι) (P : Prop) :
  π (Ord i) →
  (π (i = empty) → π P) →
  (π (Bex i (λ j, Ord j ∧ i = succ j)) → π P) →
  (π (Limit i) → π P) →
  π P ≔
begin
  assume i P hOi hcase0 hcaseS hcaseL;
  // Case split: i = 0 or i ≠ 0
  have hem : π (i = empty ∨ ¬ (i = empty)) { refine em (i = empty) };
  refine ∨ₑ hem _ _
  { assume h; refine hcase0 h }
  { assume hne;
    // i ≠ 0. Is i a successor or a limit?
    // By excluded middle: ∃j ∈ i. i = succ(j), or not
    have hem2 : π (Bex i (λ j, Ord j ∧ i = succ j) ∨ ¬ (Bex i (λ j, Ord j ∧ i = succ j)))
      { refine em (Bex i (λ j, Ord j ∧ i = succ j)) };
    refine ∨ₑ hem2 _ _
    { assume h; refine hcaseS h }
    { assume hnsucc;
      // Not a successor → Limit
      refine hcaseL _;
      // Need: Ord(i) ∧ i ≠ 0 ∧ ∀y ∈ i. succ(y) ∈ i
      rewrite Limit_unfold;
      refine ∧ᵢ hOi (∧ᵢ hne _);
      assume y hyi;
      // y ∈ i, Ord(i) → Ord(y)
      have hOy : π (Ord y) { refine Ord_in_Ord i y hOi hyi };
      // succ(y) ≤ i: succ(y) ∈ i ∨ succ(y) = i
      have hle : π (le (succ y) i) { refine succ_leI_mem y i hOi hyi };
      refine ∨ₑ (leD_or (succ y) i hle) _ _
      { assume h; apply h }
      { assume heq;
        // succ(y) = i → i is a successor of y, contradiction
        refine ⊥ₑ _;
        refine hnsucc _;
        refine ∃ᵢ y (∧ᵢ hyi (∧ᵢ hOy (eq_sym heq))) } } }
end;

// Ord_cases: ⟦Ord(i); i=0 ⟹ P; ⋀j. ⟦Ord(j); i=succ(j)⟧ ⟹ P; Limit(i) ⟹ P⟧ ⟹ P
opaque symbol Ord_cases (i : τ ι) (P : Prop) :
  π (Ord i) → (π (i = empty) → π P) →
  (Π (j : τ ι), π (Ord j) → π (i = succ j) → π P) → (π (Limit i) → π P) → π P ≔
begin
  assume i P hi h0 hs hl;
  refine Ord_cases_bex i P hi h0 _ hl;
  assume hb; refine ∃ₑ hb _; assume j hj;
  refine hs j (∧ₑ₁ (∧ₑ₂ hj)) (∧ₑ₂ (∧ₑ₂ hj))
end;


// ===========================================================================
// Phase 3: Additional theorems from Ordinal.thy
// ===========================================================================

// Transset_Upair_D: Transset(C) → {a,b} ∈ C → a ∈ C ∧ b ∈ C
opaque symbol Transset_Upair_D (C a b : τ ι) :
  π (Transset C) → π (Upair a b ∈ C) → π (a ∈ C ∧ b ∈ C) ≔
begin
  assume C a b hTC hU;
  // Transset(C) means ∀x∈C. x ⊆ C
  // Upair(a,b) ∈ C, so Upair(a,b) ⊆ C
  have hUsub : π (Upair a b ⊆ C) { refine TranssetD C (Upair a b) hTC hU };
  apply ∧ᵢ
  { refine hUsub a (UpairI1 a b) }
  { refine hUsub b (UpairI2 a b) }
end;

// Transset_doubleton_D: ⟦Transset(C); {a,b}: C⟧ ⟹ a∈C ∧ b∈C
opaque symbol Transset_doubleton_D (C a b : τ ι) :
  π (Transset C) → π (cons a (singleton b) ∈ C) → π (a ∈ C ∧ b ∈ C) ≔
begin
  assume C a b hT h;
  refine Transset_Upair_D C a b hT (ind_eq (eq_sym (doubleton_eq_Upair a b)) (λ w, w ∈ C) h)
end;


// Transset_Pair_D: Transset(C) → ⟨a,b⟩ ∈ C → a ∈ C ∧ b ∈ C
// Pair a b = {{a},{a,b}} (concrete Kuratowski), so apply Transset_Upair_D
// twice: ⟨a,b⟩∈C gives {a,b}∈C, which gives a∈C ∧ b∈C.
opaque symbol Transset_Pair_D (C a b : τ ι) :
  π (Transset C) → π (Pair a b ∈ C) → π (a ∈ C ∧ b ∈ C) ≔
begin
  assume C a b hTC hP;
  have hP' : π (Upair (singleton a) (Upair a b) ∈ C)
    { refine ind_eq (eq_sym (Pair_eq_Upair a b)) (λ z, z ∈ C) hP };
  have h1 : π (singleton a ∈ C ∧ Upair a b ∈ C)
    { refine Transset_Upair_D C (singleton a) (Upair a b) hTC hP' };
  refine Transset_Upair_D C a b hTC (∧ₑ₂ h1)
end;

// Transset_Pow: Transset(i) → Transset(Pow(i))
opaque symbol Transset_Pow (i : τ ι) :
  π (Transset i) → π (Transset (Pow i)) ≔
begin
  assume i hTi;
  // Transset(Pow(i)): ∀x ∈ Pow(i). x ⊆ Pow(i)
  rewrite Transset_def;
  assume x hxP;
  // x ∈ Pow(i) means x ⊆ i
  have hxi : π (x ⊆ i) { refine PowD x i hxP };
  // Need: x ⊆ Pow(i), i.e., ∀z ∈ x. z ∈ Pow(i)
  assume z hzx;
  // z ∈ x ⊆ i, so z ∈ i. Transset(i) gives z ⊆ i. So z ∈ Pow(i).
  have hzi : π (z ∈ i) { refine hxi z hzx };
  have hzsub : π (z ⊆ i) { refine TranssetD i z hTi hzi };
  refine PowI z i hzsub
end;

// Transset_Union: Transset(A) → Transset(⋃A)
opaque symbol Transset_Union (A : τ ι) :
  π (Transset A) → π (Transset (Union A)) ≔
begin
  assume A hTA;
  // ∀x ∈ A, since A is transitive and x ∈ A, x ⊆ A, so x is a set of subsets
  // Actually: Transset_Union_family with the fact that members of A are subsets of A
  // But that's wrong — we need each member of A to be transitive, not A itself.
  // Transset(A) means ∀x∈A. x ⊆ A.
  // Transset(⋃A): ∀y ∈ ⋃A. y ⊆ ⋃A.
  // y ∈ ⋃A means ∃B∈A. y∈B. Then for z ∈ y, need z ∈ ⋃A.
  // z ∈ y, y ∈ B, B ∈ A, and B ⊆ A (from Transset(A)). So y ∈ A.
  // Then z ∈ y and y ∈ A, so z ∈ ⋃A.
  rewrite Transset_def;
  assume y hyU;
  have hbex : π (Bex A (λ B, y ∈ B)) { refine UnionE_bex y A hyU };
  assume z hzy;
  refine ∃ₑ hbex _;
  assume B hB;
  have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
  have hyB : π (y ∈ B) { refine ∧ₑ₂ hB };
  // B ∈ A and Transset(A) → B ⊆ A → y ∈ A
  have hBsub : π (B ⊆ A) { refine TranssetD A B hTA hBA };
  have hyA : π (y ∈ A) { refine hBsub y hyB };
  // z ∈ y and y ∈ A → z ∈ ⋃A
  refine UnionI z y A hzy hyA
end;

// Transset_Inter_family: (∀i∈A. Transset(i)) → Transset(⋂A)
opaque symbol Transset_Inter_family (A : τ ι) :
  π (Ball A (λ x, Transset x)) → π (Transset (Inter A)) ≔
begin
  assume A hAll;
  // Inter(A) = {x ∈ ⋃A | ∀B∈A. x∈B}
  rewrite Inter_def;
  rewrite Transset_def;
  assume x hxI;
  // x ∈ Inter(A) = Collect(Union A)(λ x, Ball A (λ y, x ∈ y))
  have hball : π (Ball A (λ y, x ∈ y))
    { refine CollectD2 x (Union A) (λ w, Ball A (λ y, w ∈ y)) hxI };
  assume z hzx;
  // Need: z ∈ Inter(A), i.e., z ∈ Union(A) ∧ ∀B∈A. z∈B
  refine CollectI z (Union A) (λ w, Ball A (λ y, w ∈ y)) _ _
  { // z ∈ Union(A): take any B ∈ A. x ∈ B, Transset(B) → x ⊆ B → z ∈ B. B ∈ A → z ∈ ⋃A.
    have hxU : π (x ∈ Union A)
      { refine CollectD1 x (Union A) (λ w, Ball A (λ y, w ∈ y)) hxI };
    have hbex : π (Bex A (λ B, x ∈ B)) { refine UnionE_bex x A hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBA : π (B ∈ A) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    have hTB : π (Transset B) { refine hAll B hBA };
    have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
    have hzB : π (z ∈ B) { refine hxsubB z hzx };
    refine UnionI z B A hzB hBA }
  { // ∀B∈A. z∈B
    assume B hBA;
    have hxB : π (x ∈ B) { refine hball B hBA };
    have hTB : π (Transset B) { refine hAll B hBA };
    have hxsubB : π (x ⊆ B) { refine TranssetD B x hTB hxB };
    refine hxsubB z hzx }
end;

// Ord_subset_Ord: Ord(i) → Transset(j) → j ⊆ i → Ord(j)
opaque symbol Ord_subset_Ord (i j : τ ι) :
  π (Ord i) → π (Transset j) → π (j ⊆ i) → π (Ord j) ≔
begin
  assume i j hOi hTj hjsub;
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  rewrite Ord_def;
  apply ∧ᵢ hTj _;
  assume x hxj;
  have hxi : π (x ∈ i) { refine hjsub x hxj };
  refine hBi x hxi
end;

// Ord_succ_iff: Ord(succ(i)) ↔ Ord(i)
// Forward: Ord(succ(i)) → Ord(i) (i ∈ succ(i), so Ord_in_Ord)
opaque symbol Ord_succD2 (i : τ ι) :
  π (Ord (succ i)) → π (Ord i) ≔
begin
  assume i hOsi;
  refine Ord_in_Ord (succ i) i hOsi (succI1 i)
end;

// lt_not_refl: ¬ lt(i,i)
opaque symbol lt_not_refl (i : τ ι) : π (¬ (lt i i)) ≔
begin
  assume i hii;
  refine mem_not_refl i (ltD i i hii)
end;

// Ord_Un: Ord(i) → Ord(j) → Ord(i ∪ j)
opaque symbol Ord_Un (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (Ord (Un i j)) ≔
begin
  assume i j hOi hOj;
  have hTi : π (Transset i) { refine ∧ₑ₁ (OrdD i hOi) };
  have hTj : π (Transset j) { refine ∧ₑ₁ (OrdD j hOj) };
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  have hBj : π (Ball j (λ x, Transset x)) { refine ∧ₑ₂ (OrdD j hOj) };
  rewrite Ord_def;
  apply ∧ᵢ
  { refine Transset_Un i j hTi hTj }
  { assume x hxU;
    have hdisj : π (x ∈ i ∨ x ∈ j) { refine ∧ₑ₁ (Un_iff x i j) hxU };
    refine ∨ₑ hdisj _ _
    { assume hxi; refine hBi x hxi }
    { assume hxj; refine hBj x hxj } }
end;

// Ord_Int: Ord(i) → Ord(j) → Ord(i ∩ j)
opaque symbol Ord_Int (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (Ord (Int i j)) ≔
begin
  assume i j hOi hOj;
  have hTi : π (Transset i) { refine ∧ₑ₁ (OrdD i hOi) };
  have hTj : π (Transset j) { refine ∧ₑ₁ (OrdD j hOj) };
  have hBi : π (Ball i (λ x, Transset x)) { refine ∧ₑ₂ (OrdD i hOi) };
  rewrite Ord_def;
  apply ∧ᵢ
  { refine Transset_Int i j hTi hTj }
  { assume x hxI;
    have hxi : π (x ∈ i) { refine IntD1 x i j hxI };
    refine hBi x hxi }
end;

// lt_trans1: le(i,j) → lt(j,k) → lt(i,k)   (Ord k derived from lt j k)
opaque symbol lt_trans1 (i j k : τ ι) :
  π (le i j) → π (lt j k) → π (lt i k) ≔
begin
  assume i j k hij hjk;
  have hOk : π (Ord k) { refine lt_Ord2 j k hjk };
  refine ∨ₑ (leD_or i j hij) _ _
  { assume h; refine ltI i k (Ord_trans i j k h (ltD j k hjk) hOk) hOk }
  { assume heq;
    rewrite heq; apply hjk }
end;

// lt_trans2: lt(i,j) → le(j,k) → lt(i,k)   (Ord k derived from le j k)
opaque symbol lt_trans2 (i j k : τ ι) :
  π (lt i j) → π (le j k) → π (lt i k) ≔
begin
  assume i j k hij hjk;
  have hOk : π (Ord k) { refine le_Ord2 j k hjk };
  refine ∨ₑ (leD_or j k hjk) _ _
  { assume h; refine lt_trans i j k hij (ltI j k h hOk) }
  { assume heq;
    refine ind_eq (eq_sym heq) (λ w, lt i w) hij }
end;

// le_trans: le(i,j) → le(j,k) → le(i,k)   (Ord k derived from le j k)
opaque symbol le_trans (i j k : τ ι) :
  π (le i j) → π (le j k) → π (le i k) ≔
begin
  assume i j k hij hjk;
  have hOk : π (Ord k) { refine le_Ord2 j k hjk };
  refine ∨ₑ (leD_or i j hij) _ _
  { assume h;
    refine ∨ₑ (leD_or j k hjk) _ _
    { assume h2; refine leI_mem i k (Ord_trans i j k h h2 hOk) hOk }
    { assume heq; refine leI_mem i k (ind_eq (eq_sym heq) (λ w, i ∈ w) h) hOk } }
  { assume heq;
    refine ∨ₑ (leD_or j k hjk) _ _
    { assume h2; refine leI_mem i k (ind_eq heq (λ w, w ∈ k) h2) hOk }
    { assume heq2;
      have h : π (i = k) { rewrite heq; apply heq2 };
      refine le_eqI i k h hOk } }
end;

// succ_leE: le(succ(i), j) → lt(i, j)
// le(succ(i), j) = succ(i) ∈ j ∨ succ(i) = j
opaque symbol succ_leE (i j : τ ι) :
  π (le (succ i) j) → π (lt i j) ≔
begin
  assume i j hle;
  have hOj : π (Ord j) { refine le_Ord2 (succ i) j hle };
  refine ∨ₑ (leD_or (succ i) j hle) _ _
  { assume h;
    // succ(i) ∈ j and Ord(j), so succ(i) ⊆ j, so i ∈ j (since i ∈ succ(i))
    have hsub : π (succ i ⊆ j) { refine OrdmemD j (succ i) h hOj };
    refine ltI i j (hsub i (succI1 i)) hOj }
  { assume heq;
    // succ(i) = j, so i ∈ succ(i) = j
    refine ltI i j (ind_eq (eq_sym heq) (λ w, i ∈ w) (succI1 i)) hOj }
end;

// Ord_0_lt_iff: Ord(i) → (i ≠ 0 ↔ lt(0, i))
// Forward already proved as Ord_0_lt. Backward:
opaque symbol Ord_0_lt_iff_bwd (i : τ ι) :
  π (lt empty i) → π (i ≠ empty) ≔
begin
  assume i h0i heq;
  have h0i2 : π (empty ∈ i) { refine ltD empty i h0i };
  have hsym : π (empty = i) { refine eq_sym heq };
  have h : π (empty ∈ empty) { refine ind_eq hsym (λ w, empty ∈ w) h0i2 };
  refine not_mem_empty empty h
end;

// Ord_0_lt_iff: Ord(i) ⟹ i ≠ 0 ⟷ 0 < i
opaque symbol Ord_0_lt_iff (i : τ ι) :
  π (Ord i) → π (i ≠ empty ⇔ lt empty i) ≔
begin
  assume i hOi;
  refine ∧ᵢ (Ord_0_lt i hOi) (Ord_0_lt_iff_bwd i)
end;

// all_mem_imp_le: If every x < j satisfies x < i, then j ≤ i (because j ⊆ i)
opaque symbol all_mem_imp_le (i j : τ ι) :
  π (Ord i) → π (Ord j) →
  π (Ball j (λ x, x ∈ i)) →
  π (le j i) ≔
begin
  assume i j hOi hOj hall;
  // j ⊆ i
  have hsub : π (j ⊆ i) { assume x hxj; refine hall x hxj };
  refine subset_imp_le i j hsub hOi hOj
end;

// all_lt_imp_le: ⟦Ord(i); Ord(j); ⋀x. x<j ⟹ x<i⟧ ⟹ j ≤ i
opaque symbol all_lt_imp_le (i j : τ ι) :
  π (Ord i) → π (Ord j) → (Π (x : τ ι), π (lt x j) → π (lt x i)) → π (le j i) ≔
begin
  assume i j hi hj h;
  refine all_mem_imp_le i j hi hj _;
  assume x hx; refine ltD x i (h x (ltI x j hx hj))
end;


// lt_imp_0_lt: lt(j, i) → lt(0, i)   (Ord i derived from lt j i)
opaque symbol lt_imp_0_lt (i j : τ ι) :
  π (lt j i) → π (lt empty i) ≔
begin
  assume i j hji;
  have hOi : π (Ord i) { refine lt_Ord2 j i hji };
  have hle : π (le empty j) {
    have hOj : π (Ord j) { refine Ord_in_Ord i j hOi (ltD j i hji) };
    refine Ord_0_le j hOj };
  refine lt_trans1 empty j i hle hji
end;

// Ord_Union_succ_eq: Ord(i) → ⋃(succ(i)) = i
opaque symbol Ord_Union_succ_eq (i : τ ι) :
  π (Ord i) → π (Union (succ i) = i) ≔
begin
  assume i hOi;
  refine subset_antisym (Union (succ i)) i _ _
  { // ⋃(succ(i)) ⊆ i
    assume x hxU;
    have hbex : π (Bex (succ i) (λ B, x ∈ B)) { refine UnionE_bex x (succ i) hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBsi : π (B ∈ succ i) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    // B ∈ succ(i) means B = i ∨ B ∈ i
    have hdisj : π (B = i ∨ B ∈ i) { refine ∧ₑ₁ (succ_iff B i) hBsi };
    refine ∨ₑ hdisj _ _
    { assume heq; rewrite left heq; apply hxB }
    { assume hBi;
      // B ∈ i and Ord(i) → B ⊆ i
      have hBsub : π (B ⊆ i) { refine OrdmemD i B hBi hOi };
      refine hBsub x hxB } }
  { // i ⊆ ⋃(succ(i))
    assume x hxi;
    // x ∈ i and i ∈ succ(i), so x ∈ ⋃(succ(i))
    refine UnionI x i (succ i) hxi (succI1 i) }
end;

// Ord_Union_subset: Ord(i) → ⋃i ⊆ i
opaque symbol Ord_Union_subset (i : τ ι) :
  π (Ord i) → π (Union i ⊆ i) ≔
begin
  assume i hOi;
  refine Transset_iff_Union_subset_fwd i (Ord_is_Transset i hOi)
end;

// Ord_equality: Ord(i) → ⋃{succ(y) | y ∈ i} = i
// In Isabelle: (⋃y∈i. succ(y)) = i
// ⋃{succ(y) | y ∈ i} = Union(RepFun(i, succ))
opaque symbol Ord_equality (i : τ ι) :
  π (Ord i) → π (Union (RepFun i (λ y, succ y)) = i) ≔
begin
  assume i hOi;
  refine subset_antisym (Union (RepFun i (λ y, succ y))) i _ _
  { // (⋃y∈i. succ(y)) ⊆ i
    assume x hxU;
    have hbex : π (Bex (RepFun i (λ y, succ y)) (λ B, x ∈ B))
      { refine UnionE_bex x (RepFun i (λ y, succ y)) hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBR : π (B ∈ RepFun i (λ y, succ y)) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    // B ∈ RepFun(i, succ) means ∃a∈i. B = succ(a)
    have hbex2 : π (Bex i (λ a, B = succ a))
      { refine ∧ₑ₁ (RepFun_iff B i (λ y, succ y)) hBR };
    refine ∃ₑ hbex2 _;
    assume a ha;
    have haI : π (a ∈ i) { refine ∧ₑ₁ ha };
    have hBeq : π (B = succ a) { refine ∧ₑ₂ ha };
    // x ∈ B = succ(a), so x = a ∨ x ∈ a
    have hxsa : π (x ∈ succ a) { rewrite left hBeq; apply hxB };
    have hdisj : π (x = a ∨ x ∈ a) { refine ∧ₑ₁ (succ_iff x a) hxsa };
    refine ∨ₑ hdisj _ _
    { assume heq; rewrite heq; apply haI }
    { assume hxa;
      // x ∈ a, a ∈ i, Ord(i) → x ∈ i
      refine Ord_trans x a i hxa haI hOi } }
  { // i ⊆ (⋃y∈i. succ(y))
    assume x hxi;
    // x ∈ i, succ(x) ∈ RepFun(i, succ), x ∈ succ(x)
    have hsx : π (succ x ∈ RepFun i (λ y, succ y))
      { refine RepFunI x i (λ y, succ y) hxi };
    refine UnionI x (succ x) (RepFun i (λ y, succ y)) (succI1 x) hsx }
end;

// Memrel_mono: A ⊆ B → Memrel(A) ⊆ Memrel(B)
opaque symbol Memrel_mono (A B : τ ι) :
  π (A ⊆ B) → π (Memrel A ⊆ Memrel B) ≔
begin
  assume A B hAB z hz;
  refine ∃ₑ (∧ₑ₂ (MemrelD_h z A hz)) _;
  assume x hx;
  refine ∃ₑ hx _;
  assume y hy;
  have hzeq : π (z = Pair x y) { refine ∧ₑ₁ hy };
  have hm : π (x ∈ A ∧ y ∈ A ∧ x ∈ y)
    { refine MemrelD_conj x y A (ind_eq (eq_sym hzeq) (λ w, w ∈ Memrel A) hz) };
  rewrite hzeq;
  refine MemrelI x y B (∧ₑ₂ (∧ₑ₂ hm)) (hAB x (∧ₑ₁ hm)) (hAB y (∧ₑ₁ (∧ₑ₂ hm)))
end;

// zero_not_Limit: ¬ Limit(0)
opaque symbol zero_not_Limit : π (¬ (Limit empty)) ≔
begin
  assume hL;
  have h0 : π (empty ∈ empty) { refine ltD empty empty (Limit_has_0 empty hL) };
  refine not_mem_empty empty h0
end;

// Limit_has_1: Limit(i) → lt(succ(empty), i)
opaque symbol Limit_has_1 (i : τ ι) :
  π (Limit i) → π (lt (succ empty) i) ≔
begin
  assume i hL;
  have hOi : π (Ord i) { refine Limit_is_Ord i hL };
  have h0 : π (empty ∈ i) { refine ltD empty i (Limit_has_0 i hL) };
  refine ltI (succ empty) i (Limit_has_succ_mem i empty hL h0) hOi
end;

// succ_LimitE: Limit(succ(i)) ⟹ P   (succ is never a limit)
opaque symbol succ_LimitE (i : τ ι) (P : Prop) :
  π (Limit (succ i)) → π P ≔
begin
  assume i P hL;
  // i ∈ succ(i), so succ(i) ∈ succ(i) by Limit_has_succ_mem: contradiction
  have hi_in_si : π (i ∈ succ i) { refine succI1 i };
  have hsi_in_si : π (succ i ∈ succ i) { refine Limit_has_succ_mem (succ i) i hL hi_in_si };
  refine ⊥ₑ (mem_not_refl (succ i) hsi_in_si)
end;

// not_succ_Limit: ¬ Limit(succ(i))
opaque symbol not_succ_Limit (i : τ ι) :
  π (¬ (Limit (succ i))) ≔
begin
  assume i hL;
  refine succ_LimitE i ⊥ hL
end;

// Limit_le_succD: Limit(i) → le(i, succ(j)) → le(i, j)
opaque symbol Limit_le_succD (i j : τ ι) :
  π (Limit i) → π (le i (succ j)) → π (le i j) ≔
begin
  assume i j hL hle;
  have hOj : π (Ord j) { refine Ord_succD2 j (le_Ord2 i (succ j) hle) };
  refine ∨ₑ (leD_or i (succ j) hle) _ _
  { assume h;
    // i ∈ succ(j) means i = j ∨ i ∈ j
    have hdisj : π (i = j ∨ i ∈ j) { refine ∧ₑ₁ (succ_iff i j) h };
    refine ∨ₑ hdisj _ _
    { assume heq; refine le_eqI i j heq hOj }
    { assume hij; refine leI_mem i j hij hOj } }
  { assume heq;
    // i = succ(j) → Limit(succ(j)) → ⊥
    // heq : π (i = succ j)
    have hLsj : π (Limit (succ j)) { refine ind_eq (eq_sym heq) (λ w, Limit w) hL };
    refine succ_LimitE j (le i j) hLsj }
end;

// le0_iff: le(i, empty) ↔ i = empty
// Forward: le(i, 0) → i = 0
opaque symbol le0D (i : τ ι) :
  π (le i empty) → π (i = empty) ≔
begin
  assume i hle;
  refine ∨ₑ (leD_or i empty hle) _ _
  { assume h; refine ⊥ₑ (not_mem_empty i h) }
  { assume heq; apply heq }
end;

// Backward: i = 0 → le(i, 0)
opaque symbol le0I (i : τ ι) :
  π (i = empty) → π (le i empty) ≔
begin
  assume i heq;
  refine le_eqI i empty heq Ord_0
end;

// Un_upper1_le: Ord(i) → Ord(j) → le(i, i ∪ j)
opaque symbol Un_upper1_le (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (le i (Un i j)) ≔
begin
  assume i j hOi hOj;
  have hOij : π (Ord (Un i j)) { refine Ord_Un i j hOi hOj };
  refine subset_imp_le (Un i j) i (Un_upper1 i j) hOij hOi
end;

// Un_upper2_le: Ord(i) → Ord(j) → le(j, i ∪ j)
opaque symbol Un_upper2_le (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (le j (Un i j)) ≔
begin
  assume i j hOi hOj;
  have hOij : π (Ord (Un i j)) { refine Ord_Un i j hOi hOj };
  refine subset_imp_le (Un i j) j (Un_upper2 i j) hOij hOj
end;

// Transset_includes_domain: Transset(C) → A×B ⊆ C → b ∈ B → A ⊆ C
opaque symbol Transset_includes_domain (C A B : τ ι) (b : τ ι) :
  π (Transset C) → π (Sigma A (λ _, B) ⊆ C) → π (b ∈ B) → π (A ⊆ C) ≔
begin
  assume C A B b hTC hABC hbB;
  assume a haA;
  // Pair(a,b) ∈ A×B ⊆ C
  have hpAB : π (Pair a b ∈ Sigma A (λ _, B)) { refine SigmaI a b A (λ _, B) haA hbB };
  have hpC : π (Pair a b ∈ C) { refine hABC (Pair a b) hpAB };
  // Transset_Pair_D gives a ∈ C
  have hd : π (a ∈ C ∧ b ∈ C) { refine Transset_Pair_D C a b hTC hpC };
  refine ∧ₑ₁ hd
end;

// Transset_includes_range: Transset(C) → A×B ⊆ C → a ∈ A → B ⊆ C
opaque symbol Transset_includes_range (C A B : τ ι) (a : τ ι) :
  π (Transset C) → π (Sigma A (λ _, B) ⊆ C) → π (a ∈ A) → π (B ⊆ C) ≔
begin
  assume C A B a hTC hABC haA;
  assume b hbB;
  have hpAB : π (Pair a b ∈ Sigma A (λ _, B)) { refine SigmaI a b A (λ _, B) haA hbB };
  have hpC : π (Pair a b ∈ C) { refine hABC (Pair a b) hpAB };
  have hd : π (a ∈ C ∧ b ∈ C) { refine Transset_Pair_D C a b hTC hpC };
  refine ∧ₑ₂ hd
end;

// Transset_iff_Union_succ: Transset(A) ↔ ⋃(succ(A)) = A
// Forward: Transset(A) → ⋃(succ(A)) = A
opaque symbol Transset_iff_Union_succ_fwd (A : τ ι) :
  π (Transset A) → π (Union (succ A) = A) ≔
begin
  assume A hTA;
  refine subset_antisym (Union (succ A)) A _ _
  { // ⋃(succ(A)) ⊆ A
    assume x hxU;
    have hbex : π (Bex (succ A) (λ B, x ∈ B)) { refine UnionE_bex x (succ A) hxU };
    refine ∃ₑ hbex _;
    assume B hB;
    have hBsA : π (B ∈ succ A) { refine ∧ₑ₁ hB };
    have hxB : π (x ∈ B) { refine ∧ₑ₂ hB };
    have hdisj : π (B = A ∨ B ∈ A) { refine ∧ₑ₁ (succ_iff B A) hBsA };
    refine ∨ₑ hdisj _ _
    { assume heq;
      refine ind_eq (eq_sym heq) (λ w, x ∈ w) hxB }
    { assume hBA;
      have hBsub : π (B ⊆ A) { refine TranssetD A B hTA hBA };
      refine hBsub x hxB } }
  { // A ⊆ ⋃(succ(A))
    assume x hxA;
    // x ∈ A and A ∈ succ(A)
    refine UnionI x A (succ A) hxA (succI1 A) }
end;

// Backward: ⋃(succ(A)) = A → Transset(A)
opaque symbol Transset_iff_Union_succ_bwd (A : τ ι) :
  π (Union (succ A) = A) → π (Transset A) ≔
begin
  assume A heq;
  // Transset(A): ∀x∈A. x ⊆ A
  rewrite Transset_def;
  assume x hxA;
  assume z hzx;
  // z ∈ x, x ∈ A, so x ∈ succ(A) (by succI2). Also z ∈ x ∈ succ(A).
  // So z ∈ ⋃(succ(A)) = A.
  have hxsA : π (x ∈ succ A) { refine succI2 x A hxA };
  have hzU : π (z ∈ Union (succ A)) { refine UnionI z x (succ A) hzx hxsA };
  // ⋃(succ(A)) = A, so z ∈ A
  refine ind_eq (eq_sym heq) (λ w, z ∈ w) hzU
end;

// Transset_iff_Union_succ: Transset(A) ⟷ ⋃(succ(A)) = A
opaque symbol Transset_iff_Union_succ (A : τ ι) :
  π (Transset A ⇔ Union (succ A) = A) ≔
begin
  assume A;
  refine ∧ᵢ (Transset_iff_Union_succ_fwd A) (Transset_iff_Union_succ_bwd A)
end;

// Transset_Memrel_iff: Transset(A) → Pair(a,b) ∈ Memrel(A) ↔ a ∈ b ∧ b ∈ A
opaque symbol Transset_Memrel_iff_fwd (A a b : τ ι) :
  π (Transset A) → π (Pair a b ∈ Memrel A) → π (a ∈ b ∧ b ∈ A) ≔
begin
  assume A a b hTA hm;
  have h : π (a ∈ A ∧ b ∈ A ∧ a ∈ b) { refine MemrelD_conj a b A hm };
  have hab : π (a ∈ b) { refine ∧ₑ₂ (∧ₑ₂ h) };
  have hbA : π (b ∈ A) { refine ∧ₑ₁ (∧ₑ₂ h) };
  apply ∧ᵢ hab hbA
end;

opaque symbol Transset_Memrel_iff_bwd (A a b : τ ι) :
  π (Transset A) → π (a ∈ b) → π (b ∈ A) → π (Pair a b ∈ Memrel A) ≔
begin
  assume A a b hTA hab hbA;
  // a ∈ b ∈ A, Transset(A) → b ⊆ A → a ∈ A
  have hbsub : π (b ⊆ A) { refine TranssetD A b hTA hbA };
  have haA : π (a ∈ A) { refine hbsub a hab };
  refine MemrelI a b A hab haA hbA
end;

// Transset_Memrel_iff: Transset(A) ⟹ ⟨a,b⟩ ∈ Memrel(A) ⟷ a∈b ∧ b∈A
opaque symbol Transset_Memrel_iff (A a b : τ ι) :
  π (Transset A) → π (Pair a b ∈ Memrel A ⇔ (a ∈ b ∧ b ∈ A)) ≔
begin
  assume A a b hTA;
  apply ∧ᵢ
  { assume h; refine Transset_Memrel_iff_fwd A a b hTA h }
  { assume h; refine Transset_Memrel_iff_bwd A a b hTA (∧ₑ₁ h) (∧ₑ₂ h) }
end;

// trans_Memrel: Ord(i) → trans(Memrel(i))
opaque symbol trans_Memrel (i : τ ι) :
  π (Ord i) → π (trans (Memrel i)) ≔
begin
  assume i hOi;
  refine transI (Memrel i) _;
  assume a b c hab hbc;
  // Decompose Pair(a,b) ∈ Memrel(i): gives a ∈ i ∧ b ∈ i ∧ a ∈ b
  have heab : π (a ∈ i ∧ b ∈ i ∧ a ∈ b) { refine MemrelD_conj a b i hab };
  have haai : π (a ∈ i) { refine ∧ₑ₁ heab };
  have habi : π (b ∈ i) { refine ∧ₑ₁ (∧ₑ₂ heab) };
  have habm : π (a ∈ b) { refine ∧ₑ₂ (∧ₑ₂ heab) };
  // Decompose Pair(b,c) ∈ Memrel(i): gives b ∈ i ∧ c ∈ i ∧ b ∈ c
  have hebc : π (b ∈ i ∧ c ∈ i ∧ b ∈ c) { refine MemrelD_conj b c i hbc };
  have hci : π (c ∈ i) { refine ∧ₑ₁ (∧ₑ₂ hebc) };
  have hbcm : π (b ∈ c) { refine ∧ₑ₂ (∧ₑ₂ hebc) };
  // Ord(i) → c ∈ i → Transset(c)
  have hTc : π (Transset c) { refine Ord_contains_Transset i c hOi hci };
  // Transset(c) → b ∈ c → b ⊆ c → a ∈ b → a ∈ c
  have hbsc : π (b ⊆ c) { refine TranssetD c b hTc hbcm };
  have hac : π (a ∈ c) { refine hbsc a habm };
  // Build Pair(a,c) ∈ Memrel(i)
  refine MemrelI a c i hac haai hci
end;

// ===========================================================================
// trans_induct3: Three-way transfinite induction (0 / succ / limit)
// ===========================================================================

// trans_induct3: Ord(i) → P(0) → (∀x. Ord(x) → P(x) → P(succ(x)))
//   → (∀x. Limit(x) → Ball(x,P) → P(x)) → P(i)
opaque symbol trans_induct3 (i : τ ι) (P : τ ι → Prop) :
  π (Ord i) →
  π (P empty) →
  (Π (x : τ ι), π (Ord x) → π (P x) → π (P (succ x))) →
  (Π (x : τ ι), π (Limit x) → (Π (y : τ ι), π (y ∈ x) → π (P y)) → π (P x)) →
  π (P i) ≔
begin
  assume i P hOi hP0 hPsucc hPlim;
  // Use trans_induct: Ord(i) → (∀x. Ord(x) → Ball(x,P) → P(x)) → P(i)
  refine trans_induct i P hOi _;
  // Need: ∀x. Ord(x) → Ball(x,P) → P(x)
  assume x hOx hBall;
  // Case split on x using Ord_cases_bex
  refine Ord_cases_bex x (P x) hOx _ _ _
  { // Case x = 0
    assume heq;
    refine ind_eq heq (λ w, P w) hP0 }
  { // Case x = succ(j) for some j ∈ x with Ord(j)
    assume hbex;
    // hbex : Bex x (λ j, Ord j ∧ x = succ j)
    refine ∃ₑ hbex _;
    assume j hj;
    have hjx : π (j ∈ x) { refine ∧ₑ₁ hj };
    have hOj : π (Ord j) { refine ∧ₑ₁ (∧ₑ₂ hj) };
    have hxeq : π (x = succ j) { refine ∧ₑ₂ (∧ₑ₂ hj) };
    // P(j) from Ball(x, P) since j ∈ x
    have hPj : π (P j) { refine hBall j hjx };
    // P(succ(j)) from the successor case
    have hPsj : π (P (succ j)) { refine hPsucc j hOj hPj };
    // x = succ(j), so P(x) = P(succ(j))
    refine ind_eq hxeq (λ w, P w) hPsj }
  { // Case Limit(x)
    assume hLx;
    // Ball(x, P) gives us P(y) for all y ∈ x
    refine hPlim x hLx (λ y hy, hBall y hy) }
end;

// ⟦Ord i; Ord j⟧ ⟹ succ(i ∪ j) = succ(i) ∪ succ(j)   (Un = max on ordinals)
opaque symbol succ_Un_distrib (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (succ (Un i j) = Un (succ i) (succ j)) ≔
begin
  assume i j hOi hOj;
  have hjssj : π (j ⊆ succ j) { assume c hc; refine succI2 c j hc };
  have hissi : π (i ⊆ succ i) { assume c hc; refine succI2 c i hc };
  refine ∨ₑ (Ord_linear i j hOi hOj) _ _
  { assume hij;
    have heqij : π (Un i j = j)
      { refine subset_antisym (Un i j) j
          (Un_least i j j (OrdmemD j i hij hOj) (subset_refl j)) (Un_upper2 i j) };
    have heqsucc : π (Un (succ i) (succ j) = succ j)
      { refine subset_antisym (Un (succ i) (succ j)) (succ j)
          (Un_least (succ i) (succ j) (succ j)
            (subset_trans (succ i) j (succ j) (Ord_succ_subsetI i j hij hOj) hjssj)
            (subset_refl (succ j)))
          (Un_upper2 (succ i) (succ j)) };
    refine eq_trans (feq succ heqij) (eq_sym heqsucc) }
  { assume hrest;
    refine ∨ₑ hrest _ _
    { assume heq; rewrite heq;
      rewrite (Un_absorb j); rewrite (Un_absorb (succ j)); reflexivity }
    { assume hji;
      have heqij : π (Un i j = i)
        { refine subset_antisym (Un i j) i
            (Un_least i j i (subset_refl i) (OrdmemD i j hji hOi)) (Un_upper1 i j) };
      have heqsucc : π (Un (succ i) (succ j) = succ i)
        { refine subset_antisym (Un (succ i) (succ j)) (succ i)
            (Un_least (succ i) (succ j) (succ i) (subset_refl (succ i))
              (subset_trans (succ j) i (succ i) (Ord_succ_subsetI j i hji hOi) hissi))
            (Un_upper1 (succ i) (succ j)) };
      refine eq_trans (feq succ heqij) (eq_sym heqsucc) } }
end;


// ===========================================================================
// Completeness pass: the remaining facts of Ordinal.thy, in Isabelle's order
// ===========================================================================

// ---------------------------------------------------------------------------
// Port-internal helpers standing in for upstream (ZF_Base / equalities) facts
// that are not (yet) ported there.  Private + `_h`, statements as in Isabelle.
// ---------------------------------------------------------------------------

// Isabelle ZF_Base Union_upper: B∈A ⟹ B ⊆ ⋃(A)
private opaque symbol Union_upper_h (B A : τ ι) :
  π (B ∈ A) → π (B ⊆ Union A) ≔
begin
  assume B A hB x hx;
  refine UnionI x B A hx hB
end;

// Isabelle ZF_Base Union_least: (⋀x. x∈A ⟹ x ⊆ C) ⟹ ⋃(A) ⊆ C
private opaque symbol Union_least_h (A C : τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (x ⊆ C)) → π (Union A ⊆ C) ≔
begin
  assume A C h z hz;
  refine ∃ₑ (UnionE_bex z A hz) _;
  assume B hB;
  refine h B (∧ₑ₁ hB) z (∧ₑ₂ hB)
end;

// Isabelle ZF_Base UN_upper: a∈A ⟹ B(a) ⊆ (⋃x∈A. B(x))
private opaque symbol UN_upper_h (a A : τ ι) (B : τ ι → τ ι) :
  π (a ∈ A) → π (B a ⊆ Union (RepFun A B)) ≔
begin
  assume a A B ha z hz;
  refine UnionI z (B a) (RepFun A B) hz (RepFunI a A B ha)
end;

// Isabelle ZF_Base UN_least: (⋀x. x∈A ⟹ B(x) ⊆ C) ⟹ (⋃x∈A. B(x)) ⊆ C
private opaque symbol UN_least_h (A C : τ ι) (B : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (B x ⊆ C)) → π (Union (RepFun A B) ⊆ C) ≔
begin
  assume A C B h;
  refine Union_least_h (RepFun A B) C _;
  assume S hS;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff S A B) hS) _;
  assume x hx;
  rewrite (∧ₑ₂ hx);
  refine h x (∧ₑ₁ hx)
end;

// Isabelle equalities subset_Un_iff: A ⊆ B ⟷ A ∪ B = B
private opaque symbol subset_Un_iff_h (A B : τ ι) :
  π (A ⊆ B ⇔ Un A B = B) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine subset_antisym (Un A B) B
      (Un_least A B B h (subset_refl B)) (Un_upper2 A B) }
  { assume heq x hx;
    refine ind_eq (eq_sym heq) (λ w, x ∈ w) (UnI1 x A B hx) }
end;

// Isabelle equalities subset_Un_iff2: A ⊆ B ⟷ B ∪ A = B
private opaque symbol subset_Un_iff2_h (A B : τ ι) :
  π (A ⊆ B ⇔ Un B A = B) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine subset_antisym (Un B A) B
      (Un_least B A B (subset_refl B) h) (Un_upper1 B A) }
  { assume heq x hx;
    refine ind_eq (eq_sym heq) (λ w, x ∈ w) (UnI2 x B A hx) }
end;

// Isabelle equalities subset_Int_iff: A ⊆ B ⟷ A ∩ B = A
private opaque symbol subset_Int_iff_h (A B : τ ι) :
  π (A ⊆ B ⇔ Int A B = A) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine subset_antisym (Int A B) A
      (Int_lower1 A B) (Int_greatest A B A (subset_refl A) h) }
  { assume heq x hx;
    have hx' : π (x ∈ Int A B) { refine ind_eq heq (λ w, x ∈ w) hx };
    refine IntD2 x A B hx' }
end;

// Isabelle equalities subset_Int_iff2: A ⊆ B ⟷ B ∩ A = A
private opaque symbol subset_Int_iff2_h (A B : τ ι) :
  π (A ⊆ B ⇔ Int B A = A) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine subset_antisym (Int B A) A
      (Int_lower2 B A) (Int_greatest B A A h (subset_refl A)) }
  { assume heq x hx;
    have hx' : π (x ∈ Int B A) { refine ind_eq heq (λ w, x ∈ w) hx };
    refine IntD1 x B A hx' }
end;

// ---------------------------------------------------------------------------
// Rules for Transset: closure under indexed unions / intersections
// ---------------------------------------------------------------------------

// Transset_UN: (⋀x. x ∈ A ⟹ Transset(B(x))) ⟹ Transset(⋃x∈A. B(x))
opaque symbol Transset_UN (A : τ ι) (B : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (Transset (B x))) →
  π (Transset (Union (RepFun A B))) ≔
begin
  assume A B hB;
  refine Transset_Union_family (RepFun A B) _;
  assume z hz;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff z A B) hz) _;
  assume x hx;
  rewrite (∧ₑ₂ hx);
  refine hB x (∧ₑ₁ hx)
end;

// Transset_INT: (⋀x. x ∈ A ⟹ Transset(B(x))) ⟹ Transset(⋂x∈A. B(x))
opaque symbol Transset_INT (A : τ ι) (B : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (Transset (B x))) →
  π (Transset (Inter (RepFun A B))) ≔
begin
  assume A B hB;
  refine Transset_Inter_family (RepFun A B) _;
  assume z hz;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff z A B) hz) _;
  assume x hx;
  rewrite (∧ₑ₂ hx);
  refine hB x (∧ₑ₁ hx)
end;

// ---------------------------------------------------------------------------
// Lemmas for ordinals / the construction of ordinals
// ---------------------------------------------------------------------------

// Ord_in_Ord': ⟦j∈i; Ord(i)⟧ ⟹ Ord(j)
opaque symbol Ord_in_Ord' (j i : τ ι) :
  π (j ∈ i) → π (Ord i) → π (Ord j) ≔
begin
  assume j i hji hOi;
  refine Ord_in_Ord i j hOi hji
end;

// Ord_1 (Isabelle: lemmas Ord_1 = Ord_0 [THEN Ord_succ]): Ord(1)
opaque symbol Ord_1 : π (Ord (succ empty)) ≔
begin
  refine Ord_succ empty Ord_0
end;

// Ord_succ_iff: Ord(succ(i)) ⟷ Ord(i)
opaque symbol Ord_succ_iff (i : τ ι) : π (Ord (succ i) ⇔ Ord i) ≔
begin
  assume i;
  refine ∧ᵢ (Ord_succD i) (Ord_succ i)
end;

// ON_class: there is no set of all ordinals
opaque symbol ON_class (X : τ ι) : π (¬ (`∀ (i : τ ι), i ∈ X ⇔ Ord i)) ≔
begin
  assume X hX;
  have hTX : π (Transset X) {
    refine TranssetI X _;
    assume x hxX y hyx;
    have hOx : π (Ord x) { refine ∧ₑ₁ (hX x) hxX };
    refine ∧ₑ₂ (hX y) (Ord_in_Ord x y hOx hyx) };
  have hOX : π (Ord X) {
    refine OrdI X hTX _;
    assume x hxX;
    refine Ord_is_Transset x (∧ₑ₁ (hX x) hxX) };
  refine mem_not_refl X (∧ₑ₂ (hX X) hOX)
end;

// ---------------------------------------------------------------------------
// < is 'less than' for ordinals
// ---------------------------------------------------------------------------

// lt0E (Isabelle: lemmas lt0E = not_lt0 [THEN notE]): i<0 ⟹ R
opaque symbol lt0E (i : τ ι) (R : Prop) : π (lt i empty) → π R ≔
begin
  assume i R h;
  refine ⊥ₑ (not_lt0 i h)
end;

// lt_asym (Isabelle: lemmas lt_asym = lt_not_sym [THEN swap]):
// ⟦i<j; ¬P ⟹ j<i⟧ ⟹ P
opaque symbol lt_asym (i j : τ ι) (P : Prop) :
  π (lt i j) → (π (¬ P) → π (lt j i)) → π P ≔
begin
  assume i j P hij h;
  refine ¬¬ₑ P _;
  assume hnP;
  refine lt_not_sym i j hij (h hnP)
end;

// le_iff: i ≤ j ⟷ i<j | (i=j ∧ Ord(j))
opaque symbol le_iff (i j : τ ι) : π (le i j ⇔ (lt i j ∨ (i = j ∧ Ord j))) ≔
begin
  assume i j;
  apply ∧ᵢ
  { assume h;
    have hOj : π (Ord j) { refine le_Ord2 i j h };
    refine ∨ₑ (leD_or i j h) _ _
    { assume hij; refine ∨ᵢ₁ (ltI i j hij hOj) }
    { assume he; refine ∨ᵢ₂ (∧ᵢ he hOj) } }
  { assume h;
    refine ∨ₑ h _ _
    { assume hij; refine leI_mem i j (ltD i j hij) (lt_Ord2 i j hij) }
    { assume h2; refine le_eqI i j (∧ₑ₁ h2) (∧ₑ₂ h2) } }
end;

// le_refl_iff: i ≤ i ⟷ Ord(i)
opaque symbol le_refl_iff (i : τ ι) : π (le i i ⇔ Ord i) ≔
begin
  assume i;
  apply ∧ᵢ
  { assume h; refine le_Ord2 i i h }
  { assume h; refine le_refl i h }
end;

// leCI: (¬ (i=j ∧ Ord(j)) ⟹ i<j) ⟹ i ≤ j
opaque symbol leCI (i j : τ ι) :
  (π (¬ (i = j ∧ Ord j)) → π (lt i j)) → π (le i j) ≔
begin
  assume i j h;
  refine ∨ₑ (em (i = j ∧ Ord j)) _ _
  { assume h2; refine le_eqI i j (∧ₑ₁ h2) (∧ₑ₂ h2) }
  { assume h2;
    have hij : π (lt i j) { refine h h2 };
    refine leI_mem i j (ltD i j hij) (lt_Ord2 i j hij) }
end;

// le0_iff: i ≤ 0 ⟷ i=0
opaque symbol le0_iff (i : τ ι) : π (le i empty ⇔ i = empty) ≔
begin
  assume i;
  refine ∧ᵢ (le0D i) (le0I i)
end;

// ---------------------------------------------------------------------------
// Natural deduction rules for Memrel
// ---------------------------------------------------------------------------

// Memrel_0: Memrel(0) = 0
opaque symbol Memrel_0 : π (Memrel empty = empty) ≔
begin
  refine equals0I (Memrel empty) _;
  assume z hz;
  refine ∃ₑ (SigmaD z empty (λ _, empty) (Memrel_type empty z hz)) _;
  assume x hx;
  refine not_mem_empty x (∧ₑ₁ hx)
end;

// Memrel_1: Memrel(1) = 0
opaque symbol Memrel_1 : π (Memrel (succ empty) = empty) ≔
begin
  refine equals0I (Memrel (succ empty)) _;
  assume z hz;
  refine ∃ₑ (SigmaD z (succ empty) (λ _, succ empty) (Memrel_type (succ empty) z hz)) _;
  assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  have hzeq : π (z = Pair x y) { refine ∧ₑ₂ hy };
  have hm : π (x ∈ succ empty ∧ y ∈ succ empty ∧ x ∈ y)
    { refine MemrelD_conj x y (succ empty)
        (ind_eq (eq_sym hzeq) (λ w, w ∈ Memrel (succ empty)) hz) };
  refine ∨ₑ (∧ₑ₁ (succ_iff y empty) (∧ₑ₁ hy)) _ _
  { assume hy0;
    refine not_mem_empty x (ind_eq (eq_sym hy0) (λ w, x ∈ w) (∧ₑ₂ (∧ₑ₂ hm))) }
  { assume hy0; refine not_mem_empty y hy0 }
end;

// relation_Memrel: relation(Memrel(A))
opaque symbol relation_Memrel (A : τ ι) : π (relation (Memrel A)) ≔
begin
  assume A;
  rewrite relation_def;
  assume z hz;
  refine ∃ₑ (SigmaD z A (λ _, A) (Memrel_type A z hz)) _;
  assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  refine ∃ᵢ x (∃ᵢ y (∧ₑ₂ hy))
end;

// Transset_trans_Memrel: ∀j∈i. Transset(j) ⟹ trans(Memrel(i))
opaque symbol Transset_trans_Memrel (i : τ ι) :
  π (Ball i (λ j, Transset j)) → π (trans (Memrel i)) ≔
begin
  assume i hT;
  refine transI (Memrel i) _;
  assume a b c hab hbc;
  have heab : π (a ∈ i ∧ b ∈ i ∧ a ∈ b) { refine MemrelD_conj a b i hab };
  have hebc : π (b ∈ i ∧ c ∈ i ∧ b ∈ c) { refine MemrelD_conj b c i hbc };
  have hci : π (c ∈ i) { refine ∧ₑ₁ (∧ₑ₂ hebc) };
  have hbsc : π (b ⊆ c) { refine TranssetD c b (hT c hci) (∧ₑ₂ (∧ₑ₂ hebc)) };
  refine MemrelI a c i (hbsc a (∧ₑ₂ (∧ₑ₂ heab))) (∧ₑ₁ heab) hci
end;

// ---------------------------------------------------------------------------
// Transfinite induction
// ---------------------------------------------------------------------------

// Transset_induct: epsilon induction over a transitive set
opaque symbol Transset_induct (i k : τ ι) (P : τ ι → Prop) :
  π (i ∈ k) → π (Transset k) →
  (Π x : τ ι, π (x ∈ k) → π (Ball x (λ y, P y)) → π (P x)) →
  π (P i) ≔
begin
  assume i k P hik hTk hstep;
  have h : π (i ∈ k ⇒ P i) {
    refine wf_induct (Memrel k) (λ x, x ∈ k ⇒ P x) i (wf_Memrel k) _;
    assume x hIH hxk;
    refine hstep x hxk _;
    assume y hyx;
    have hyk : π (y ∈ k) { refine TranssetD k x hTk hxk y hyx };
    refine hIH y (MemrelI y x k hyx hyk hxk) hyk };
  refine h hik
end;

// Ord_induct: induction over an ordinal
opaque symbol Ord_induct (i k : τ ι) (P : τ ι → Prop) :
  π (i ∈ k) → π (Ord k) →
  (Π x : τ ι, π (x ∈ k) → (Π y : τ ι, π (y ∈ x) → π (P y)) → π (P x)) →
  π (P i) ≔
begin
  assume i k P hik hOk hstep;
  refine Transset_induct i k P hik (Ord_is_Transset k hOk) _;
  assume x hxk hB;
  refine hstep x hxk hB
end;

// ---------------------------------------------------------------------------
// < is a linear ordering on the ordinals
// ---------------------------------------------------------------------------

// Ord_linear_lt: the trichotomy law  (obtains lt | eq | gt)
opaque symbol Ord_linear_lt (i j : τ ι) (P : Prop) :
  π (Ord i) → π (Ord j) →
  (π (lt i j) → π P) → (π (i = j) → π P) → (π (lt j i) → π P) → π P ≔
begin
  assume i j P hOi hOj hlt heq hgt;
  refine ∨ₑ (Ord_linear i j hOi hOj) _ _
  { assume h; refine hlt (ltI i j h hOj) }
  { assume h;
    refine ∨ₑ h _ _
    { assume he; refine heq he }
    { assume h2; refine hgt (ltI j i h2 hOi) } }
end;

// Ord_linear2  (obtains lt | ge)
opaque symbol Ord_linear2 (i j : τ ι) (P : Prop) :
  π (Ord i) → π (Ord j) →
  (π (lt i j) → π P) → (π (le j i) → π P) → π P ≔
begin
  assume i j P hOi hOj hlt hge;
  refine Ord_linear_lt i j P hOi hOj hlt _ _
  { assume he; refine hge (le_eqI j i (eq_sym he) hOi) }
  { assume h; refine hge (leI_mem j i (ltD j i h) hOi) }
end;

// Ord_linear_le  (obtains le | ge)
opaque symbol Ord_linear_le (i j : τ ι) (P : Prop) :
  π (Ord i) → π (Ord j) →
  (π (le i j) → π P) → (π (le j i) → π P) → π P ≔
begin
  assume i j P hOi hOj hle hge;
  refine Ord_linear_lt i j P hOi hOj _ _ _
  { assume h; refine hle (leI_mem i j (ltD i j h) hOj) }
  { assume he; refine hle (le_eqI i j he hOj) }
  { assume h; refine hge (leI_mem j i (ltD j i h) hOi) }
end;

// ---------------------------------------------------------------------------
// Some rewrite rules for <, ≤
// ---------------------------------------------------------------------------

// Ord_mem_iff_lt: Ord(j) ⟹ i∈j ⟷ i<j
opaque symbol Ord_mem_iff_lt (i j : τ ι) : π (Ord j) → π (i ∈ j ⇔ lt i j) ≔
begin
  assume i j hOj;
  apply ∧ᵢ
  { assume h; refine ltI i j h hOj }
  { assume h; refine ltD i j h }
end;

// not_lt_iff_le: ⟦Ord(i); Ord(j)⟧ ⟹ ¬ i<j ⟷ j ≤ i
opaque symbol not_lt_iff_le (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (¬ (lt i j) ⇔ le j i) ≔
begin
  assume i j hOi hOj;
  apply ∧ᵢ
  { assume h; refine not_lt_imp_le_ord i j hOi hOj h }
  { assume h; refine le_imp_not_lt i j h }
end;

// not_le_iff_lt: ⟦Ord(i); Ord(j)⟧ ⟹ ¬ i ≤ j ⟷ j<i
opaque symbol not_le_iff_lt (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (¬ (le i j) ⇔ lt j i) ≔
begin
  assume i j hOi hOj;
  apply ∧ᵢ
  { assume h;
    refine ¬¬ₑ (lt j i) _;
    assume hn;
    refine h (not_lt_imp_le_ord j i hOj hOi hn) }
  { assume h hle; refine le_imp_not_lt j i hle h }
end;

// ---------------------------------------------------------------------------
// Results about less-than or equals
// ---------------------------------------------------------------------------

// zero_le_succ_iff: 0 ≤ succ(x) ⟷ Ord(x)
opaque symbol zero_le_succ_iff (x : τ ι) : π (le empty (succ x) ⇔ Ord x) ≔
begin
  assume x;
  apply ∧ᵢ
  { assume h; refine Ord_succD x (le_Ord2 empty (succ x) h) }
  { assume h; refine Ord_0_le (succ x) (Ord_succ x h) }
end;

// le_subset_iff: j ≤ i ⟷ j ⊆ i ∧ Ord(i) ∧ Ord(j)
opaque symbol le_subset_iff (j i : τ ι) :
  π (le j i ⇔ (j ⊆ i ∧ Ord i ∧ Ord j)) ≔
begin
  assume j i;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ (le_imp_subset j i h) (∧ᵢ (le_Ord2 j i h) (lt_Ord j (succ i) h)) }
  { assume h;
    refine subset_imp_le i j (∧ₑ₁ h) (∧ₑ₁ (∧ₑ₂ h)) (∧ₑ₂ (∧ₑ₂ h)) }
end;

// le_succ_iff: i ≤ succ(j) ⟷ i ≤ j | i=succ(j) ∧ Ord(i)
opaque symbol le_succ_iff (i j : τ ι) :
  π (le i (succ j) ⇔ (le i j ∨ (i = succ j ∧ Ord i))) ≔
begin
  assume i j;
  apply ∧ᵢ
  { assume h;
    have hOsj : π (Ord (succ j)) { refine le_Ord2 i (succ j) h };
    refine ∨ₑ (leD_or i (succ j) h) _ _
    { assume hm; refine ∨ᵢ₁ (ltI i (succ j) hm hOsj) }
    { assume he; refine ∨ᵢ₂ (∧ᵢ he (ind_eq he (λ w, Ord w) hOsj)) } }
  { assume h;
    refine ∨ₑ h _ _
    { assume hle;
      have hOj : π (Ord j) { refine le_Ord2 i j hle };
      refine leI_mem i (succ j) (ltD i (succ j) hle) (Ord_succ j hOj) }
    { assume h2;
      have hOsj : π (Ord (succ j))
        { refine ind_eq (eq_sym (∧ₑ₁ h2)) (λ w, Ord w) (∧ₑ₂ h2) };
      refine le_eqI i (succ j) (∧ₑ₁ h2) hOsj } }
end;

// ---------------------------------------------------------------------------
// Transitivity laws
// ---------------------------------------------------------------------------

// succ_le_iff: succ(i) ≤ j ⟷ i<j
opaque symbol succ_le_iff (i j : τ ι) : π (le (succ i) j ⇔ lt i j) ≔
begin
  assume i j;
  apply ∧ᵢ
  { assume h; refine succ_leE i j h }
  { assume h; refine succ_leI_mem i j (lt_Ord2 i j h) (ltD i j h) }
end;

// succ_le_imp_le: succ(i) ≤ succ(j) ⟹ i ≤ j
opaque symbol succ_le_imp_le (i j : τ ι) :
  π (le (succ i) (succ j)) → π (le i j) ≔
begin
  assume i j h;
  refine succ_leE i (succ j) h
end;

// lt_subset_trans: ⟦i ⊆ j; j<k; Ord(i)⟧ ⟹ i<k
opaque symbol lt_subset_trans (i j k : τ ι) :
  π (i ⊆ j) → π (lt j k) → π (Ord i) → π (lt i k) ≔
begin
  assume i j k hij hjk hOi;
  refine lt_trans1 i j k (subset_imp_le j i hij (lt_Ord j k hjk) hOi) hjk
end;

// succ_lt_iff: succ(i) < j ⟷ i<j ∧ succ(i) ≠ j
opaque symbol succ_lt_iff (i j : τ ι) :
  π (lt (succ i) j ⇔ (lt i j ∧ succ i ≠ j)) ≔
begin
  assume i j;
  apply ∧ᵢ
  { assume h;
    have hOi : π (Ord i) { refine Ord_succD i (lt_Ord (succ i) j h) };
    refine ∧ᵢ (lt_trans i (succ i) j (lt_succ i hOi) h) _;
    assume he;
    refine lt_irrefl_neg j (ind_eq (eq_sym he) (λ w, lt w j) h) }
  { assume h;
    have hij : π (lt i j) { refine ∧ₑ₁ h };
    have hOj : π (Ord j) { refine lt_Ord2 i j hij };
    refine ∨ₑ (leD_or (succ i) j (succ_leI_mem i j hOj (ltD i j hij))) _ _
    { assume hm; refine ltI (succ i) j hm hOj }
    { assume he; refine ⊥ₑ ((∧ₑ₂ h) he) } }
end;

// ---------------------------------------------------------------------------
// Union and intersection
// ---------------------------------------------------------------------------

// Un_least_lt: ⟦i<k; j<k⟧ ⟹ i ∪ j < k
opaque symbol Un_least_lt (i j k : τ ι) :
  π (lt i k) → π (lt j k) → π (lt (Un i j) k) ≔
begin
  assume i j k hik hjk;
  refine Ord_linear_le i j (lt (Un i j) k) (lt_Ord i k hik) (lt_Ord j k hjk) _ _
  { assume hle;
    rewrite (∧ₑ₁ (subset_Un_iff_h i j) (le_imp_subset i j hle));
    refine hjk }
  { assume hle;
    rewrite (∧ₑ₁ (subset_Un_iff2_h j i) (le_imp_subset j i hle));
    refine hik }
end;

// Un_least_lt_iff: ⟦Ord(i); Ord(j)⟧ ⟹ i ∪ j < k ⟷ i<k ∧ j<k
opaque symbol Un_least_lt_iff (i j k : τ ι) :
  π (Ord i) → π (Ord j) → π (lt (Un i j) k ⇔ (lt i k ∧ lt j k)) ≔
begin
  assume i j k hOi hOj;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ (lt_trans1 i (Un i j) k (Un_upper1_le i j hOi hOj) h)
              (lt_trans1 j (Un i j) k (Un_upper2_le i j hOi hOj) h) }
  { assume h; refine Un_least_lt i j k (∧ₑ₁ h) (∧ₑ₂ h) }
end;

// Un_least_mem_iff: ⟦Ord(i); Ord(j); Ord(k)⟧ ⟹ i ∪ j ∈ k ⟷ i∈k ∧ j∈k
opaque symbol Un_least_mem_iff (i j k : τ ι) :
  π (Ord i) → π (Ord j) → π (Ord k) → π (Un i j ∈ k ⇔ (i ∈ k ∧ j ∈ k)) ≔
begin
  assume i j k hOi hOj hOk;
  apply ∧ᵢ
  { assume h;
    have h2 : π (lt i k ∧ lt j k)
      { refine ∧ₑ₁ (Un_least_lt_iff i j k hOi hOj) (ltI (Un i j) k h hOk) };
    refine ∧ᵢ (ltD i k (∧ₑ₁ h2)) (ltD j k (∧ₑ₂ h2)) }
  { assume h;
    refine ltD (Un i j) k
      (Un_least_lt i j k (ltI i k (∧ₑ₁ h) hOk) (ltI j k (∧ₑ₂ h) hOk)) }
end;

// Int_greatest_lt: ⟦i<k; j<k⟧ ⟹ i ∩ j < k
opaque symbol Int_greatest_lt (i j k : τ ι) :
  π (lt i k) → π (lt j k) → π (lt (Int i j) k) ≔
begin
  assume i j k hik hjk;
  refine Ord_linear_le i j (lt (Int i j) k) (lt_Ord i k hik) (lt_Ord j k hjk) _ _
  { assume hle;
    rewrite (∧ₑ₁ (subset_Int_iff_h i j) (le_imp_subset i j hle));
    refine hik }
  { assume hle;
    rewrite (∧ₑ₁ (subset_Int_iff2_h j i) (le_imp_subset j i hle));
    refine hjk }
end;

// Ord_Un_if: ⟦Ord(i); Ord(j)⟧ ⟹ i ∪ j = (if j<i then i else j)
opaque symbol Ord_Un_if (i j : τ ι) :
  π (Ord i) → π (Ord j) → π (Un i j = If (lt j i) i j) ≔
begin
  assume i j hOi hOj;
  refine ∨ₑ (em (lt j i)) _ _
  { assume h;
    rewrite (if_P (lt j i) i j h);
    refine ∧ₑ₁ (subset_Un_iff2_h j i)
      (le_imp_subset j i (leI_mem j i (ltD j i h) hOi)) }
  { assume h;
    rewrite (if_not_P (lt j i) i j h);
    refine ∧ₑ₁ (subset_Un_iff_h i j) (le_imp_subset i j (not_lt_imp_le_ord j i hOj hOi h)) }
end;

// lt_Un_iff: ⟦Ord(i); Ord(j)⟧ ⟹ k < i ∪ j ⟷ k < i | k < j
opaque symbol lt_Un_iff (i j k : τ ι) :
  π (Ord i) → π (Ord j) → π (lt k (Un i j) ⇔ (lt k i ∨ lt k j)) ≔
begin
  assume i j k hOi hOj;
  apply ∧ᵢ
  { assume h;
    refine ∨ₑ (UnD k i j (ltD k (Un i j) h)) _ _
    { assume hk; refine ∨ᵢ₁ (ltI k i hk hOi) }
    { assume hk; refine ∨ᵢ₂ (ltI k j hk hOj) } }
  { assume h;
    have hOU : π (Ord (Un i j)) { refine Ord_Un i j hOi hOj };
    refine ∨ₑ h _ _
    { assume hk; refine ltI k (Un i j) (UnI1 k i j (ltD k i hk)) hOU }
    { assume hk; refine ltI k (Un i j) (UnI2 k i j (ltD k j hk)) hOU } }
end;

// le_Un_iff: ⟦Ord(i); Ord(j)⟧ ⟹ k ≤ i ∪ j ⟷ k ≤ i | k ≤ j
opaque symbol le_Un_iff (i j k : τ ι) :
  π (Ord i) → π (Ord j) → π (le k (Un i j) ⇔ (le k i ∨ le k j)) ≔
begin
  assume i j k hOi hOj;
  have h : π (lt k (Un (succ i) (succ j)) ⇔ (lt k (succ i) ∨ lt k (succ j)))
    { refine lt_Un_iff (succ i) (succ j) k (Ord_succ i hOi) (Ord_succ j hOj) };
  refine ind_eq (succ_Un_distrib i j hOi hOj)
    (λ w, lt k w ⇔ (le k i ∨ le k j)) h
end;

// Un_upper1_lt: ⟦k < i; Ord(j)⟧ ⟹ k < i ∪ j
opaque symbol Un_upper1_lt (k i j : τ ι) :
  π (lt k i) → π (Ord j) → π (lt k (Un i j)) ≔
begin
  assume k i j h hOj;
  refine ltI k (Un i j) (UnI1 k i j (ltD k i h)) (Ord_Un i j (lt_Ord2 k i h) hOj)
end;

// Un_upper2_lt: ⟦k < j; Ord(i)⟧ ⟹ k < i ∪ j
opaque symbol Un_upper2_lt (k j i : τ ι) :
  π (lt k j) → π (Ord i) → π (lt k (Un i j)) ≔
begin
  assume k j i h hOi;
  refine ltI k (Un i j) (UnI2 k i j (ltD k j h)) (Ord_Un i j hOi (lt_Ord2 k j h))
end;

// ---------------------------------------------------------------------------
// Results about limits
// ---------------------------------------------------------------------------

// Ord_UN: ⟦⋀x. x∈A ⟹ Ord(B(x))⟧ ⟹ Ord(⋃x∈A. B(x))
opaque symbol Ord_UN (A : τ ι) (B : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (Ord (B x))) → π (Ord (Union (RepFun A B))) ≔
begin
  assume A B hB;
  refine Ord_Union (RepFun A B) _;
  assume z hz;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff z A B) hz) _;
  assume x hx;
  rewrite (∧ₑ₂ hx);
  refine hB x (∧ₑ₁ hx)
end;

// Ord_INT: ⟦⋀x. x∈A ⟹ Ord(B(x))⟧ ⟹ Ord(⋂x∈A. B(x))
opaque symbol Ord_INT (A : τ ι) (B : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (Ord (B x))) → π (Ord (Inter (RepFun A B))) ≔
begin
  assume A B hB;
  refine Ord_Inter (RepFun A B) _;
  assume z hz;
  refine ∃ₑ (∧ₑ₁ (RepFun_iff z A B) hz) _;
  assume x hx;
  rewrite (∧ₑ₂ hx);
  refine hB x (∧ₑ₁ hx)
end;

// UN_least_le: ⟦Ord(i); ⋀x. x∈A ⟹ b(x) ≤ i⟧ ⟹ (⋃x∈A. b(x)) ≤ i
opaque symbol UN_least_le (i A : τ ι) (b : τ ι → τ ι) :
  π (Ord i) → (Π x : τ ι, π (x ∈ A) → π (le (b x) i)) →
  π (le (Union (RepFun A b)) i) ≔
begin
  assume i A b hOi hle;
  have hsub : π (Union (RepFun A b) ⊆ i)
    { refine UN_least_h A i b _;
      assume x hxA; refine le_imp_subset (b x) i (hle x hxA) };
  have hOU : π (Ord (Union (RepFun A b)))
    { refine Ord_UN A b _;
      assume x hxA; refine lt_Ord (b x) (succ i) (hle x hxA) };
  refine subset_imp_le i (Union (RepFun A b)) hsub hOi hOU
end;

// UN_succ_least_lt: ⟦j<i; ⋀x. x∈A ⟹ b(x)<j⟧ ⟹ (⋃x∈A. succ(b(x))) < i
opaque symbol UN_succ_least_lt (i j A : τ ι) (b : τ ι → τ ι) :
  π (lt j i) → (Π x : τ ι, π (x ∈ A) → π (lt (b x) j)) →
  π (lt (Union (RepFun A (λ x, succ (b x)))) i) ≔
begin
  assume i j A b hji hlt;
  have hOj : π (Ord j) { refine lt_Ord j i hji };
  have hle : π (le (Union (RepFun A (λ x, succ (b x)))) j)
    { refine UN_least_le j A (λ x, succ (b x)) hOj _;
      assume x hxA;
      refine succ_leI_mem (b x) j hOj (ltD (b x) j (hlt x hxA)) };
  refine lt_trans1 (Union (RepFun A (λ x, succ (b x)))) j i hle hji
end;

// UN_upper_lt: ⟦a∈A; i < b(a); Ord(⋃x∈A. b(x))⟧ ⟹ i < (⋃x∈A. b(x))
opaque symbol UN_upper_lt (a A i : τ ι) (b : τ ι → τ ι) :
  π (a ∈ A) → π (lt i (b a)) → π (Ord (Union (RepFun A b))) →
  π (lt i (Union (RepFun A b))) ≔
begin
  assume a A i b ha h hOU;
  refine ltI i (Union (RepFun A b)) (UN_upper_h a A b ha i (ltD i (b a) h)) hOU
end;

// UN_upper_le: ⟦a ∈ A; i ≤ b(a); Ord(⋃x∈A. b(x))⟧ ⟹ i ≤ (⋃x∈A. b(x))
opaque symbol UN_upper_le (a A i : τ ι) (b : τ ι → τ ι) :
  π (a ∈ A) → π (le i (b a)) → π (Ord (Union (RepFun A b))) →
  π (le i (Union (RepFun A b))) ≔
begin
  assume a A i b ha h hOU;
  refine subset_imp_le (Union (RepFun A b)) i
    (subset_trans i (b a) (Union (RepFun A b)) (le_imp_subset i (b a) h)
       (UN_upper_h a A b ha))
    hOU (lt_Ord i (succ (b a)) h)
end;

// lt_Union_iff: ∀i∈A. Ord(i) ⟹ (j < ⋃(A)) ⟷ (∃i∈A. j<i)
opaque symbol lt_Union_iff (A j : τ ι) :
  π (Ball A (λ i, Ord i)) → π (lt j (Union A) ⇔ Bex A (λ i, lt j i)) ≔
begin
  assume A j hA;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ (UnionE_bex j A (ltD j (Union A) h)) _;
    assume B hB;
    refine ∃ᵢ B (∧ᵢ (∧ₑ₁ hB) (ltI j B (∧ₑ₂ hB) (hA B (∧ₑ₁ hB)))) }
  { assume h;
    refine ∃ₑ h _;
    assume B hB;
    refine ltI j (Union A) (UnionI j B A (ltD j B (∧ₑ₂ hB)) (∧ₑ₁ hB)) (Ord_Union A hA) }
end;

// Union_upper_le: ⟦j ∈ J; i ≤ j; Ord(⋃(J))⟧ ⟹ i ≤ ⋃J
opaque symbol Union_upper_le (j J i : τ ι) :
  π (j ∈ J) → π (le i j) → π (Ord (Union J)) → π (le i (Union J)) ≔
begin
  assume j J i hj h hOU;
  refine subset_imp_le (Union J) i
    (subset_trans i j (Union J) (le_imp_subset i j h) (Union_upper_h j J hj))
    hOU (lt_Ord i (succ j) h)
end;

// le_implies_UN_le_UN: ⟦⋀x. x∈A ⟹ c(x) ≤ d(x)⟧ ⟹ (⋃x∈A. c(x)) ≤ (⋃x∈A. d(x))
opaque symbol le_implies_UN_le_UN (A : τ ι) (c d : τ ι → τ ι) :
  (Π x : τ ι, π (x ∈ A) → π (le (c x) (d x))) →
  π (le (Union (RepFun A c)) (Union (RepFun A d))) ≔
begin
  assume A c d h;
  have hOU : π (Ord (Union (RepFun A d)))
    { refine Ord_UN A d _;
      assume x hx; refine le_Ord2 (c x) (d x) (h x hx) };
  refine UN_least_le (Union (RepFun A d)) A c hOU _;
  assume x hx;
  refine UN_upper_le x A (c x) d hx (h x hx) hOU
end;

// ---------------------------------------------------------------------------
// Limit ordinals -- general properties
// ---------------------------------------------------------------------------

// Limit_succ_lt_iff: Limit(i) ⟹ succ(j) < i ⟷ (j<i)
opaque symbol Limit_succ_lt_iff (i j : τ ι) :
  π (Limit i) → π (lt (succ j) i ⇔ lt j i) ≔
begin
  assume i j hL;
  apply ∧ᵢ
  { assume h;
    have hOj : π (Ord j) { refine Ord_succD j (lt_Ord (succ j) i h) };
    refine lt_trans j (succ j) i (lt_succ j hOj) h }
  { assume h;
    refine ltI (succ j) i (Limit_has_succ_mem i j hL (ltD j i h)) (Limit_is_Ord i hL) }
end;

// increasing_LimitI: ⟦0<l; ∀x∈l. ∃y∈l. x<y⟧ ⟹ Limit(l)
opaque symbol increasing_LimitI (l : τ ι) :
  π (lt empty l) → π (Ball l (λ x, Bex l (λ y, lt x y))) → π (Limit l) ≔
begin
  assume l h0 hinc;
  have hOl : π (Ord l) { refine lt_Ord2 empty l h0 };
  refine LimitI l hOl (Ord_0_lt_iff_bwd l h0) _;
  assume y hy;
  refine ∃ₑ (hinc y hy) _;
  assume z hz;
  have hyz : π (lt y z) { refine ∧ₑ₂ hz };
  have hsz : π (le (succ y) z) { refine succ_leI_mem y z (lt_Ord2 y z hyz) (ltD y z hyz) };
  refine ltD (succ y) l (lt_trans1 (succ y) z l hsz (ltI z l (∧ₑ₁ hz) hOl))
end;

// non_succ_LimitI: ⟦0<i; ⋀y. succ(y) ≠ i⟧ ⟹ Limit(i)
opaque symbol non_succ_LimitI (i : τ ι) :
  π (lt empty i) → (Π y : τ ι, π (succ y ≠ i)) → π (Limit i) ≔
begin
  assume i h0 hns;
  have hOi : π (Ord i) { refine lt_Ord2 empty i h0 };
  refine LimitI i hOi (Ord_0_lt_iff_bwd i h0) _;
  assume y hy;
  refine ∨ₑ (leD_or (succ y) i (succ_leI_mem y i hOi hy)) _ _
  { assume h; refine h }
  { assume he; refine ⊥ₑ (hns y he) }
end;

// ---------------------------------------------------------------------------
// Traditional 3-way case analysis on ordinals
// ---------------------------------------------------------------------------

// Ord_cases_disj: Ord(i) ⟹ i=0 | (∃j. Ord(j) ∧ i=succ(j)) | Limit(i)
opaque symbol Ord_cases_disj (i : τ ι) :
  π (Ord i) →
  π (i = empty ∨ (`∃ (j : τ ι), Ord j ∧ i = succ j) ∨ Limit i) ≔
begin
  assume i hOi;
  refine Ord_cases_bex i (i = empty ∨ (`∃ (j : τ ι), Ord j ∧ i = succ j) ∨ Limit i) hOi _ _ _
  { assume h; refine ∨ᵢ₁ h }
  { assume hb;
    refine ∨ᵢ₂ (∨ᵢ₁ _);
    refine ∃ₑ hb _;
    assume j hj;
    refine ∃ᵢ j (∧ₑ₂ hj) }
  { assume hL; refine ∨ᵢ₂ (∨ᵢ₂ hL) }
end;

// trans_induct3_raw:
// ⟦Ord(i); P(0); ⋀x. ⟦Ord(x); P(x)⟧ ⟹ P(succ(x));
//   ⋀x. ⟦Limit(x); ∀y∈x. P(y)⟧ ⟹ P(x)⟧ ⟹ P(i)
opaque symbol trans_induct3_raw (i : τ ι) (P : τ ι → Prop) :
  π (Ord i) → π (P empty) →
  (Π x : τ ι, π (Ord x) → π (P x) → π (P (succ x))) →
  (Π x : τ ι, π (Limit x) → π (Ball x (λ y, P y)) → π (P x)) →
  π (P i) ≔
begin
  assume i P hOi h0 hs hl;
  refine trans_induct3 i P hOi h0 hs _;
  assume x hL hB;
  refine hl x hL hB
end;

// Union_le: ⟦⋀x. x∈I ⟹ x ≤ j; Ord(j)⟧ ⟹ ⋃(I) ≤ j
opaque symbol Union_le (I j : τ ι) :
  (Π x : τ ι, π (x ∈ I) → π (le x j)) → π (Ord j) → π (le (Union I) j) ≔
begin
  assume I j h hOj;
  have hsub : π (Union I ⊆ j)
    { refine Union_least_h I j _;
      assume x hx; refine le_imp_subset x j (h x hx) };
  have hOU : π (Ord (Union I))
    { refine Ord_Union I _;
      assume x hx; refine lt_Ord x (succ j) (h x hx) };
  refine subset_imp_le j (Union I) hsub hOj hOU
end;

// Ord_set_cases: a set of ordinals is either empty, contains its own union,
// or its union is a limit ordinal.
opaque symbol Ord_set_cases (I : τ ι) :
  π (Ball I (λ i, Ord i)) →
  π (I = empty ∨ Union I ∈ I ∨ (Union I ∉ I ∧ Limit (Union I))) ≔
begin
  assume I hI;
  have hOU : π (Ord (Union I)) { refine Ord_Union I hI };
  refine Ord_cases_bex (Union I) (I = empty ∨ Union I ∈ I ∨ (Union I ∉ I ∧ Limit (Union I)))
    hOU _ _ _
  { // ⋃I = 0: either I = 0, or every member of I is 0 and so ⋃I = 0 ∈ I
    assume hU0;
    refine ∨ₑ (em (I = empty)) _ _
    { assume h; refine ∨ᵢ₁ h }
    { assume hne;
      refine ∨ᵢ₂ (∨ᵢ₁ _);
      refine not_emptyE I (Union I ∈ I) hne _;
      assume x hx;
      have hx0 : π (x = empty)
        { refine subset_empty x _;
          rewrite left hU0;
          refine Union_upper_h x I hx };
      rewrite hU0;
      rewrite left hx0;
      refine hx } }
  { // ⋃I = succ(j)
    assume hb;
    refine ∨ᵢ₂ (∨ᵢ₁ _);
    refine ∃ₑ hb _;
    assume j hj;
    have hOj : π (Ord j) { refine ∧ₑ₁ (∧ₑ₂ hj) };
    have hUj : π (Union I = succ j) { refine ∧ₑ₂ (∧ₑ₂ hj) };
    // some member of I is not ≤ j
    have hex : π (Bex I (λ i, ¬ (le i j))) {
      refine ¬¬ₑ (Bex I (λ i, ¬ (le i j))) _;
      assume hn;
      have hall : π (le (Union I) j) {
        refine Union_le I j _ hOj;
        assume x hx;
        refine ¬¬ₑ (le x j) _;
        assume hnx;
        refine hn (∃ᵢ x (∧ᵢ hx hnx)) };
      have hsj : π (le (succ j) j) { refine ind_eq (eq_sym hUj) (λ w, le w j) hall };
      refine lt_irrefl_neg (succ j) hsj };
    refine ∃ₑ hex _;
    assume i hi;
    have hiI : π (i ∈ I) { refine ∧ₑ₁ hi };
    have hOi : π (Ord i) { refine hI i hiI };
    have hji : π (lt j i) { refine ∧ₑ₁ (not_le_iff_lt i j hOi hOj) (∧ₑ₂ hi) };
    have h1 : π (le (succ j) i) { refine succ_leI_mem j i hOi (ltD j i hji) };
    have h2 : π (le i (Union I))
      { refine subset_imp_le (Union I) i (Union_upper_h i I hiI) hOU hOi };
    have h2' : π (le i (succ j)) { refine ind_eq (eq_sym hUj) (λ w, le i w) h2 };
    have hsi : π (succ j = i) { refine le_anti_sym (succ j) i h1 h2' };
    rewrite hUj;
    rewrite hsi;
    refine hiI }
  { // Limit(⋃I)
    assume hL;
    refine ∨ₑ (em (Union I ∈ I)) _ _
    { assume h; refine ∨ᵢ₂ (∨ᵢ₁ h) }
    { assume h; refine ∨ᵢ₂ (∨ᵢ₂ (∧ᵢ h hL)) } }
end;

// Ord_Union_eq_succD: ⟦∀x∈X. Ord(x); ⋃X = succ(j)⟧ ⟹ succ(j) ∈ X
opaque symbol Ord_Union_eq_succD (X j : τ ι) :
  π (Ball X (λ x, Ord x)) → π (Union X = succ j) → π (succ j ∈ X) ≔
begin
  assume X j hX hU;
  refine ∨ₑ (Ord_set_cases X hX) _ _
  { assume hX0;
    have hjU : π (j ∈ Union X) { refine ind_eq hU (λ w, j ∈ w) (succI1 j) };
    refine ∃ₑ (UnionE_bex j X hjU) _;
    assume B hB;
    refine ⊥ₑ (not_mem_empty B (ind_eq (eq_sym hX0) (λ w, B ∈ w) (∧ₑ₁ hB))) }
  { assume h;
    refine ∨ₑ h _ _
    { assume hUX; refine ind_eq (eq_sym hU) (λ w, w ∈ X) hUX }
    { assume h2;
      refine succ_LimitE j (succ j ∈ X) (ind_eq (eq_sym hU) (λ w, Limit w) (∧ₑ₂ h2)) } }
end;

// Limit_Union: ⟦I ≠ 0; ⋀i. i∈I ⟹ Limit(i)⟧ ⟹ Limit(⋃I)
opaque symbol Limit_Union (I : τ ι) :
  π (I ≠ empty) → (Π i : τ ι, π (i ∈ I) → π (Limit i)) → π (Limit (Union I)) ≔
begin
  assume I hne hL;
  have hOU : π (Ord (Union I))
    { refine Ord_Union I _;
      assume i hi; refine Limit_is_Ord i (hL i hi) };
  refine LimitI (Union I) hOU _ _
  { refine not_emptyE I (Union I ≠ empty) hne _;
    assume i hi;
    refine ne_empty (Union I) empty
      (UnionI empty i I (ltD empty i (Limit_has_0 i (hL i hi))) hi) }
  { assume y hy;
    refine ∃ₑ (UnionE_bex y I hy) _;
    assume B hB;
    refine UnionI (succ y) B I (Limit_has_succ_mem B y (hL B (∧ₑ₁ hB)) (∧ₑ₂ hB)) (∧ₑ₁ hB) }
end;
