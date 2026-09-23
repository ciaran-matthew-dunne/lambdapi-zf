// WF: well-founded relations, well-founded induction and recursion
//
// Isabelle source: WF.thy. wf(r) and wf[A](r) = wf_on(A,r) ≡ wf(r ∩ A*A) are
// Isabelle's definitions verbatim; wf_on_unfold gives the "every nonempty
// Z ⊆ A has an r-minimal element" reading.

require open ZF.ZF_Base ZF.upair ZF.pair ZF.Fixedpt ZF.Trancl ZF.func;

// ===========================================================================
// Well-foundedness: wf(r) (Isabelle WF.thy)
// ===========================================================================

// wf(r) ≡ ∀Z. Z=0 ∨ (∃x∈Z. ∀y. ⟨y,x⟩:r ⟶ ¬ y ∈ Z)
constant symbol wf (r : τ ι) : Prop;
constant symbol wf_def (r : τ ι) :
  π (wf r =
     (`∀ (Z : τ ι), Z = empty ∨ Bex Z (λ x, `∀ (y : τ ι), Pair y x ∈ r ⇒ y ∉ Z)));

// wfD: unfold wf into its minimal-element characterization
opaque symbol wfD (r : τ ι) :
  π (wf r) →
  π (`∀ (Z : τ ι), Z = empty ∨ Bex Z (λ x, `∀ (y : τ ι), Pair y x ∈ r ⇒ y ∉ Z)) ≔
begin
  assume r h;
  refine ind_eq (eq_sym (wf_def r)) (λ p, p) h
end;

// ===========================================================================
// Well-foundedness on a set: wf[A](r)
// ===========================================================================

// wf_on(A,r) ≡ wf(r ∩ A*A)   (Isabelle notation wf[A](r))
constant symbol wf_on (A r : τ ι) : Prop;
constant symbol wf_on_def (A r : τ ι) :
  π (wf_on A r = wf (Int r (Sigma A (λ _, A))));

// Port helper: wf[A](r) as "every nonempty Z ⊆ A has an r-minimal element".
private opaque symbol Sigma_sq_pairD_h (y x A : τ ι) :
  π (Pair y x ∈ Sigma A (λ _, A)) → π (y ∈ A ∧ x ∈ A) ≔
begin
  assume y x A h;
  refine ∃ₑ (SigmaE (Pair y x) A (λ _, A) h) _; assume u hu;
  refine ∃ₑ (∧ₑ₂ hu) _; assume v hv;
  refine ∧ᵢ (ind_eq (Pair_inject1 y x u v (∧ₑ₂ hv)) (λ w, w ∈ A) (∧ₑ₁ hu))
            (ind_eq (Pair_inject2 y x u v (∧ₑ₂ hv)) (λ w, w ∈ A) (∧ₑ₁ hv))
end;

opaque symbol wf_on_unfold (A r : τ ι) :
  π (wf_on A r = (`∀ (Z : τ ι), Z ⊆ A ⇒ Z ≠ empty ⇒
    Bex Z (λ x, Ball Z (λ y, Pair y x ∉ r)))) ≔
begin
  assume A r;
  refine propExt _ _ _ _
  { assume h Z hZA hZne;
    have hw : π (wf (Int r (Sigma A (λ _, A))))
      { refine ind_eq (eq_sym (wf_on_def A r)) (λ p, p) h };
    refine ∨ₑ (wfD (Int r (Sigma A (λ _, A))) hw Z) _ _
    { assume hZ0; refine ⊥ₑ (hZne hZ0) }
    { assume hb;
      refine ∃ₑ hb _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) _);
      assume y hy hyx;
      refine (∧ₑ₂ hx) y (IntI (Pair y x) r (Sigma A (λ _, A)) hyx
        (SigmaI y x A (λ _, A) (hZA y hy) (hZA x (∧ₑ₁ hx)))) hy } }
  { assume h;
    rewrite wf_on_def;
    rewrite wf_def;
    assume Z;
    refine ∨ₑ (em (Int Z A = empty)) _ _
    { assume hZA0;
      refine ∨ₑ (em (Z = empty)) _ _
      { assume hZ; refine ∨ᵢ₁ hZ }
      { assume hZne;
        refine not_emptyE Z _ hZne _;
        assume x hx;
        refine ∨ᵢ₂ (∃ᵢ x (∧ᵢ hx _));
        assume y hyR hyZ;
        have hxA : π (x ∈ A)
          { refine ∧ₑ₂ (Sigma_sq_pairD_h y x A (IntD2 (Pair y x) r (Sigma A (λ _, A)) hyR)) };
        refine equals0D (Int Z A) x hZA0 (IntI x Z A hx hxA) } }
    { assume hne;
      refine ∨ᵢ₂ _;
      refine ∃ₑ (h (Int Z A) (λ w hw, IntD2 w Z A hw) hne) _;
      assume x hx;
      refine ∃ᵢ x (∧ᵢ (IntD1 x Z A (∧ₑ₁ hx)) _);
      assume y hyR hyZ;
      have hyA : π (y ∈ A)
        { refine ∧ₑ₁ (Sigma_sq_pairD_h y x A (IntD2 (Pair y x) r (Sigma A (λ _, A)) hyR)) };
      refine (∧ₑ₂ hx) y (IntI y Z A hyZ hyA) (IntD1 (Pair y x) r (Sigma A (λ _, A)) hyR) } }
end;

// wf_onD: unfold wf[A](r) into its minimal-element characterization (port helper)
opaque symbol wf_onD (A r : τ ι) :
  π (wf_on A r) →
  π (`∀ (Z : τ ι), Z ⊆ A ⇒ Z ≠ empty ⇒
    Bex Z (λ x, Ball Z (λ y, Pair y x ∉ r))) ≔
begin
  assume A r h;
  refine ind_eq (eq_sym (wf_on_unfold A r)) (λ p, p) h
end;

// ===========================================================================
// Well-founded induction
// ===========================================================================

// wf_on_induct_ball: if r is well-founded on A, and P holds for a whenever
// P holds for all r-predecessors of a, then P holds for all of A
opaque symbol wf_on_induct_ball (A r : τ ι) (P : τ ι → Prop) :
  π (wf_on A r) →
  π (Ball A (λ x, Ball A (λ y, Pair y x ∈ r ⇒ P y) ⇒ P x)) →
  π (Ball A (λ x, P x)) ≔
begin
  assume A r P hwf hind;
  // By double negation elimination: suffices to show ¬¬(Ball A (λ x, P x))
  refine ¬¬ₑ _ _;
  assume hnot;
  // hnot : ¬ Ball A (λ x, P x), i.e. ¬(∀x∈A. P x)
  // We need to derive ⊥. Consider bad = {x ∈ A | ¬P(x)}.
  // First show bad is nonempty.
  have hbad_nonempty : π (Collect A (λ x, ¬ P x) ≠ empty) {
    assume heq;
    // If bad = empty then ∀x∈A. P x
    apply hnot;
    assume x hxA;
    // x ∉ bad (since bad = empty)
    // So ¬¬P(x), hence P(x)
    apply (¬¬ₑ (P x) _);
    assume hnPx;
    have hxbad : π (x ∈ Collect A (λ x, ¬ P x)) {
      refine CollectI x A (λ x, ¬ P x) hxA hnPx
    };
    refine emptyE x _;
    rewrite left heq;
    apply hxbad
  };
  // bad ⊆ A
  have hbad_sub : π (Collect A (λ x, ¬ P x) ⊆ A) {
    assume x hx;
    refine CollectD1 x A (λ x, ¬ P x) hx
  };
  // By wf_on, bad has an r-minimal element x₀
  have hmin : π (Bex (Collect A (λ x, ¬ P x)) (λ x, Ball (Collect A (λ x, ¬ P x)) (λ y, Pair y x ∉ r))) {
    refine wf_onD A r hwf (Collect A (λ x, ¬ P x)) hbad_sub hbad_nonempty
  };
  // Extract x₀
  refine ∃ₑ hmin _;
  assume x0 hx0;
  have hx0bad : π (x0 ∈ Collect A (λ x, ¬ P x)) { refine ∧ₑ₁ hx0 };
  have hx0min : π (Ball (Collect A (λ x, ¬ P x)) (λ y, Pair y x0 ∉ r)) { refine ∧ₑ₂ hx0 };
  have hx0A : π (x0 ∈ A) { refine CollectD1 x0 A (λ x, ¬ P x) hx0bad };
  have hnPx0 : π (¬ P x0) { refine CollectD2 x0 A (λ x, ¬ P x) hx0bad };
  // By hind, to get P(x0) we need: ∀y∈A. Pair(y,x0)∈r → P(y)
  // Show all r-predecessors of x0 in A satisfy P
  have hpred : π (Ball A (λ y, Pair y x0 ∈ r ⇒ P y)) {
    assume y hyA hyr;
    // y is an r-predecessor of x0. Show P(y) by contradiction.
    apply (¬¬ₑ (P y) _);
    assume hnPy;
    // y ∈ bad
    have hybad : π (y ∈ Collect A (λ x, ¬ P x)) {
      refine CollectI y A (λ x, ¬ P x) hyA hnPy
    };
    // But x0 is r-minimal in bad: Pair(y, x0) ∉ r
    have hcontra : π (Pair y x0 ∉ r) { refine hx0min y hybad };
    refine hcontra hyr
  };
  // Apply inductive hypothesis to get P(x0)
  have hPx0 : π (P x0) { refine hind x0 hx0A hpred };
  // Contradiction with ¬P(x0)
  refine hnPx0 hPx0
end;

// ===========================================================================
// Well-foundedness of ∈ (from foundation axiom)
// ===========================================================================

// ∈ is well-founded (every nonempty set has an ∈-minimal element)
// This follows directly from the foundation axiom
opaque symbol wf_mem (A : τ ι) :
  π (wf_on A (Collect (Sigma A (λ _, A)) (λ p, fst p ∈ snd p))) ≔
begin
  assume A;
  rewrite wf_on_unfold;
  assume Z hZA hZne;
  // Apply foundation to Z
  have hfound : π (Z = empty ∨ Bex Z (λ x, Ball x (λ y, y ∉ Z)))
    { refine foundation Z };
  refine ∨ₑ hfound _ _
  { // Case Z = empty: contradiction with Z ≠ empty
    assume heq;
    refine ⊥ₑ (hZne heq) }
  { // Case: ∃x∈Z. ∀y∈x. y ∉ Z
    assume hbex;
    refine ∃ₑ hbex _;
    assume x hx;
    have hxZ : π (x ∈ Z) { refine ∧ₑ₁ hx };
    have hxmin : π (Ball x (λ y, y ∉ Z)) { refine ∧ₑ₂ hx };
    // x is our witness: x ∈ Z and ∀y∈Z. Pair(y,x) ∉ Memrel
    refine ∃ᵢ x _;
    apply ∧ᵢ hxZ _;
    // Show: ∀y∈Z. Pair(y,x) ∉ Memrel
    assume y hyZ hmem;
    // hmem : Pair y x ∈ Collect (Sigma A (λ _, A)) (λ p, fst p ∈ snd p)
    // Extract: fst(Pair(y,x)) ∈ snd(Pair(y,x))
    have hfstsnd : π (fst (Pair y x) ∈ snd (Pair y x))
      { refine CollectD2 (Pair y x) (Sigma A (λ _, A)) (λ p, fst p ∈ snd p) hmem };
    // fst(Pair(y,x)) = y
    have hfst : π (fst (Pair y x) = y) { refine fst_conv y x };
    // snd(Pair(y,x)) = x
    have hsnd : π (snd (Pair y x) = x) { refine snd_conv y x };
    // Transport: y ∈ x
    have hyx : π (y ∈ x) {
      // From fst(Pair(y,x)) ∈ snd(Pair(y,x)), transport to y ∈ x
      // First transport fst to y: ind_eq (eq_sym hfst) (λ z, z ∈ snd(Pair y x))
      have h1 : π (y ∈ snd (Pair y x))
        { refine ind_eq (eq_sym hfst) (λ z, z ∈ snd (Pair y x)) hfstsnd };
      // Then transport snd to x: ind_eq (eq_sym hsnd) (λ z, y ∈ z)
      refine ind_eq (eq_sym hsnd) (λ z, y ∈ z) h1
    };
    // Foundation: y ∈ x → y ∉ Z. But y ∈ Z — contradiction.
    refine hxmin y hyx hyZ }
end;

// ===========================================================================
// Well-foundedness is preserved by transitive closure
// ===========================================================================

// Helper: decompose rtrancl membership into id_rel ∨ trancl
// rtrancl(r) = Un(id_rel(field(r)), rcomp(r, rtrancl(r))) = Un(id_rel(field(r)), trancl(r))
opaque symbol rtrancl_cases (p r : τ ι) :
  π (p ∈ rtrancl r) → π (p ∈ id_rel (field r) ∨ p ∈ trancl r) ≔
begin
  assume p r hp;
  rewrite trancl_def;
  have hunfold : π (rtrancl r = Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine rtrancl_unfold r };
  // Transport p ∈ rtrancl(r) to p ∈ Un(id_rel(field(r)), rcomp(r, rtrancl(r)))
  have hp2 : π (p ∈ Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine ind_eq (eq_sym hunfold) (λ z, p ∈ z) hp };
  refine UnE p (id_rel (field r)) (rcomp r (rtrancl r)) hp2
end;

// Downward closure: r-predecessors of elements of A are in A
// This is needed for wf_on_trancl_dc (corresponds to Isabelle's r-``A ⊆ A)
// dc A r means: ∀y x. x ∈ A → Pair(y,x) ∈ r → y ∈ A
symbol dc (A r : τ ι) : Prop ≔
  `∀ (y : τ ι), `∀ (x : τ ι), x ∈ A ⇒ Pair y x ∈ r ⇒ y ∈ A;

opaque symbol wf_on_trancl_dc (A r : τ ι) :
  π (wf_on A r) → π (dc A r) → π (wf_on A (trancl r)) ≔
begin
  assume A r hwf hdc;
  // Goal: wf_on A (trancl r)
  // i.e., ∀Z. Z ⊆ A → Z ≠ empty → Bex Z (λ x₀, Ball Z (λ y, Pair y x₀ ∉ trancl r))
  rewrite wf_on_unfold;
  assume Z hZA hZne;
  // Step 1: By wf_on_induct_ball, prove Ball A (λ x, Q x) where
  // Q(x) = ∀z∈A. Pair(z,x) ∈ trancl(r) → z ∈ Z → CONCL
  // where CONCL = Bex Z (λ x₀, Ball Z (λ y, Pair y x₀ ∉ trancl r))
  have hind_step : π (Ball A (λ x, Ball A (λ y, Pair y x ∈ r ⇒
      Ball A (λ z, Pair z y ∈ trancl r ⇒ z ∈ Z ⇒
        Bex Z (λ x0, Ball Z (λ w, Pair w x0 ∉ trancl r))))
    ⇒ Ball A (λ z, Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
        Bex Z (λ x0, Ball Z (λ w, Pair w x0 ∉ trancl r)))))
  {
    assume x hxA ih z hzA hzt hzZ;
    // Pair(z,x) ∈ trancl(r) = rcomp(r, rtrancl(r))
    // Decompose: ∃w. Pair(z,w) ∈ rtrancl(r) ∧ Pair(w,x) ∈ r
    have hzt' : π (Pair z x ∈ rcomp r (rtrancl r))
      { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair z x ∈ w) hzt };
    have hex : π (`∃ (m : τ ι), Pair z m ∈ rtrancl r ∧ Pair m x ∈ r)
      { refine rcompE_pair z x r (rtrancl r) hzt' };
    refine ∃ₑ hex _;
    assume m hm;
    have hzm : π (Pair z m ∈ rtrancl r) { refine ∧ₑ₁ hm };
    have hmx : π (Pair m x ∈ r) { refine ∧ₑ₂ hm };
    // m ∈ A by downward closure (Pair(m,x) ∈ r, x ∈ A)
    have hmA : π (m ∈ A) { refine hdc m x hxA hmx };
    // By IH: Q(m), i.e., ∀z'∈A. Pair(z',m) ∈ trancl → z'∈Z → CONCL
    have hQm : π (Ball A (λ z2, Pair z2 m ∈ trancl r ⇒ z2 ∈ Z ⇒
        Bex Z (λ x0, Ball Z (λ w2, Pair w2 x0 ∉ trancl r))))
      { refine ih m hmA hmx };
    // Pair(z,m) ∈ rtrancl(r): either in id_rel or in trancl
    have hcases : π (Pair z m ∈ id_rel (field r) ∨ Pair z m ∈ trancl r)
      { refine rtrancl_cases (Pair z m) r hzm };
    refine ∨ₑ hcases _ _
    { // Case: Pair(z,m) ∈ id_rel(field(r)), so z = m
      assume hid;
      have hbex : π (Bex (field r) (λ v, Pair z m = Pair v v))
        { refine id_relE (Pair z m) (field r) hid };
      refine ∃ₑ hbex _;
      assume v hv;
      have hvf : π (v ∈ field r) { refine ∧ₑ₁ hv };
      have hpeq : π (Pair z m = Pair v v) { refine ∧ₑ₂ hv };
      have hzv : π (z = v) { refine Pair_inject1 z m v v hpeq };
      have hmv : π (m = v) { refine Pair_inject2 z m v v hpeq };
      // z = v = m, so z = m
      have hzm_eq : π (z = m)
        { refine ind_eq hmv (λ w2, z = w2) hzv };
      // z = m, z ∈ Z. Need CONCL.
      // By EM: either z is trancl-minimal in Z, or not
      refine ∨ₑ (em (Ball Z (λ y, Pair y z ∉ trancl r))) _ _
      { // z is trancl-minimal: z is the witness
        assume hmin;
        refine ∃ᵢ z (∧ᵢ hzZ hmin) }
      { // ∃y∈Z. Pair(y,z) ∈ trancl(r)
        assume hnmin;
        // ¬∀y∈Z. ... means ∃y∈Z. ¬(Pair(y,z) ∉ trancl(r)), i.e., ∃y∈Z. Pair(y,z) ∈ trancl(r)
        // By ¬¬ₑ on the conclusion
        refine ¬¬ₑ _ _;
        assume hnCONCL;
        // We'll derive ⊥ from hnmin
        apply hnmin;
        assume y hyZ;
        // Need: Pair(y,z) ∉ trancl(r)
        assume hyzt;
        // Pair(y,z) ∈ trancl(r), y ∈ Z ⊆ A, so y ∈ A
        have hyA : π (y ∈ A) { refine hZA y hyZ };
        // Q(m) = Q(z) (since z=m): apply with y
        have hCONCL2 : π (Bex Z (λ x0, Ball Z (λ w2, Pair w2 x0 ∉ trancl r)))
          { refine ind_eq hzm_eq
              (λ w2, Ball A (λ z2, Pair z2 w2 ∈ trancl r ⇒ z2 ∈ Z ⇒
                Bex Z (λ x0, Ball Z (λ w3, Pair w3 x0 ∉ trancl r)))) hQm
              y hyA hyzt hyZ };
        refine hnCONCL hCONCL2 } }
    { // Case: Pair(z,m) ∈ trancl(r)
      assume hzmtc;
      // Q(m) with z: z ∈ A, Pair(z,m) ∈ trancl, z ∈ Z → CONCL
      refine hQm z hzA hzmtc hzZ }
  };
  // Apply wf_on_induct_ball to get Ball A Q
  have hQ : π (Ball A (λ x, Ball A (λ z, Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
      Bex Z (λ x0, Ball Z (λ w, Pair w x0 ∉ trancl r)))))
    { refine wf_on_induct_ball A r
        (λ x, Ball A (λ z, Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
          Bex Z (λ x0, Ball Z (λ w, Pair w x0 ∉ trancl r))))
        hwf hind_step };
  // Step 2: Get the r-minimal element of Z using wf_on(A,r)
  have hmin : π (Bex Z (λ x0, Ball Z (λ y, Pair y x0 ∉ r)))
    { refine wf_onD A r hwf Z hZA hZne };
  refine ∃ₑ hmin _;
  assume a0 ha0;
  have ha0Z : π (a0 ∈ Z) { refine ∧ₑ₁ ha0 };
  have ha0min : π (Ball Z (λ y, Pair y a0 ∉ r)) { refine ∧ₑ₂ ha0 };
  have ha0A : π (a0 ∈ A) { refine hZA a0 ha0Z };
  // Step 3: By EM, either a0 is trancl-minimal or not
  refine ∨ₑ (em (Ball Z (λ y, Pair y a0 ∉ trancl r))) _ _
  { // a0 is trancl-minimal
    assume htcmin;
    refine ∃ᵢ a0 (∧ᵢ ha0Z htcmin) }
  { // ∃y∈Z. Pair(y,a0) ∈ trancl(r)
    assume hntcmin;
    // Use ¬¬ₑ to derive CONCL
    refine ¬¬ₑ _ _;
    assume hnCONCL;
    apply hntcmin;
    assume y hyZ;
    assume hyatc;
    have hyA : π (y ∈ A) { refine hZA y hyZ };
    // Q(a0) with y: y ∈ A, Pair(y,a0) ∈ trancl, y ∈ Z → CONCL
    have hCONCL : π (Bex Z (λ x0, Ball Z (λ w, Pair w x0 ∉ trancl r)))
      { refine hQ a0 ha0A y hyA hyatc hyZ };
    refine hnCONCL hCONCL }
end;

// ---------------------------------------------------------------------------
// wf_induct = wf_induct_raw [rule_format]:
//   ⟦wf(r); ⋀x. (⋀y. ⟨y,x⟩ ∈ r ⟹ P(y)) ⟹ P(x)⟧ ⟹ P(a)
// ---------------------------------------------------------------------------

opaque symbol wf_induct (r : τ ι) (P : τ ι → Prop) (a : τ ι) :
  π (wf r) →
  (Π (x : τ ι), (Π (y : τ ι), π (Pair y x ∈ r) → π (P y)) → π (P x)) →
  π (P a) ≔
begin
  assume r P a hwf hind;
  // By contradiction: assume ¬P(a)
  refine ¬¬ₑ _ _;
  assume hnPa;
  // Use Z = Collect(cons(a, domain(r)), λ z. ¬P(z))
  // This contains a (if ¬P(a)) and all domain(r) elements without P.
  have hacons : π (a ∈ cons a (domain r)) { refine consI1 a (domain r) };
  have haZ : π (a ∈ Collect (cons a (domain r)) (λ z, ¬ P z))
    { refine CollectI a (cons a (domain r)) (λ z, ¬ P z) hacons hnPa };
  have hZne : π (Collect (cons a (domain r)) (λ z, ¬ P z) ≠ empty)
    { refine ne_empty (Collect (cons a (domain r)) (λ z, ¬ P z)) a haZ };
  have hwfZ : π (Collect (cons a (domain r)) (λ z, ¬ P z) = empty ∨
    Bex (Collect (cons a (domain r)) (λ z, ¬ P z))
      (λ x, `∀ (y : τ ι), Pair y x ∈ r ⇒ y ∉ Collect (cons a (domain r)) (λ z, ¬ P z)))
    { refine wfD r hwf (Collect (cons a (domain r)) (λ z, ¬ P z)) };
  refine ∨ₑ hwfZ _ _
  { assume heq; refine hZne heq }
  { assume hbex;
    refine ∃ₑ hbex _;
    assume x0 hx0;
    have hx0Z : π (x0 ∈ Collect (cons a (domain r)) (λ z, ¬ P z)) { refine ∧ₑ₁ hx0 };
    have hx0min : π (`∀ (y : τ ι), Pair y x0 ∈ r ⇒
      y ∉ Collect (cons a (domain r)) (λ z, ¬ P z))
      { refine ∧ₑ₂ hx0 };
    have hnPx0 : π (¬ P x0)
      { refine CollectD2 x0 (cons a (domain r)) (λ z, ¬ P z) hx0Z };
    // Show ∀y. Pair(y,x0)∈r → P(y)
    have hpred : π (`∀ (y : τ ι), Pair y x0 ∈ r ⇒ P y)
      { assume y hyr;
        have hynotZ : π (y ∉ Collect (cons a (domain r)) (λ z, ¬ P z))
          { refine hx0min y hyr };
        // y ∈ domain(r) since Pair(y,x0) ∈ r
        have hydom : π (y ∈ domain r) { refine domainI y x0 r hyr };
        have hycons : π (y ∈ cons a (domain r))
          { refine consI2 y a (domain r) hydom };
        // If ¬P(y) then y ∈ Z. Contradiction with hynotZ.
        refine ¬¬ₑ _ _;
        assume hnPy;
        have hyZ : π (y ∈ Collect (cons a (domain r)) (λ z, ¬ P z))
          { refine CollectI y (cons a (domain r)) (λ z, ¬ P z) hycons hnPy };
        refine hynotZ hyZ };
    have hPx0 : π (P x0) { refine hind x0 hpred };
    refine hnPx0 hPx0 }
end;

// wf_induct_raw: ⟦wf(r); ⋀x.⟦∀y. ⟨y,x⟩: r ⟶ P(y)⟧ ⟹ P(x)⟧ ⟹ P(a)
opaque symbol wf_induct_raw (r : τ ι) (P : τ ι → Prop) (a : τ ι) :
  π (wf r) →
  (Π (x : τ ι), π (`∀ (y : τ ι), Pair y x ∈ r ⇒ P y) → π (P x)) →
  π (P a) ≔
begin
  assume r P a hwf hind;
  refine wf_induct r P a hwf hind
end;

// ---------------------------------------------------------------------------
// wf_trancl: wf(r) → wf(trancl(r))
// ---------------------------------------------------------------------------
// Uses the same strategy as wf_on_trancl_dc: strengthen the induction hypothesis.
// Q(x) = ∀z. Pair(z,x)∈r⁺ → z∈Z → CONCL

opaque symbol wf_trancl (r : τ ι) :
  π (wf r) → π (wf (trancl r)) ≔
begin
  assume r hwf;
  rewrite wf_def;
  assume Z;
  refine ∨ₑ (em (Z = empty)) _ _
  { assume heq; refine ∨ᵢ₁ heq }
  { assume hne;
    refine ∨ᵢ₂ _;
    // Strategy (same as wf_on_trancl_dc): prove the stronger predicate
    // Q(x) = ∀z. Pair(z,x) ∈ trancl(r) → z ∈ Z → CONCL
    // where CONCL = Bex Z (λ x₀, ∀y. Pair(y,x₀) ∈ trancl(r) → y ∉ Z)
    // via wf_induct on r.

    // Step 1: Prove the inductive step for Q using wf_induct.
    // For each x, given IH: ∀m. Pair(m,x)∈r → Q(m), prove Q(x).
    // Q(x): given z with Pair(z,x) ∈ trancl(r) and z ∈ Z, prove CONCL.
    // Decompose Pair(z,x) ∈ trancl(r) = rcomp(r, rtrancl(r)):
    //   ∃m. Pair(z,m) ∈ rtrancl(r) ∧ Pair(m,x) ∈ r.
    // By IH with m: Q(m).
    // Case Pair(z,m) ∈ rtrancl(r):
    //   - id_rel: z = m. By EM either z is trancl-minimal or not.
    //   - trancl: Pair(z,m) ∈ trancl(r). Apply Q(m) with z directly.

    // First, prove Q for ALL x using wf_induct.
    // We'll instantiate it for specific x values later.
    have hind_step :
      π (`∀ (x : τ ι),
        (`∀ (m : τ ι), Pair m x ∈ r ⇒
          `∀ (z : τ ι), Pair z m ∈ trancl r ⇒ z ∈ Z ⇒
            Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
        ⇒ `∀ (z : τ ι), Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
            Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
    {
      assume x ih z hzt hzZ;
      // Decompose Pair(z,x) ∈ trancl(r) = rcomp(r, rtrancl(r))
      have hzt' : π (Pair z x ∈ rcomp r (rtrancl r))
        { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair z x ∈ w) hzt };
      have hex : π (`∃ (m : τ ι), Pair z m ∈ rtrancl r ∧ Pair m x ∈ r)
        { refine rcompE_pair z x r (rtrancl r) hzt' };
      refine ∃ₑ hex _;
      assume m hm;
      have hzm : π (Pair z m ∈ rtrancl r) { refine ∧ₑ₁ hm };
      have hmx : π (Pair m x ∈ r) { refine ∧ₑ₂ hm };
      // IH gives Q(m)
      have hQm : π (`∀ (z2 : τ ι), Pair z2 m ∈ trancl r ⇒ z2 ∈ Z ⇒
          Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
        { refine ih m hmx };
      // Case split on Pair(z,m) ∈ rtrancl(r): either id_rel or trancl
      have hcases : π (Pair z m ∈ id_rel (field r) ∨ Pair z m ∈ trancl r)
        { refine rtrancl_cases (Pair z m) r hzm };
      refine ∨ₑ hcases _ _
      { // Case: Pair(z,m) ∈ id_rel(field(r)), so z = m
        assume hid;
        have hbex : π (Bex (field r) (λ v, Pair z m = Pair v v))
          { refine id_relE (Pair z m) (field r) hid };
        refine ∃ₑ hbex _;
        assume v hv;
        have hpeq : π (Pair z m = Pair v v) { refine ∧ₑ₂ hv };
        have hzv : π (z = v) { refine Pair_inject1 z m v v hpeq };
        have hmv : π (m = v) { refine Pair_inject2 z m v v hpeq };
        have hzm_eq : π (z = m)
          { refine ind_eq hmv (λ w2, z = w2) hzv };
        // z = m, z ∈ Z. By EM: either z is trancl-minimal or not.
        refine ∨ₑ (em (`∀ (y : τ ι), Pair y z ∈ trancl r ⇒ y ∉ Z)) _ _
        { // z is trancl-minimal: z is the witness
          assume hmin;
          refine ∃ᵢ z (∧ᵢ hzZ hmin) }
        { // ¬(∀y. Pair(y,z)∈r⁺ → y∉Z)
          assume hnmin;
          // Use ¬¬ₑ to derive CONCL
          refine ¬¬ₑ _ _;
          assume hnCONCL;
          // Derive ⊥ from hnmin
          apply hnmin;
          assume y hyztc hyZ2;
          // hyztc : Pair(y,z) ∈ trancl(r), hyZ2 : y ∈ Z.
          // Since z=m, Pair(y,z) = Pair(y,m), so Pair(y,m) ∈ trancl(r).
          have hpair_eq : π (Pair y z = Pair y m)
            { refine feq (Pair y) hzm_eq };
          have hymt : π (Pair y m ∈ trancl r)
            { refine ind_eq (eq_sym hpair_eq) (λ p, p ∈ trancl r) hyztc };
          have hCONCL2 : π (Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
            { refine hQm y hymt hyZ2 };
          refine hnCONCL hCONCL2 } }
      { // Case: Pair(z,m) ∈ trancl(r)
        assume hzmtc;
        // Q(m) with z: Pair(z,m)∈trancl(r), z∈Z → CONCL
        refine hQm z hzmtc hzZ }
    };

    // Step 2: Get Q(x) for all x via wf_induct
    // Q(x) = ∀z. Pair(z,x) ∈ trancl(r) → z ∈ Z → CONCL
    have hQ : π (`∀ (x : τ ι), `∀ (z : τ ι), Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
        Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
      { assume x;
        refine wf_induct r
          (λ x, `∀ (z : τ ι), Pair z x ∈ trancl r ⇒ z ∈ Z ⇒
            Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
          x hwf hind_step };

    // Step 3: Get the r-minimal element of Z using wf(r)
    have hwfZr : π (Z = empty ∨ Bex Z (λ x, `∀ (y : τ ι), Pair y x ∈ r ⇒ y ∉ Z))
      { refine wfD r hwf Z };
    refine ∨ₑ hwfZr _ _
    { assume heq; apply ⊥ₑ; refine hne heq }
    { assume hrmin;
      refine ∃ₑ hrmin _;
      assume a0 ha0;
      have ha0Z : π (a0 ∈ Z) { refine ∧ₑ₁ ha0 };
      have ha0rmin : π (`∀ (y : τ ι), Pair y a0 ∈ r ⇒ y ∉ Z) { refine ∧ₑ₂ ha0 };
      // By EM: either a0 is trancl-minimal or not
      refine ∨ₑ (em (`∀ (y : τ ι), Pair y a0 ∈ trancl r ⇒ y ∉ Z)) _ _
      { // a0 is trancl-minimal
        assume htcmin;
        refine ∃ᵢ a0 (∧ᵢ ha0Z htcmin) }
      { // ∃y∈Z. Pair(y,a0) ∈ trancl(r) — use ¬¬ₑ
        assume hntcmin;
        refine ¬¬ₑ _ _;
        assume hnCONCL;
        apply hntcmin;
        assume y hyt;
        assume hyZ;
        // Pair(y,a0) ∈ trancl(r), y ∈ Z. Apply Q(a0) to get CONCL.
        have hCONCL : π (Bex Z (λ x0, `∀ (w : τ ι), Pair w x0 ∈ trancl r ⇒ w ∉ Z))
          { refine hQ a0 y hyt hyZ };
        refine hnCONCL hCONCL } } }
end;

// ===========================================================================
// Well-founded recursion definitions
// ===========================================================================

// is_recfun(r,a,H,f): f is the recursion function for element a
// f = Lambda(r⁻¹{a}, λ x. H(x, restrict(f, r⁻¹{x})))
constant symbol is_recfun (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) : Prop;
constant symbol is_recfun_def (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f =
     (f = Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))));

// is_recfunD: unfold is_recfun into its defining equation
opaque symbol is_recfunD (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) →
  π (f = Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))) ≔
begin
  assume r a H f h;
  refine ind_eq (eq_sym (is_recfun_def r a H f)) (λ p, p) h
end;

// the_recfun(r,a,H): THE f such that is_recfun(r,a,H,f)
constant symbol the_recfun (r a : τ ι) (H : τ ι → τ ι → τ ι) : τ ι;
constant symbol the_recfun_def (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (the_recfun r a H = The (λ f, is_recfun r a H f));

// wftrec(r,a,H): well-founded transitive recursion
// wftrec(r,a,H) = H(a, the_recfun(r,a,H))
constant symbol wftrec (r a : τ ι) (H : τ ι → τ ι → τ ι) : τ ι;
constant symbol wftrec_def (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wftrec r a H = H a (the_recfun r a H));

// wfrec(r,a,H): well-founded recursion (uses transitive closure)
// wfrec(r,a,H) = wftrec(r⁺, a, λ x f. H(x, restrict(f, r⁻¹{x})))
constant symbol wfrec (r a : τ ι) (H : τ ι → τ ι → τ ι) : τ ι;
constant symbol wfrec_def (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wfrec r a H = wftrec (trancl r) a (λ x f, H x (restrict f (vimage_singleton r x))));

// wfrec_on(A,r,a,H) ≡ wfrec(r ∩ A*A, a, H)   (Isabelle notation wfrec[A](r,a,H))
constant symbol wfrec_on (A r a : τ ι) (H : τ ι → τ ι → τ ι) : τ ι;
constant symbol wfrec_on_def (A r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wfrec_on A r a H = wfrec (Int r (Sigma A (λ _, A))) a H);

// ===========================================================================
// is_recfun basic properties
// ===========================================================================

// is_recfun(r,a,H,f) → f is a function (Lambda is always a function)
opaque symbol is_recfun_imp_function (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) → π (function f) ≔
begin
  assume r a H f hrf;
  // is_recfun means f = Lambda(vimage_singleton r a, ...)
  // Lambda is always a function
  have hfunc : π (function (Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))))
    { refine Lambda_function (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x))) };
  refine ind_eq (is_recfunD r a H f hrf) (λ z, function z) hfunc
end;

// is_recfun(r,a,H,f) → domain(f) = vimage_singleton r a
opaque symbol is_recfun_domain (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) → π (domain f = vimage_singleton r a) ≔
begin
  assume r a H f hrf;
  have hlam_dom : π (domain (Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))) = vimage_singleton r a)
    { refine subset_antisym
        (domain (Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))))
        (vimage_singleton r a)
        (domain_Lambda_subset (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x))))
        (Lambda_domain_subset (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x)))) };
  refine ind_eq (is_recfunD r a H f hrf) (λ z, domain z = vimage_singleton r a) hlam_dom
end;

// is_recfun_type: is_recfun(r,a,H,f) ⟹ f ∈ r-``{a} -> range(f)
opaque symbol is_recfun_type (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) → π (f ∈ Pi (vimage_singleton r a) (λ _, range f)) ≔
begin
  assume r a H f hrf;
  have hf : π (f = Lambda (vimage_singleton r a)
                     (λ x, H x (restrict f (vimage_singleton r x))))
    { refine is_recfunD r a H f hrf };
  have hmem : π (Lambda (vimage_singleton r a)
                   (λ x, H x (restrict f (vimage_singleton r x)))
                 ∈ Pi (vimage_singleton r a) (λ _, range f))
    { refine lam_type (vimage_singleton r a)
        (λ x, H x (restrict f (vimage_singleton r x))) (λ _, range f) _;
      assume x hx;
      have hp : π (Pair x (H x (restrict f (vimage_singleton r x))) ∈ f)
        { refine ind_eq hf
            (λ w, Pair x (H x (restrict f (vimage_singleton r x))) ∈ w)
            (LambdaI x (vimage_singleton r a)
              (λ y, H y (restrict f (vimage_singleton r y))) hx) };
      refine rangeI x (H x (restrict f (vimage_singleton r x))) f hp };
  refine ind_eq hf (λ w, w ∈ Pi (vimage_singleton r a) (λ _, range f)) hmem
end;

// apply_recfun: is_recfun(r,a,H,f) → Pair(x,a) ∈ r → fapply(f,x) = H(x, restrict(f, r⁻¹{x}))
opaque symbol apply_recfun (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) (x : τ ι) :
  π (is_recfun r a H f) →
  π (Pair x a ∈ r) →
  π (fapply f x = H x (restrict f (vimage_singleton r x))) ≔
begin
  assume r a H f x hrf hxa;
  // f = Lambda(vimage_singleton r a, λ y. H(y, restrict(f, r⁻¹{y})))
  // x ∈ vimage_singleton r a since Pair(x,a) ∈ r
  have hxdom : π (x ∈ vimage_singleton r a)
    { refine vimage_singletonI x a r hxa };
  // fapply(Lambda(...), x) = H(x, restrict(f, r⁻¹{x}))
  // But wait, f = Lambda(...), so we need to compute fapply(f, x)
  // Using is_recfun: f = Lambda(vimage_singleton r a, body)
  // So fapply(f, x) = fapply(Lambda(vimage_singleton r a, body), x) = body(x) by beta
  // But f and Lambda(...) are equal, so fapply(f,x) = fapply(Lambda(...),x) = body(x)
  have hbeta : π (fapply (Lambda (vimage_singleton r a) (λ y, H y (restrict f (vimage_singleton r y)))) x =
    H x (restrict f (vimage_singleton r x)))
    { refine beta (vimage_singleton r a) (λ y, H y (restrict f (vimage_singleton r y))) x hxdom };
  // Transport along f = Lambda(...)
  refine ind_eq (is_recfunD r a H f hrf)
    (λ z, fapply z x = H x (restrict f (vimage_singleton r x))) hbeta
end;

// ===========================================================================
// is_recfun_equal: the key uniqueness lemma
// ===========================================================================

// Helper: if f is a function and Pair(y,z) ∈ f, then z = fapply(f,y)
// (This is just function_apply_equality rephrased)

// is_recfun_equal [rule_format]:
//   ⟦wf(r); trans(r); is_recfun(r,a,H,f); is_recfun(r,b,H,g)⟧
//   ⟹ ⟨x,a⟩:r ⟶ ⟨x,b⟩:r ⟶ f`x=g`x
opaque symbol is_recfun_equal (r a : τ ι) (H : τ ι → τ ι → τ ι)
  (f b g x : τ ι) :
  π (wf r) →
  π (trans r) →
  π (is_recfun r a H f) →
  π (is_recfun r b H g) →
  π (Pair x a ∈ r ⇒ Pair x b ∈ r ⇒ fapply f x = fapply g x) ≔
begin
  assume r a H f b g x hwf htr hrf hrg hxar hxb;
  // Apply wf_induct on x with predicate:
  // P(y) = Pair(y,a) ∈ r → Pair(y,b) ∈ r → fapply(f,y) = fapply(g,y)
  refine wf_induct r
    (λ y, Pair y a ∈ r ⇒ Pair y b ∈ r ⇒ fapply f y = fapply g y)
    x hwf _ hxar hxb;
  // Inductive step: assume IH for all r-predecessors of y
  assume y ih hya hyb;
  // fapply(f,y) = H(y, restrict(f, r⁻¹{y})) by apply_recfun
  have hfy : π (fapply f y = H y (restrict f (vimage_singleton r y)))
    { refine apply_recfun r a H f y hrf hya };
  // fapply(g,y) = H(y, restrict(g, r⁻¹{y})) by apply_recfun
  have hgy : π (fapply g y = H y (restrict g (vimage_singleton r y)))
    { refine apply_recfun r b H g y hrg hyb };
  // Need: restrict(f, r⁻¹{y}) = restrict(g, r⁻¹{y})
  have hrestr_eq : π (restrict f (vimage_singleton r y) = restrict g (vimage_singleton r y))
    { refine subset_antisym
        (restrict f (vimage_singleton r y))
        (restrict g (vimage_singleton r y)) _ _
      { // restrict(f, r⁻¹{y}) ⊆ restrict(g, r⁻¹{y})
        assume p hp;
        // p ∈ restrict(f, r⁻¹{y}): p ∈ f and ∃w∈r⁻¹{y}. ∃v. p = Pair(w,v)
        have hpf : π (p ∈ f) { refine restrictD1 p f (vimage_singleton r y) hp };
        have hbex : π (Bex (vimage_singleton r y) (λ w, `∃ (v : τ ι), p = Pair w v))
          { refine ∧ₑ₂ (restrictE p f (vimage_singleton r y) hp) };
        refine ∃ₑ hbex _;
        assume w hw;
        have hwdom : π (w ∈ vimage_singleton r y) { refine ∧ₑ₁ hw };
        have hexv : π (`∃ (v : τ ι), p = Pair w v) { refine ∧ₑ₂ hw };
        refine ∃ₑ hexv _;
        assume v hpwv;
        // Pair(w,y) ∈ r (from w ∈ r⁻¹{y})
        have hwy : π (Pair w y ∈ r) { refine vimage_singletonD w y r hwdom };
        // By trans: Pair(w,a) ∈ r and Pair(w,b) ∈ r
        have hwa : π (Pair w a ∈ r) { refine transD r w y a htr hwy hya };
        have hwb : π (Pair w b ∈ r) { refine transD r w y b htr hwy hyb };
        // By IH: fapply(f,w) = fapply(g,w)
        have hfgw : π (fapply f w = fapply g w) { refine ih w hwy hwa hwb };
        // v = fapply(f,w) since Pair(w,v) ∈ f and f is a function
        have hfunc_f : π (function f) { refine is_recfun_imp_function r a H f hrf };
        have hvfw : π (fapply f w = v)
          { have hpwvf : π (Pair w v ∈ f) { rewrite left hpwv; apply hpf };
            refine function_apply_equality w v f hpwvf hfunc_f };
        // fapply(g,w) = fapply(f,w) = v, so Pair(w,v) ∈ g
        have hvgw : π (fapply g w = v) { rewrite left hfgw; apply hvfw };
        // w ∈ domain(g): domain(g) = r⁻¹{b}, and Pair(w,b) ∈ r
        have hwdomg : π (w ∈ domain g) {
          have hdom_g : π (domain g = vimage_singleton r b) { refine is_recfun_domain r b H g hrg };
          have hwvsg : π (w ∈ vimage_singleton r b) { refine vimage_singletonI w b r hwb };
          refine ind_eq hdom_g (λ z, w ∈ z) hwvsg
        };
        have hfunc_g : π (function g) { refine is_recfun_imp_function r b H g hrg };
        // Pair(w, fapply(g,w)) ∈ g
        have hpg : π (Pair w (fapply g w) ∈ g) { refine apply_Pair g w hfunc_g hwdomg };
        // Pair(w, v) ∈ g since fapply(g,w) = v
        have hpwvg : π (Pair w v ∈ g)
          { refine ind_eq (eq_sym hvgw) (λ z, Pair w z ∈ g) hpg };
        // p = Pair(w,v) ∈ restrict(g, r⁻¹{y}) since w ∈ r⁻¹{y}
        rewrite hpwv;
        refine restrictI w v g (vimage_singleton r y) hpwvg hwdom }
      { // restrict(g, r⁻¹{y}) ⊆ restrict(f, r⁻¹{y}) — symmetric
        assume p hp;
        have hpg : π (p ∈ g) { refine restrictD1 p g (vimage_singleton r y) hp };
        have hbex : π (Bex (vimage_singleton r y) (λ w, `∃ (v : τ ι), p = Pair w v))
          { refine ∧ₑ₂ (restrictE p g (vimage_singleton r y) hp) };
        refine ∃ₑ hbex _;
        assume w hw;
        have hwdom : π (w ∈ vimage_singleton r y) { refine ∧ₑ₁ hw };
        have hexv : π (`∃ (v : τ ι), p = Pair w v) { refine ∧ₑ₂ hw };
        refine ∃ₑ hexv _;
        assume v hpwv;
        have hwy : π (Pair w y ∈ r) { refine vimage_singletonD w y r hwdom };
        have hwa : π (Pair w a ∈ r) { refine transD r w y a htr hwy hya };
        have hwb : π (Pair w b ∈ r) { refine transD r w y b htr hwy hyb };
        have hfgw : π (fapply f w = fapply g w) { refine ih w hwy hwa hwb };
        have hfunc_g : π (function g) { refine is_recfun_imp_function r b H g hrg };
        have hvgw : π (fapply g w = v)
          { have hpwvg : π (Pair w v ∈ g) { rewrite left hpwv; apply hpg };
            refine function_apply_equality w v g hpwvg hfunc_g };
        have hvfw : π (fapply f w = v) { rewrite hfgw; apply hvgw };
        have hwdomf : π (w ∈ domain f) {
          have hdom_f : π (domain f = vimage_singleton r a) { refine is_recfun_domain r a H f hrf };
          have hwvsa : π (w ∈ vimage_singleton r a) { refine vimage_singletonI w a r hwa };
          refine ind_eq hdom_f (λ z, w ∈ z) hwvsa
        };
        have hfunc_f : π (function f) { refine is_recfun_imp_function r a H f hrf };
        have hpf : π (Pair w (fapply f w) ∈ f) { refine apply_Pair f w hfunc_f hwdomf };
        have hpwvf : π (Pair w v ∈ f)
          { refine ind_eq (eq_sym hvfw) (λ z, Pair w z ∈ f) hpf };
        rewrite hpwv;
        refine restrictI w v f (vimage_singleton r y) hpwvf hwdom } };
  rewrite hfy; rewrite hgy; rewrite hrestr_eq; reflexivity
end;

// ===========================================================================
// is_recfun_cut: restrict(f, r⁻¹{b}) = g
// ===========================================================================

opaque symbol is_recfun_cut (r : τ ι) (H : τ ι → τ ι → τ ι)
  (a b : τ ι) (f g : τ ι) :
  π (wf r) →
  π (trans r) →
  π (is_recfun r a H f) →
  π (is_recfun r b H g) →
  π (Pair b a ∈ r) →
  π (restrict f (vimage_singleton r b) = g) ≔
begin
  assume r H a b f g hwf htr hrf hrg hba;
  refine subset_antisym (restrict f (vimage_singleton r b)) g _ _
  { // restrict(f, r⁻¹{b}) ⊆ g
    assume p hp;
    have hpf : π (p ∈ f) { refine restrictD1 p f (vimage_singleton r b) hp };
    have hbex : π (Bex (vimage_singleton r b) (λ w, `∃ (v : τ ι), p = Pair w v))
      { refine ∧ₑ₂ (restrictE p f (vimage_singleton r b) hp) };
    refine ∃ₑ hbex _;
    assume w hw;
    have hwvs : π (w ∈ vimage_singleton r b) { refine ∧ₑ₁ hw };
    have hexv : π (`∃ (v : τ ι), p = Pair w v) { refine ∧ₑ₂ hw };
    refine ∃ₑ hexv _;
    assume v hpwv;
    have hwb : π (Pair w b ∈ r) { refine vimage_singletonD w b r hwvs };
    have hwa : π (Pair w a ∈ r) { refine transD r w b a htr hwb hba };
    have hwvsa : π (w ∈ vimage_singleton r a) { refine vimage_singletonI w a r hwa };
    // v = fapply(f,w) since f is a function and Pair(w,v) ∈ f
    have hfunc_f : π (function f) { refine is_recfun_imp_function r a H f hrf };
    have hpwvf : π (Pair w v ∈ f) { rewrite left hpwv; apply hpf };
    have hvfw : π (fapply f w = v) { refine function_apply_equality w v f hpwvf hfunc_f };
    // fapply(f,w) = fapply(g,w) by is_recfun_equal
    have hfgw : π (fapply f w = fapply g w)
      { refine is_recfun_equal r a H f b g w hwf htr hrf hrg hwa hwb };
    // fapply(g,w) = v
    have hvgw : π (fapply g w = v) { rewrite left hfgw; apply hvfw };
    // Pair(w, fapply(g,w)) ∈ g
    have hfunc_g : π (function g) { refine is_recfun_imp_function r b H g hrg };
    have hwdomg : π (w ∈ domain g) {
      have hdom_g : π (domain g = vimage_singleton r b) { refine is_recfun_domain r b H g hrg };
      refine ind_eq hdom_g (λ z, w ∈ z) hwvs
    };
    have hpg : π (Pair w (fapply g w) ∈ g) { refine apply_Pair g w hfunc_g hwdomg };
    have hpwvg : π (Pair w v ∈ g)
      { refine ind_eq (eq_sym hvgw) (λ z, Pair w z ∈ g) hpg };
    rewrite hpwv; apply hpwvg }
  { // g ⊆ restrict(f, r⁻¹{b})
    assume p hp;
    // g = Lambda(r⁻¹{b}, body), so p ∈ g means ∃w∈r⁻¹{b}. p = Pair(w, body(w))
    // We need to extract w from the Lambda structure
    have hg_eq : π (g = Lambda (vimage_singleton r b) (λ x, H x (restrict g (vimage_singleton r x))))
      { refine is_recfunD r b H g hrg };
    // p ∈ Lambda(r⁻¹{b}, body)
    have hpL : π (p ∈ Lambda (vimage_singleton r b) (λ x, H x (restrict g (vimage_singleton r x))))
      { refine ind_eq (eq_sym hg_eq) (λ z, p ∈ z) hp };
    // RepFun_iff: p ∈ RepFun(A, f) ↔ Bex A (λ z, p = f(z))
    have hpL' : π (p ∈ RepFun (vimage_singleton r b)
        (λ w, Pair w (H w (restrict g (vimage_singleton r w)))))
      { refine ind_eq (eq_sym (Lambda_def (vimage_singleton r b)
          (λ x, H x (restrict g (vimage_singleton r x))))) (λ z, p ∈ z) hpL };
    have hbex : π (Bex (vimage_singleton r b) (λ w, p = Pair w (H w (restrict g (vimage_singleton r w)))))
      { refine ∧ₑ₁ (RepFun_iff p (vimage_singleton r b)
          (λ w, Pair w (H w (restrict g (vimage_singleton r w))))) hpL' };
    refine ∃ₑ hbex _;
    assume w hw;
    have hwvs : π (w ∈ vimage_singleton r b) { refine ∧ₑ₁ hw };
    have hpeq : π (p = Pair w (H w (restrict g (vimage_singleton r w)))) { refine ∧ₑ₂ hw };
    have hwb : π (Pair w b ∈ r) { refine vimage_singletonD w b r hwvs };
    have hwa : π (Pair w a ∈ r) { refine transD r w b a htr hwb hba };
    have hwvsa : π (w ∈ vimage_singleton r a) { refine vimage_singletonI w a r hwa };
    // fapply(g,w) = H(w, restrict(g, r⁻¹{w})) = the body value at w
    have hfgw : π (fapply f w = fapply g w)
      { refine is_recfun_equal r a H f b g w hwf htr hrf hrg hwa hwb };
    // fapply(g,w) = H(w, restrict(g, r⁻¹{w}))
    have hgw : π (fapply g w = H w (restrict g (vimage_singleton r w)))
      { refine apply_recfun r b H g w hrg hwb };
    // fapply(f,w) = H(w, restrict(g, r⁻¹{w})) (combining)
    have hfw_body : π (fapply f w = H w (restrict g (vimage_singleton r w)))
      { rewrite hfgw; apply hgw };
    // Pair(w, fapply(f,w)) ∈ f
    have hfunc_f : π (function f) { refine is_recfun_imp_function r a H f hrf };
    have hwdomf : π (w ∈ domain f) {
      have hdom_f : π (domain f = vimage_singleton r a) { refine is_recfun_domain r a H f hrf };
      refine ind_eq hdom_f (λ z, w ∈ z) hwvsa
    };
    have hpf : π (Pair w (fapply f w) ∈ f) { refine apply_Pair f w hfunc_f hwdomf };
    // Pair(w, body(w)) ∈ f since fapply(f,w) = body(w)
    have hpwbf : π (Pair w (H w (restrict g (vimage_singleton r w))) ∈ f)
      { refine ind_eq (eq_sym hfw_body) (λ z, Pair w z ∈ f) hpf };
    // p = Pair(w, body(w)) ∈ restrict(f, r⁻¹{b})
    rewrite hpeq;
    refine restrictI w (H w (restrict g (vimage_singleton r w))) f (vimage_singleton r b) hpwbf hwvs }
end;

// ===========================================================================
// is_recfun_functional: uniqueness of is_recfun
// ===========================================================================

opaque symbol is_recfun_functional (r : τ ι) (H : τ ι → τ ι → τ ι)
  (a : τ ι) (f g : τ ι) :
  π (wf r) →
  π (trans r) →
  π (is_recfun r a H f) →
  π (is_recfun r a H g) →
  π (f = g) ≔
begin
  assume r H a f g hwf htr hrf hrg;
  // Both f and g equal Lambda(r⁻¹{a}, ...)
  // f = Lambda(r⁻¹{a}, λ x. H(x, restrict(f, r⁻¹{x})))
  // g = Lambda(r⁻¹{a}, λ x. H(x, restrict(g, r⁻¹{x})))
  // By lam_cong, suffice to show ∀x∈r⁻¹{a}. H(x, restrict(f, r⁻¹{x})) = H(x, restrict(g, r⁻¹{x}))
  // This follows from restrict(f, r⁻¹{x}) = restrict(g, r⁻¹{x})
  // Which follows from is_recfun_equal (fapply(f,y) = fapply(g,y) for y ∈ r⁻¹{x})
  // Actually we can just use is_recfun_equal + subset_antisym on the restricts.

  // Actually, the simplest: f = Lambda(..._f) and g = Lambda(..._g).
  // By lam_cong (same domain r⁻¹{a}):
  have hf_eq : π (f = Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x))))
    { refine is_recfunD r a H f hrf };
  have hg_eq : π (g = Lambda (vimage_singleton r a) (λ x, H x (restrict g (vimage_singleton r x))))
    { refine is_recfunD r a H g hrg };
  // fapply(f,x) = fapply(g,x) for all x ∈ r⁻¹{a}
  // Using is_recfun_equal with a=a, b=a:
  have hfg : π (Ball (vimage_singleton r a) (λ x, fapply f x = fapply g x))
    { assume x hx;
      have hxa : π (Pair x a ∈ r) { refine vimage_singletonD x a r hx };
      refine is_recfun_equal r a H f a g x hwf htr hrf hrg hxa hxa };
  // H(x, restrict(f, r⁻¹{x})) = fapply(f,x) = fapply(g,x) = H(x, restrict(g, r⁻¹{x}))
  have hlam_eq : π (Lambda (vimage_singleton r a) (λ x, H x (restrict f (vimage_singleton r x))) =
    Lambda (vimage_singleton r a) (λ x, H x (restrict g (vimage_singleton r x))))
    { refine lam_cong (vimage_singleton r a) (vimage_singleton r a)
        (λ x, H x (restrict f (vimage_singleton r x)))
        (λ x, H x (restrict g (vimage_singleton r x)))
        (eq_refl (vimage_singleton r a)) _;
      assume x hx;
      have hxa : π (Pair x a ∈ r) { refine vimage_singletonD x a r hx };
      // apply_recfun gives fapply(f,x) = H(x, restrict(f, r⁻¹{x}))
      have hfx : π (fapply f x = H x (restrict f (vimage_singleton r x)))
        { refine apply_recfun r a H f x hrf hxa };
      have hgx : π (fapply g x = H x (restrict g (vimage_singleton r x)))
        { refine apply_recfun r a H g x hrg hxa };
      have hfgx : π (fapply f x = fapply g x) { refine hfg x hx };
      rewrite left hfx; rewrite left hgx; apply hfgx };
  // f = Lambda(..._f) = Lambda(..._g) = g
  rewrite hf_eq; rewrite hg_eq; apply hlam_eq
end;

// ===========================================================================
// the_recfun_eq: is_recfun(r,a,H,f) → wf(r) → trans(r) → the_recfun(r,a,H) = f
// ===========================================================================

opaque symbol the_recfun_eq (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) →
  π (wf r) →
  π (trans r) →
  π (the_recfun r a H = f) ≔
begin
  assume r a H f hrf hwf htr;
  // the_recfun(r,a,H) = The(is_recfun r a H); f is the unique recursion
  // function (is_recfun_functional), so the_equality closes the goal.
  rewrite the_recfun_def;
  refine the_equality (λ g, is_recfun r a H g) f hrf _;
  assume g hg;
  refine is_recfun_functional r H a g f hwf htr hg hrf
end;

// ===========================================================================
// is_the_recfun: given a witness, the_recfun satisfies is_recfun
// ===========================================================================

opaque symbol is_the_recfun (r a : τ ι) (H : τ ι → τ ι → τ ι) (f : τ ι) :
  π (is_recfun r a H f) →
  π (wf r) →
  π (trans r) →
  π (is_recfun r a H (the_recfun r a H)) ≔
begin
  assume r a H f hrf hwf htr;
  have heq : π (the_recfun r a H = f) { refine the_recfun_eq r a H f hrf hwf htr };
  // is_recfun(r,a,H,f) and the_recfun = f, so is_recfun(r,a,H,the_recfun)
  refine ind_eq heq (λ z, is_recfun r a H z) hrf
end;

// ===========================================================================
// unfold_the_recfun: the main existence theorem
// wf(r) → trans(r) → is_recfun(r,a,H,the_recfun(r,a,H))
// ===========================================================================

opaque symbol unfold_the_recfun (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf r) →
  π (trans r) →
  π (is_recfun r a H (the_recfun r a H)) ≔
begin
  assume r a H hwf htr;
  // By wf_induct on a with P(a) = is_recfun(r,a,H,the_recfun(r,a,H))
  refine wf_induct r
    (λ a, is_recfun r a H (the_recfun r a H))
    a hwf _;
  // Inductive step: for all x, (∀y. Pair(y,x)∈r → P(y)) → P(x)
  assume x ih;
  // ih : ∀y. Pair(y,x) ∈ r → is_recfun(r,y,H,the_recfun(r,y,H))
  // Construct f₀ = Lambda(r⁻¹{x}, λy. wftrec(r,y,H))
  // Show is_recfun(r,x,H,f₀), then use is_the_recfun.
  have hf0_is_recfun : π (is_recfun r x H (Lambda (vimage_singleton r x) (λ y, wftrec r y H))) {
    // Need: Lambda(r⁻¹{x}, λy. wftrec(r,y,H)) =
    //   Lambda(r⁻¹{x}, λy. H(y, restrict(Lambda(r⁻¹{x}, λz. wftrec(r,z,H)), r⁻¹{y})))
    // By lam_cong, for y ∈ r⁻¹{x}:
    //   wftrec(r,y,H) = H(y, restrict(Lambda(r⁻¹{x}, λz. wftrec(r,z,H)), r⁻¹{y}))
    rewrite is_recfun_def;
    refine lam_cong (vimage_singleton r x) (vimage_singleton r x)
      (λ y, wftrec r y H)
      (λ y, H y (restrict (Lambda (vimage_singleton r x) (λ z, wftrec r z H)) (vimage_singleton r y)))
      (eq_refl (vimage_singleton r x)) _;
    assume y hy;
    have hyx : π (Pair y x ∈ r) { refine vimage_singletonD y x r hy };
    // IH gives: is_recfun(r,y,H,the_recfun(r,y,H))
    have hrf_y : π (is_recfun r y H (the_recfun r y H)) { refine ih y hyx };
    // wftrec(r,y,H) = H(y, the_recfun(r,y,H)) by definition
    // Need: the_recfun(r,y,H) = restrict(Lambda(r⁻¹{x}, λz. wftrec(r,z,H)), r⁻¹{y})

    // Step 1: restrict(Lambda(r⁻¹{x}, λz. wftrec(r,z,H)), r⁻¹{y}) = Lambda(r⁻¹{y}, λz. wftrec(r,z,H))
    // by restrict_lam_eq, since r⁻¹{y} ⊆ r⁻¹{x} (by transitivity)
    have hvy_sub_vx : π (vimage_singleton r y ⊆ vimage_singleton r x) {
      assume z hz;
      have hzy : π (Pair z y ∈ r) { refine vimage_singletonD z y r hz };
      have hzx : π (Pair z x ∈ r) { refine transD r z y x htr hzy hyx };
      refine vimage_singletonI z x r hzx
    };
    have hrestr_eq : π (restrict (Lambda (vimage_singleton r x) (λ z, wftrec r z H)) (vimage_singleton r y) =
      Lambda (vimage_singleton r y) (λ z, wftrec r z H))
      { refine restrict_lam_eq (vimage_singleton r y) (vimage_singleton r x)
          (λ z, wftrec r z H) hvy_sub_vx };

    // Step 2: Show is_recfun(r,y,H,Lambda(r⁻¹{y}, λz. wftrec(r,z,H)))
    // by the same argument but for y. For z ∈ r⁻¹{y}:
    //   wftrec(r,z,H) = H(z, the_recfun(r,z,H)) [by def]
    //   need: the_recfun(r,z,H) = restrict(Lambda(r⁻¹{y}, λw. wftrec(r,w,H)), r⁻¹{z})
    //   restrict(Lambda(r⁻¹{y}, ...), r⁻¹{z}) = Lambda(r⁻¹{z}, λw. wftrec(r,w,H))
    //     by restrict_lam_eq (r⁻¹{z} ⊆ r⁻¹{y})
    //   is_recfun_cut on the_recfun(r,y,H) at z gives:
    //     restrict(the_recfun(r,y,H), r⁻¹{z}) = the_recfun(r,z,H)
    //   the_recfun(r,y,H) is the Lambda for y (from is_recfun), so its restrict at z =
    //     Lambda(r⁻¹{z}, ..wftrec..)
    //   Thus the_recfun(r,z,H) = Lambda(r⁻¹{z}, λw. wftrec(r,w,H))
    //   Done.
    //
    // Actually, more directly: use fun_extension / subset_antisym approach.
    // The key insight: we need the_recfun(r,y,H) = Lambda(r⁻¹{y}, λz. wftrec(r,z,H)).
    // From is_recfun(r,y,H,the_recfun(r,y,H)):
    //   the_recfun(r,y,H) = Lambda(r⁻¹{y}, λz. H(z, restrict(the_recfun(r,y,H), r⁻¹{z})))
    // Need: for z ∈ r⁻¹{y}, H(z, restrict(the_recfun(r,y,H), r⁻¹{z})) = wftrec(r,z,H) = H(z, the_recfun(r,z,H))
    // So need: restrict(the_recfun(r,y,H), r⁻¹{z}) = the_recfun(r,z,H)
    // This is exactly is_recfun_cut with:
    //   is_recfun(r,y,H,the_recfun(r,y,H)) [IH on y]
    //   is_recfun(r,z,H,the_recfun(r,z,H)) [IH on z, since Pair(z,x) ∈ r by trans]
    //   Pair(z,y) ∈ r

    // So: the_recfun(r,y,H) = Lambda(r⁻¹{y}, λz. wftrec(r,z,H))
    // Proof:
    have hthe_y_eq : π (the_recfun r y H = Lambda (vimage_singleton r y) (λ z, wftrec r z H)) {
      // the_recfun(r,y,H) = Lambda(r⁻¹{y}, λz. H(z, restrict(the_recfun(r,y,H), r⁻¹{z})))
      have hrf_unf : π (the_recfun r y H = Lambda (vimage_singleton r y)
        (λ z, H z (restrict (the_recfun r y H) (vimage_singleton r z))))
        { refine is_recfunD r y H (the_recfun r y H) hrf_y };
      // For z ∈ r⁻¹{y}: H(z, restrict(the_recfun(r,y,H), r⁻¹{z})) = H(z, the_recfun(r,z,H)) = wftrec(r,z,H)
      have hbody_eq : π (Lambda (vimage_singleton r y)
        (λ z, H z (restrict (the_recfun r y H) (vimage_singleton r z))) =
        Lambda (vimage_singleton r y) (λ z, wftrec r z H))
        { refine lam_cong (vimage_singleton r y) (vimage_singleton r y)
            (λ z, H z (restrict (the_recfun r y H) (vimage_singleton r z)))
            (λ z, wftrec r z H)
            (eq_refl (vimage_singleton r y)) _;
          assume z hz;
          have hzy : π (Pair z y ∈ r) { refine vimage_singletonD z y r hz };
          have hzx : π (Pair z x ∈ r) { refine transD r z y x htr hzy hyx };
          // IH on z: is_recfun(r,z,H,the_recfun(r,z,H))
          have hrf_z : π (is_recfun r z H (the_recfun r z H)) { refine ih z hzx };
          // is_recfun_cut: restrict(the_recfun(r,y,H), r⁻¹{z}) = the_recfun(r,z,H)
          have hcut : π (restrict (the_recfun r y H) (vimage_singleton r z) = the_recfun r z H)
            { refine is_recfun_cut r H y z (the_recfun r y H) (the_recfun r z H) hwf htr hrf_y hrf_z hzy };
          // H(z, restrict(the_recfun(r,y,H), r⁻¹{z})) = H(z, the_recfun(r,z,H)) = wftrec(r,z,H)
          rewrite wftrec_def;
          refine feq (H z) hcut };
      rewrite hrf_unf; apply hbody_eq
    };

    // Now: wftrec(r,y,H) = H(y, the_recfun(r,y,H)) [by def]
    //     = H(y, Lambda(r⁻¹{y}, λz. wftrec(r,z,H))) [by hthe_y_eq]
    //     = H(y, restrict(Lambda(r⁻¹{x}, λz. wftrec(r,z,H)), r⁻¹{y})) [by hrestr_eq, backwards]
    have hgoal : π (H y (the_recfun r y H) =
      H y (restrict (Lambda (vimage_singleton r x) (λ z, wftrec r z H)) (vimage_singleton r y)))
      { rewrite hthe_y_eq;
        rewrite hrestr_eq;
        reflexivity };
    rewrite wftrec_def;
    apply hgoal
  };
  refine is_the_recfun r x H
    (Lambda (vimage_singleton r x) (λ y, wftrec r y H))
    hf0_is_recfun hwf htr
end;

// ===========================================================================
// the_recfun_cut: ⟦wf(r); trans(r); ⟨b,a⟩:r⟧
//   ⟹ restrict(the_recfun(r,a,H), r-``{b}) = the_recfun(r,b,H)
// ===========================================================================

opaque symbol the_recfun_cut (r b a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf r) →
  π (trans r) →
  π (Pair b a ∈ r) →
  π (restrict (the_recfun r a H) (vimage_singleton r b) = the_recfun r b H) ≔
begin
  assume r b a H hwf htr hba;
  refine is_recfun_cut r H a b (the_recfun r a H) (the_recfun r b H) hwf htr
    (unfold_the_recfun r a H hwf htr) (unfold_the_recfun r b H hwf htr) hba
end;

// ===========================================================================
// wftrec_eq: wftrec(r,a,H) = H(a, Lambda(r⁻¹{a}, λx. wftrec(r,x,H)))
// ===========================================================================

// Isabelle's lemma `wftrec` (renamed: the constant takes that name)
// isa: wftrec
opaque symbol wftrec_eq (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf r) →
  π (trans r) →
  π (wftrec r a H = H a (Lambda (vimage_singleton r a) (λ x, wftrec r x H))) ≔
begin
  assume r a H hwf htr;
  // wftrec(r,a,H) = H(a, the_recfun(r,a,H)) by definition
  // Need: the_recfun(r,a,H) = Lambda(r⁻¹{a}, λx. wftrec(r,x,H))
  have hunf : π (is_recfun r a H (the_recfun r a H))
    { refine unfold_the_recfun r a H hwf htr };
  // is_recfun gives: the_recfun(r,a,H) = Lambda(r⁻¹{a}, λx. H(x, restrict(the_recfun(r,a,H), r⁻¹{x})))
  have hthe_eq : π (the_recfun r a H = Lambda (vimage_singleton r a)
    (λ x, H x (restrict (the_recfun r a H) (vimage_singleton r x))))
    { refine is_recfunD r a H (the_recfun r a H) hunf };
  // For x ∈ r⁻¹{a}: H(x, restrict(the_recfun(r,a,H), r⁻¹{x})) = H(x, the_recfun(r,x,H)) = wftrec(r,x,H)
  // by the_recfun_cut
  have hlam_eq : π (Lambda (vimage_singleton r a)
    (λ x, H x (restrict (the_recfun r a H) (vimage_singleton r x))) =
    Lambda (vimage_singleton r a) (λ x, wftrec r x H))
    { refine lam_cong (vimage_singleton r a) (vimage_singleton r a)
        (λ x, H x (restrict (the_recfun r a H) (vimage_singleton r x)))
        (λ x, wftrec r x H)
        (eq_refl (vimage_singleton r a)) _;
      assume x hx;
      have hxa : π (Pair x a ∈ r) { refine vimage_singletonD x a r hx };
      have hcut : π (restrict (the_recfun r a H) (vimage_singleton r x) = the_recfun r x H)
        { refine the_recfun_cut r x a H hwf htr hxa };
      rewrite wftrec_def;
      refine feq (H x) hcut };
  // the_recfun(r,a,H) = Lambda(r⁻¹{a}, λx. wftrec(r,x,H))
  have hthe_lam : π (the_recfun r a H = Lambda (vimage_singleton r a) (λ x, wftrec r x H))
    { rewrite hthe_eq; apply hlam_eq };
  // wftrec(r,a,H) = H(a, the_recfun(r,a,H)) = H(a, Lambda(r⁻¹{a}, λx. wftrec(r,x,H)))
  rewrite wftrec_def;
  refine feq (H a) hthe_lam
end;

// ===========================================================================
// wfrec_eq: wfrec(r,a,H) = H(a, Lambda(r⁻¹{a}, λx. wfrec(r,x,H)))
// ===========================================================================

// Helper: r⁻¹{a} ⊆ trancl(r)⁻¹{a}
opaque symbol vimage_r_sub_trancl (r a : τ ι) :
  π (vimage_singleton r a ⊆ vimage_singleton (trancl r) a) ≔
begin
  assume r a x hx;
  have hxa : π (Pair x a ∈ r) { refine vimage_singletonD x a r hx };
  have hxatc : π (Pair x a ∈ trancl r) { refine r_into_trancl x a r hxa };
  refine vimage_singletonI x a (trancl r) hxatc
end;

// Isabelle's lemma `wfrec` (renamed: the constant takes that name)
// isa: wfrec
opaque symbol wfrec_eq (r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf r) →
  π (wfrec r a H = H a (Lambda (vimage_singleton r a) (λ x, wfrec r x H))) ≔
begin
  assume r a H hwf;
  // wfrec(r,a,H) = wftrec(trancl(r), a, λ x f. H(x, restrict(f, r⁻¹{x})))
  // By wftrec_eq (with wf_trancl + trans_trancl):
  // = (λ x f. H(x, restrict(f, r⁻¹{x})))(a, Lambda(trancl(r)⁻¹{a}, λ x. wftrec(trancl(r), x, ...)))
  // = H(a, restrict(Lambda(trancl(r)⁻¹{a}, λ x. wftrec(trancl(r), x, ...)), r⁻¹{a}))
  have hwf_tc : π (wf (trancl r)) { refine wf_trancl r hwf };
  have htr_tc : π (trans (trancl r)) { refine trans_trancl r };
  have hstep : π (wftrec (trancl r) a (λ x f, H x (restrict f (vimage_singleton r x))) =
    (λ x f, H x (restrict f (vimage_singleton r x))) a
      (Lambda (vimage_singleton (trancl r) a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))))
    { refine wftrec_eq (trancl r) a (λ x f, H x (restrict f (vimage_singleton r x))) hwf_tc htr_tc };
  // This simplifies to:
  // wfrec(r,a,H) = H(a, restrict(Lambda(trancl(r)⁻¹{a}, λx. wfrec(r,x,H)), r⁻¹{a}))
  // By restrict_lam_eq (r⁻¹{a} ⊆ trancl(r)⁻¹{a}):
  // = H(a, Lambda(r⁻¹{a}, λx. wfrec(r,x,H)))
  have hrestr : π (restrict (Lambda (vimage_singleton (trancl r) a)
    (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y)))))
    (vimage_singleton r a) =
    Lambda (vimage_singleton r a)
      (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y)))))
    { refine restrict_lam_eq (vimage_singleton r a) (vimage_singleton (trancl r) a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))
        (vimage_r_sub_trancl r a) };
  // wfrec(r,a,H) = wftrec(trancl(r), a, ...)
  // hstep gives the unfolding, hrestr simplifies the restrict
  // The result of hstep is:
  // wftrec(...) = H(a, restrict(Lambda(trancl(r)⁻¹{a}, λx. wftrec(...,x,...)), r⁻¹{a}))
  // Rewriting with hrestr:
  // = H(a, Lambda(r⁻¹{a}, λx. wftrec(trancl(r), x, λy f. H(y, restrict(f, r⁻¹{y})))))
  // = H(a, Lambda(r⁻¹{a}, λx. wfrec(r,x,H)))  [by def of wfrec]
  // Goal: wfrec r a H = H a (Lambda(r⁻¹{a}, λx. wfrec(r,x,H)))
  // Change to wftrec form (wfrec is defined as wftrec on trancl)
  // hstep: wftrec(tc, a, F) = F a (Lambda(tc⁻¹{a}, λx. wftrec(tc, x, F)))
  //   where F = λ x f. H(x, restrict(f, r⁻¹{x}))
  // So wftrec(tc, a, F) = H(a, restrict(Lambda(tc⁻¹{a}, ...), r⁻¹{a}))
  // hrestr: restrict(Lambda(tc⁻¹{a}, ...), r⁻¹{a}) = Lambda(r⁻¹{a}, ...)
  // Combine: wftrec(tc, a, F) = H(a, Lambda(r⁻¹{a}, ...))
  have hcombined : π (wftrec (trancl r) a (λ x f, H x (restrict f (vimage_singleton r x))) =
    H a (Lambda (vimage_singleton r a)
      (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))))
  {
    // hstep says wftrec = F a (Lambda ...) where F = λ x f. H(x, restrict(f, r⁻¹{x}))
    // After beta: = H(a, restrict(Lambda(tc⁻¹{a}, body), r⁻¹{a}))
    // hrestr: restrict(Lambda(tc⁻¹{a}, body), r⁻¹{a}) = Lambda(r⁻¹{a}, body)
    // So: wftrec = H(a, Lambda(r⁻¹{a}, body))
    have h1 : π ((λ x f, H x (restrict f (vimage_singleton r x))) a
      (Lambda (vimage_singleton (trancl r) a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))) =
      H a (restrict (Lambda (vimage_singleton (trancl r) a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y)))))
        (vimage_singleton r a)))
    { reflexivity };
    have h2 : π ((λ x f, H x (restrict f (vimage_singleton r x))) a
      (Lambda (vimage_singleton (trancl r) a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))) =
      H a (Lambda (vimage_singleton r a)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))))
    { rewrite h1; rewrite hrestr; reflexivity };
    rewrite hstep; apply h2
  };
  // Bridge wfrec to its wftrec form: the head instance by wfrec_def, the
  // λx-bound instance under the Lambda pointwise via lam_cong.
  have hlam2 : π (Lambda (vimage_singleton r a) (λ x, wfrec r x H) =
    Lambda (vimage_singleton r a)
      (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y)))))
    { refine lam_cong (vimage_singleton r a) (vimage_singleton r a)
        (λ x, wfrec r x H)
        (λ x, wftrec (trancl r) x (λ y f, H y (restrict f (vimage_singleton r y))))
        (eq_refl (vimage_singleton r a)) _;
      assume x hx;
      rewrite wfrec_def;
      reflexivity };
  rewrite wfrec_def;
  rewrite hlam2;
  apply hcombined
end;

// ===========================================================================
// Conversions between global wf_on (wf) and bounded wf_on (wf_on A r)
//   (from WF.thy: wf_imp_wf_on, wf_on_subset_A (global), wf_on_field_imp_wf,
//    wf_iff_wf_on_field)
// ===========================================================================

// wf_imp_wf_on: wf_on(r) → wf_on[A](r).  The global minimal element of any nonempty
// Z ⊆ A is, in particular, a bounded minimal element.
opaque symbol wf_imp_wf_on (A r : τ ι) :
  π (wf r) → π (wf_on A r) ≔
begin
  assume A r hwf;
  rewrite wf_on_unfold;
  assume Z hZA hZne;
  have hcase : π (Z = empty ∨ Bex Z (λ x, `∀ (y : τ ι), Pair y x ∈ r ⇒ y ∉ Z))
    { refine wfD r hwf Z };
  refine ∨ₑ hcase _ _
  { assume h; refine ⊥ₑ (hZne h) }
  { assume hex;
    refine ∃ₑ hex _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) _);
    assume y hyZ hyr;
    refine (∧ₑ₂ hx) y hyr hyZ }
end;

// wf_subset (Isabelle's wf_on_subset_A on the relation): wf_on(s) → r ⊆ s → wf_on(r).
// The same minimal element witnesses for the smaller relation.
opaque symbol wf_subset (s r : τ ι) :
  π (wf s) → π (r ⊆ s) → π (wf r) ≔
begin
  assume s r hwf hsub;
  rewrite wf_def;
  assume Z;
  have hcase : π (Z = empty ∨ Bex Z (λ x, `∀ (y : τ ι), Pair y x ∈ s ⇒ y ∉ Z))
    { refine wfD s hwf Z };
  refine ∨ₑ hcase _ _
  { assume h; refine ∨ᵢ₁ h }
  { assume hex;
    refine ∨ᵢ₂ _;
    refine ∃ₑ hex _; assume x hx;
    refine ∃ᵢ x (∧ᵢ (∧ₑ₁ hx) _);
    assume y hyr;
    refine (∧ₑ₂ hx) y (hsub (Pair y x) hyr) }
end;

// wf_on_field_imp_wf: wf_on[field(r)](r) → wf_on(r).  A global minimal element of a
// nonempty Z comes either from Z ∩ field(r) (bounded minimal there), or — if
// Z ∩ field(r) = 0 — from any element of Z (no r-edge can touch it).
opaque symbol wf_on_field_imp_wf (r : τ ι) :
  π (wf_on (field r) r) → π (wf r) ≔
begin
  assume r hwf;
  rewrite wf_def;
  assume Z;
  refine ∨ₑ (em (Z = empty)) _ _
  { assume h; refine ∨ᵢ₁ h }
  { assume hZne;
    refine ∨ᵢ₂ _;
    refine ∨ₑ (em (Int Z (field r) = empty)) _ _
    { assume hInt;
      refine not_emptyE Z _ hZne _;
      assume u huZ;
      refine ∃ᵢ u (∧ᵢ huZ _);
      assume y hyr;
      have hufield : π (u ∈ field r) { refine fieldI2 y u r hyr };
      have huInt : π (u ∈ Int Z (field r)) { refine IntI u Z (field r) huZ hufield };
      refine ⊥ₑ (emptyE u (ind_eq (eq_sym hInt) (λ s, u ∈ s) huInt)) }
    { assume hIntne;
      have hZ'sub : π (Int Z (field r) ⊆ field r)
        { assume w hw; refine IntD2 w Z (field r) hw };
      have hmin : π (Bex (Int Z (field r))
                       (λ x, Ball (Int Z (field r)) (λ y, Pair y x ∉ r)))
        { refine wf_onD (field r) r hwf (Int Z (field r)) hZ'sub hIntne };
      refine ∃ₑ hmin _; assume x hx;
      have hxmin : π (Ball (Int Z (field r)) (λ y, Pair y x ∉ r)) { refine ∧ₑ₂ hx };
      have hxZ : π (x ∈ Z) { refine IntD1 x Z (field r) (∧ₑ₁ hx) };
      refine ∃ᵢ x (∧ᵢ hxZ _);
      assume y hyr hyZ;
      have hyfield : π (y ∈ field r) { refine fieldI1 y x r hyr };
      refine hxmin y (IntI y Z (field r) hyZ hyfield) hyr } }
end;

// wf_iff_wf_on_field: wf_on(r) ⟷ wf_on[field(r)](r).
opaque symbol wf_iff_wf_on_field (r : τ ι) :
  π (wf r ⇔ wf_on (field r) r) ≔
begin
  assume r;
  apply ∧ᵢ
  { assume h; refine wf_imp_wf_on (field r) r h }
  { assume h; refine wf_on_field_imp_wf r h }
end;

// wf_on_imp_wf_Int: wf_on[A](r) → wf_on(r ∩ A×A).  In Isabelle wf_on[A](r) IS
// wf_on(r ∩ A×A) by definition (wf_on_def); here the bounded form is primitive,
// so the bridge is a lemma.  A global minimal element of nonempty Z: if
// Z ∩ A = 0, any u ∈ Z works (an (r ∩ A×A)-edge into u would force u ∈ A);
// otherwise the bounded minimal element of Z ∩ A works.
opaque symbol wf_on_imp_wf_Int (A r : τ ι) :
  π (wf_on A r) → π (wf (Int r (Sigma A (λ _, A)))) ≔
begin
  assume A r hwf;
  rewrite wf_def;
  assume Z;
  refine ∨ₑ (em (Z = empty)) _ _
  { assume h; refine ∨ᵢ₁ h }
  { assume hZne;
    refine ∨ᵢ₂ _;
    refine ∨ₑ (em (Int Z A = empty)) _ _
    { assume hInt;
      refine not_emptyE Z _ hZne _;
      assume u huZ;
      refine ∃ᵢ u (∧ᵢ huZ _);
      assume y hyR hyZ;
      have hSig : π (Pair y u ∈ Sigma A (λ _, A))
        { refine IntD2 (Pair y u) r (Sigma A (λ _, A)) hyR };
      have huA : π (u ∈ A)
        { refine ind_eq (eq_sym (snd_conv y u)) (λ w, w ∈ A)
            (SigmaD2 (Pair y u) A (λ _, A) hSig) };
      refine emptyE u (ind_eq (eq_sym hInt) (λ s, u ∈ s) (IntI u Z A huZ huA)) }
    { assume hIntne;
      have hsub : π (Int Z A ⊆ A) { assume w hw; refine IntD2 w Z A hw };
      have hmin : π (Bex (Int Z A) (λ x, Ball (Int Z A) (λ y, Pair y x ∉ r)))
        { refine wf_onD A r hwf (Int Z A) hsub hIntne };
      refine ∃ₑ hmin _; assume x hx;
      refine ∃ᵢ x (∧ᵢ (IntD1 x Z A (∧ₑ₁ hx)) _);
      assume y hyR hyZ;
      have hyr : π (Pair y x ∈ r)
        { refine IntD1 (Pair y x) r (Sigma A (λ _, A)) hyR };
      have hSig : π (Pair y x ∈ Sigma A (λ _, A))
        { refine IntD2 (Pair y x) r (Sigma A (λ _, A)) hyR };
      have hyA : π (y ∈ A)
        { refine ind_eq (eq_sym (fst_conv y x)) (λ w, w ∈ A)
            (SigmaD1 (Pair y x) A (λ _, A) hSig) };
      refine (∧ₑ₂ hx) y (IntI y Z A hyZ hyA) hyr } }
end;

// ===========================================================================
// WF.thy: equivalences between wf and wf_on, introduction rules for wf_on
// ===========================================================================

// wf_on_imp_wf: ⟦wf[A](r); r ⊆ A*A⟧ ⟹ wf(r)
opaque symbol wf_on_imp_wf (A r : τ ι) :
  π (wf_on A r) → π (r ⊆ Sigma A (λ _, A)) → π (wf r) ≔
begin
  assume A r hwf hsub;
  refine wf_subset (Int r (Sigma A (λ _, A))) r
    (ind_eq (eq_sym (wf_on_def A r)) (λ p, p) hwf) _;
  assume p hp;
  refine IntI p r (Sigma A (λ _, A)) hp (hsub p hp)
end;

// wf_on_subset_A: ⟦wf[A](r); B<=A⟧ ⟹ wf[B](r)
opaque symbol wf_on_subset_A (A B r : τ ι) :
  π (wf_on A r) → π (B ⊆ A) → π (wf_on B r) ≔
begin
  assume A B r hwf hBA;
  rewrite wf_on_unfold;
  assume Z hZB hZne;
  refine wf_onD A r hwf Z (subset_trans Z B A hZB hBA) hZne
end;

// wf_on_subset_r: ⟦wf[A](r); s<=r⟧ ⟹ wf[A](s)
opaque symbol wf_on_subset_r (A r s : τ ι) :
  π (wf_on A r) → π (s ⊆ r) → π (wf_on A s) ≔
begin
  assume A r s hwf hsr;
  rewrite wf_on_def;
  refine wf_subset (Int r (Sigma A (λ _, A))) (Int s (Sigma A (λ _, A)))
    (ind_eq (eq_sym (wf_on_def A r)) (λ p, p) hwf) _;
  assume p hp;
  refine IntI p r (Sigma A (λ _, A))
    (hsr p (IntD1 p s (Sigma A (λ _, A)) hp)) (IntD2 p s (Sigma A (λ _, A)) hp)
end;

// wf_onI: (⋀Z u. ⟦Z<=A; u ∈ Z; ∀x∈Z. ∃y∈Z. ⟨y,x⟩:r⟧ ⟹ False) ⟹ wf[A](r)
opaque symbol wf_onI (A r : τ ι) :
  (Π (Z u : τ ι), π (Z ⊆ A) → π (u ∈ Z) →
     π (Ball Z (λ x, Bex Z (λ y, Pair y x ∈ r))) → π ⊥) →
  π (wf_on A r) ≔
begin
  assume A r prem;
  rewrite wf_on_unfold;
  assume Z hZA hZne;
  refine not_emptyE Z _ hZne _; assume u hu;
  refine ¬¬ₑ _ _; assume hno;
  refine prem Z u hZA hu _;
  assume x hx;
  refine ¬¬ₑ _ _; assume hnb;
  refine hno (∃ᵢ x (∧ᵢ hx _));
  assume y hy hyx;
  refine hnb (∃ᵢ y (∧ᵢ hy hyx))
end;

// wf_onI2: (⋀y B. ⟦∀x∈A. (∀y∈A. ⟨y,x⟩:r ⟶ y ∈ B) ⟶ x ∈ B; y ∈ A⟧ ⟹ y ∈ B)
//          ⟹ wf[A](r)
opaque symbol wf_onI2 (A r : τ ι) :
  (Π (y B : τ ι),
     π (Ball A (λ x, Ball A (λ y, Pair y x ∈ r ⇒ y ∈ B) ⇒ x ∈ B)) →
     π (y ∈ A) → π (y ∈ B)) →
  π (wf_on A r) ≔
begin
  assume A r prem;
  refine wf_onI A r _;
  assume Z u hZA hu hno;
  have hstep : π (Ball A (λ x, Ball A (λ y, Pair y x ∈ r ⇒ y ∈ Diff A Z)
                                ⇒ x ∈ Diff A Z))
    { assume x hxA ih;
      refine DiffI x A Z hxA _;
      assume hxZ;
      refine ∃ₑ (hno x hxZ) _; assume y hy;
      refine DiffD2 y A Z (ih y (hZA y (∧ₑ₁ hy)) (∧ₑ₂ hy)) (∧ₑ₁ hy) };
  refine DiffD2 u A Z (prem u (Diff A Z) hstep (hZA u hu)) hu
end;

// ===========================================================================
// WF.thy: well-founded induction
// ===========================================================================

// wf_induct2: ⟦wf(r); a ∈ A; field(r)<=A;
//              ⋀x.⟦x ∈ A; ∀y. ⟨y,x⟩: r ⟶ P(y)⟧ ⟹ P(x)⟧ ⟹ P(a)
opaque symbol wf_induct2 (r a A : τ ι) (P : τ ι → Prop) :
  π (wf r) → π (a ∈ A) → π (field r ⊆ A) →
  (Π (x : τ ι), π (x ∈ A) → π (`∀ (y : τ ι), Pair y x ∈ r ⇒ P y) → π (P x)) →
  π (P a) ≔
begin
  assume r a A P hwf haA hfA hind;
  refine wf_induct r (λ z, z ∈ A ⇒ P z) a hwf _ haA;
  assume x ih hxA;
  refine hind x hxA _;
  assume y hyx;
  refine ih y hyx (hfA y (fieldI1 y x r hyx))
end;

// field_Int_square: field(r ∩ A*A) ⊆ A
opaque symbol field_Int_square (r A : τ ι) :
  π (field (Int r (Sigma A (λ _, A))) ⊆ A) ≔
begin
  assume r A;
  refine field_rel_subset (Int r (Sigma A (λ _, A))) A _;
  assume p hp;
  refine IntD2 p r (Sigma A (λ _, A)) hp
end;

// wf_on_induct_raw: ⟦wf[A](r); a ∈ A;
//                    ⋀x.⟦x ∈ A; ∀y∈A. ⟨y,x⟩: r ⟶ P(y)⟧ ⟹ P(x)⟧ ⟹ P(a)
opaque symbol wf_on_induct_raw (A r a : τ ι) (P : τ ι → Prop) :
  π (wf_on A r) → π (a ∈ A) →
  (Π (x : τ ι), π (x ∈ A) → π (Ball A (λ y, Pair y x ∈ r ⇒ P y)) → π (P x)) →
  π (P a) ≔
begin
  assume A r a P hwf haA hind;
  refine wf_induct2 (Int r (Sigma A (λ _, A))) a A P
    (ind_eq (eq_sym (wf_on_def A r)) (λ p, p) hwf) haA
    (field_Int_square r A) _;
  assume x hxA ih;
  refine hind x hxA _;
  assume y hyA hyx;
  refine ih y (IntI (Pair y x) r (Sigma A (λ _, A)) hyx
                (SigmaI y x A (λ _, A) hyA hxA))
end;

// wf_on_induct: wf[A](r) ⟹ a ∈ A ⟹
//   (⋀x. x ∈ A ⟹ (⋀y. y ∈ A ⟹ ⟨y, x⟩ ∈ r ⟹ P(y)) ⟹ P(x)) ⟹ P(a)
opaque symbol wf_on_induct (A r a : τ ι) (P : τ ι → Prop) :
  π (wf_on A r) → π (a ∈ A) →
  (Π (x : τ ι), π (x ∈ A) →
     (Π (y : τ ι), π (y ∈ A) → π (Pair y x ∈ r) → π (P y)) → π (P x)) →
  π (P a) ≔
begin
  assume A r a P hwf haA hind;
  refine wf_on_induct_raw A r a P hwf haA hind
end;

// wfI: ⟦field(r)<=A;
//       ⋀y B. ⟦∀x∈A. (∀y∈A. ⟨y,x⟩:r ⟶ y ∈ B) ⟶ x ∈ B; y ∈ A⟧ ⟹ y ∈ B⟧
//      ⟹ wf(r)
opaque symbol wfI (r A : τ ι) :
  π (field r ⊆ A) →
  (Π (y B : τ ι),
     π (Ball A (λ x, Ball A (λ y, Pair y x ∈ r ⇒ y ∈ B) ⇒ x ∈ B)) →
     π (y ∈ A) → π (y ∈ B)) →
  π (wf r) ≔
begin
  assume r A hfA prem;
  refine wf_on_field_imp_wf r
    (wf_on_subset_A A (field r) r (wf_onI2 A r prem) hfA)
end;

// ===========================================================================
// WF.thy: basic properties of well-founded relations
// ===========================================================================

// wf_not_refl: wf(r) ⟹ ⟨a,a⟩ ∉ r
opaque symbol wf_not_refl (r a : τ ι) :
  π (wf r) → π (Pair a a ∉ r) ≔
begin
  assume r a hwf;
  refine wf_induct r (λ z, Pair z z ∉ r) a hwf _;
  assume x ih hxx;
  refine ih x hxx hxx
end;

// wf_not_sym [rule_format]: wf(r) ⟹ ∀x. ⟨a,x⟩:r ⟶ ⟨x,a⟩ ∉ r
opaque symbol wf_not_sym (r a : τ ι) :
  π (wf r) → π (`∀ (x : τ ι), Pair a x ∈ r ⇒ Pair x a ∉ r) ≔
begin
  assume r a hwf;
  refine wf_induct r (λ z, `∀ (x : τ ι), Pair z x ∈ r ⇒ Pair x z ∉ r) a hwf _;
  assume z ih x hzx hxz;
  refine ih x hxz z hxz hzx
end;

// wf_asym = wf_not_sym [THEN swap]: ⟦wf(r); ⟨a,x⟩ ∈ r; ¬P ⟹ ⟨x,a⟩ ∈ r⟧ ⟹ P
opaque symbol wf_asym (r a x : τ ι) (P : Prop) :
  π (wf r) → π (Pair a x ∈ r) → (π (¬ P) → π (Pair x a ∈ r)) → π P ≔
begin
  assume r a x P hwf hax h;
  refine ¬¬ₑ _ _; assume hnP;
  refine wf_not_sym r a hwf x hax (h hnP)
end;

// wf_on_not_refl: ⟦wf[A](r); a ∈ A⟧ ⟹ ⟨a,a⟩ ∉ r
opaque symbol wf_on_not_refl (A r a : τ ι) :
  π (wf_on A r) → π (a ∈ A) → π (Pair a a ∉ r) ≔
begin
  assume A r a hwf haA;
  refine wf_on_induct A r a (λ z, Pair z z ∉ r) hwf haA _;
  assume x hxA ih hxx;
  refine ih x hxA hxx hxx
end;

// wf_on_not_sym: ⟦wf[A](r); a ∈ A⟧ ⟹ (⋀b. b∈A ⟹ ⟨a,b⟩:r ⟹ ⟨b,a⟩∉r)
opaque symbol wf_on_not_sym (A r a : τ ι) :
  π (wf_on A r) → π (a ∈ A) →
  Π (b : τ ι), π (b ∈ A) → π (Pair a b ∈ r) → π (Pair b a ∉ r) ≔
begin
  assume A r a hwf haA;
  refine wf_on_induct A r a
    (λ z, `∀ (b : τ ι), b ∈ A ⇒ Pair z b ∈ r ⇒ Pair b z ∉ r) hwf haA _;
  assume z hzA ih b hbA hzb hbz;
  refine ih b hbA hbz z hzA hbz hzb
end;

// wf_on_asym: ⟦wf[A](r); ¬Z ⟹ ⟨a,b⟩ ∈ r; ⟨b,a⟩ ∉ r ⟹ Z;
//              ¬Z ⟹ a ∈ A; ¬Z ⟹ b ∈ A⟧ ⟹ Z
opaque symbol wf_on_asym (A r : τ ι) (Z : Prop) (a b : τ ι) :
  π (wf_on A r) → (π (¬ Z) → π (Pair a b ∈ r)) →
  (π (Pair b a ∉ r) → π Z) → (π (¬ Z) → π (a ∈ A)) →
  (π (¬ Z) → π (b ∈ A)) → π Z ≔
begin
  assume A r Z a b hwf h1 h2 h3 h4;
  refine ¬¬ₑ _ _; assume hnZ;
  refine hnZ (h2 (wf_on_not_sym A r a hwf (h3 hnZ) b (h4 hnZ) (h1 hnZ)))
end;

// wf_on_chain3: ⟦wf[A](r); ⟨a,b⟩:r; ⟨b,c⟩:r; ⟨c,a⟩:r; a ∈ A; b ∈ A; c ∈ A⟧ ⟹ P
opaque symbol wf_on_chain3 (A r a b c : τ ι) (P : Prop) :
  π (wf_on A r) → π (Pair a b ∈ r) → π (Pair b c ∈ r) → π (Pair c a ∈ r) →
  π (a ∈ A) → π (b ∈ A) → π (c ∈ A) → π P ≔
begin
  assume A r a b c P hwf hab hbc hca haA hbA hcA;
  refine wf_on_induct A r a
    (λ x, Ball A (λ y, Ball A (λ z,
       Pair x y ∈ r ⇒ Pair y z ∈ r ⇒ Pair z x ∈ r ⇒ P)))
    hwf haA _ b hbA c hcA hab hbc hca;
  assume x hxA ih y hyA z hzA hxy hyz hzx;
  refine ih z hzA hzx x hxA y hyA hzx hxy hyz
end;

// wf_on_trancl: ⟦wf[A](r); r-``A ⊆ A⟧ ⟹ wf[A](r^+)
opaque symbol wf_on_trancl (A r : τ ι) :
  π (wf_on A r) → π (vimage r A ⊆ A) → π (wf_on A (trancl r)) ≔
begin
  assume A r hwf hsub;
  refine wf_on_trancl_dc A r hwf _;
  assume y x hxA hyx;
  refine hsub y (vimageI y x r A hyx hxA)
end;

// underI = vimage_singleton_iff [THEN iffD2]: ⟨a,b⟩ ∈ r ⟹ a ∈ r-``{b}
opaque symbol underI (a b r : τ ι) :
  π (Pair a b ∈ r) → π (a ∈ vimage_singleton r b) ≔
begin
  assume a b r h;
  refine ∧ₑ₂ (vimage_singleton_iff a b r) h
end;

// underD = vimage_singleton_iff [THEN iffD1]: a ∈ r-``{b} ⟹ ⟨a,b⟩ ∈ r
opaque symbol underD (a b r : τ ι) :
  π (a ∈ vimage_singleton r b) → π (Pair a b ∈ r) ≔
begin
  assume a b r h;
  refine ∧ₑ₁ (vimage_singleton_iff a b r) h
end;

// ===========================================================================
// WF.thy: recursion lemmas
// ===========================================================================

// def_wfrec: ⟦⋀x. h(x)≡wfrec(r,x,H); wf(r)⟧ ⟹ h(a) = H(a, λx∈r-``{a}. h(x))
opaque symbol def_wfrec (h : τ ι → τ ι) (r : τ ι) (H : τ ι → τ ι → τ ι) (a : τ ι) :
  (Π (x : τ ι), π (h x = wfrec r x H)) → π (wf r) →
  π (h a = H a (Lambda (vimage_singleton r a) (λ x, h x))) ≔
begin
  assume h r H a hdef hwf;
  have hl : π (Lambda (vimage_singleton r a) (λ x, h x)
               = Lambda (vimage_singleton r a) (λ x, wfrec r x H))
    { refine lam_cong (vimage_singleton r a) (vimage_singleton r a)
        (λ x, h x) (λ x, wfrec r x H) (eq_refl (vimage_singleton r a)) _;
      assume x hx; refine hdef x };
  refine eq_trans (hdef a) _;
  refine eq_trans (wfrec_eq r a H hwf) _;
  refine feq (H a) (eq_sym hl)
end;

// wfrec_type: ⟦wf(r); a ∈ A; field(r)<=A;
//   ⋀x u. ⟦x ∈ A; u ∈ Pi(r-``{x}, B)⟧ ⟹ H(x,u) ∈ B(x)⟧ ⟹ wfrec(r,a,H) ∈ B(a)
opaque symbol wfrec_type (r a A : τ ι) (B : τ ι → τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf r) → π (a ∈ A) → π (field r ⊆ A) →
  (Π (x u : τ ι), π (x ∈ A) → π (u ∈ Pi (vimage_singleton r x) B) →
     π (H x u ∈ B x)) →
  π (wfrec r a H ∈ B a) ≔
begin
  assume r a A B H hwf haA hfA hH;
  refine wf_induct2 r a A (λ z, wfrec r z H ∈ B z) hwf haA hfA _;
  assume x hxA ih;
  refine ind_eq (wfrec_eq r x H hwf) (λ w, w ∈ B x) _;
  refine hH x (Lambda (vimage_singleton r x) (λ y, wfrec r y H)) hxA _;
  refine lam_type (vimage_singleton r x) (λ y, wfrec r y H) B _;
  assume y hy;
  refine ih y (underD y x r hy)
end;

// Port helper standing in for equalities.thy's vimage_Int_square
// (B⊆A ⟹ (r ∩ A*A)-``B = (r-``B) ∩ A), specialised to B = {a}.
private opaque symbol vimage_Int_square_sing_h (A r a : τ ι) :
  π (a ∈ A) →
  π (vimage_singleton (Int r (Sigma A (λ _, A))) a
     = Int (vimage_singleton r a) A) ≔
begin
  assume A r a haA;
  refine equality_iffI (vimage_singleton (Int r (Sigma A (λ _, A))) a)
    (Int (vimage_singleton r a) A) _;
  assume y;
  apply ∧ᵢ
  { assume hy;
    have hR : π (Pair y a ∈ Int r (Sigma A (λ _, A)))
      { refine underD y a (Int r (Sigma A (λ _, A))) hy };
    have hyA : π (y ∈ A)
      { refine ∧ₑ₁ (Sigma_sq_pairD_h y a A
          (IntD2 (Pair y a) r (Sigma A (λ _, A)) hR)) };
    refine IntI y (vimage_singleton r a) A
      (underI y a r (IntD1 (Pair y a) r (Sigma A (λ _, A)) hR)) hyA }
  { assume hy;
    have hyA : π (y ∈ A) { refine IntD2 y (vimage_singleton r a) A hy };
    have hyr : π (Pair y a ∈ r)
      { refine underD y a r (IntD1 y (vimage_singleton r a) A hy) };
    refine underI y a (Int r (Sigma A (λ _, A)))
      (IntI (Pair y a) r (Sigma A (λ _, A)) hyr
        (SigmaI y a A (λ _, A) hyA haA)) }
end;

// Isabelle's lemma `wfrec_on` (renamed: the constant takes that name):
//   ⟦wf[A](r); a ∈ A⟧ ⟹
//     wfrec[A](r,a,H) = H(a, λx∈(r-``{a}) ∩ A. wfrec[A](r,x,H))
// isa: wfrec_on
opaque symbol wfrec_on_eq (A r a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (wf_on A r) → π (a ∈ A) →
  π (wfrec_on A r a H
     = H a (Lambda (Int (vimage_singleton r a) A) (λ x, wfrec_on A r x H))) ≔
begin
  assume A r a H hwf haA;
  have hl : π (Lambda (vimage_singleton (Int r (Sigma A (λ _, A))) a)
                 (λ x, wfrec (Int r (Sigma A (λ _, A))) x H)
               = Lambda (Int (vimage_singleton r a) A) (λ x, wfrec_on A r x H))
    { refine lam_cong (vimage_singleton (Int r (Sigma A (λ _, A))) a)
        (Int (vimage_singleton r a) A)
        (λ x, wfrec (Int r (Sigma A (λ _, A))) x H) (λ x, wfrec_on A r x H)
        (vimage_Int_square_sing_h A r a haA) _;
      assume x hx; refine eq_sym (wfrec_on_def A r x H) };
  refine eq_trans (wfrec_on_def A r a H) _;
  refine eq_trans (wfrec_eq (Int r (Sigma A (λ _, A))) a H
    (ind_eq (eq_sym (wf_on_def A r)) (λ p, p) hwf)) _;
  refine feq (H a) hl
end;

// wf_eq_minimal: wf(r) ⟷ (∀Q x. x ∈ Q ⟶ (∃z∈Q. ∀y. ⟨y,z⟩:r ⟶ y∉Q))
opaque symbol wf_eq_minimal (r : τ ι) :
  π (wf r ⇔ (`∀ (Q : τ ι), `∀ (x : τ ι), x ∈ Q ⇒
       Bex Q (λ z, `∀ (y : τ ι), Pair y z ∈ r ⇒ y ∉ Q))) ≔
begin
  assume r;
  apply ∧ᵢ
  { assume hwf Q x hxQ;
    refine ∨ₑ (wfD r hwf Q) _ _
    { assume hQ; refine ⊥ₑ (emptyE x (ind_eq (eq_sym hQ) (λ s, x ∈ s) hxQ)) }
    { assume h; refine h } }
  { assume h;
    rewrite wf_def;
    assume Z;
    refine ∨ₑ (em (Z = empty)) _ _
    { assume hZ; refine ∨ᵢ₁ hZ }
    { assume hZne;
      refine not_emptyE Z _ hZne _; assume x hx;
      refine ∨ᵢ₂ (h Z x hx) } }
end;
