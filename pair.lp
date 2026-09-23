// pair: ordered pairs, Sigma, fst/snd/split
//
// Isabelle source: pair.thy. Pair, fst, snd, split and Sigma are defined in
// ZF_Base.lp exactly as in Isabelle's ZF_Base.thy: Pair(a,b) ≡ {{a,a},{a,b}}
// (concrete, CLAUDE.md §3). fst(Pair a b) does NOT reduce definitionally —
// project with the proved lemmas fst_conv / snd_conv. Sections follow
// pair.thy. Port-shaped companions: Upair_eq_iff (doubleton_eq_iff on
// Upair), Pair_injectD (Pair_iff's forward direction as a conjunction),
// SigmaD (SigmaE's content as a bounded existential).

require open ZF.ZF_Base ZF.upair;

// ===========================================================================
// Lemmas for showing that ⟨a,b⟩ uniquely determines a and b
// ===========================================================================

// singleton_inject: {a} = {b} → a = b   (port helper)
opaque symbol singleton_inject (a b : τ ι) :
  π (singleton a = singleton b) → π (a = b) ≔
begin
  assume a b h;
  have ha : π (a ∈ singleton b) { rewrite (eq_sym h); refine singletonI a };
  refine ∧ₑ₁ (singleton_iff a b) ha
end;

opaque symbol singleton_eq_iff (a b : τ ι) :
  π (singleton a = singleton b ⇔ a = b) ≔
begin
  assume a b;
  apply ∧ᵢ
  { refine singleton_inject a b }
  { assume h; rewrite h; reflexivity }
end;

// Upair_comm: Upair(a,b) = Upair(b,a)   (port helper)
opaque symbol Upair_comm (a b : τ ι) : π (Upair a b = Upair b a) ≔
begin
  assume a b;
  refine equality_iffI (Upair a b) (Upair b a) _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    refine ∨ₑ (UpairD x a b hx) _ _
    { assume he; rewrite he; refine UpairI2 b a }
    { assume he; rewrite he; refine UpairI1 b a } }
  { assume hx;
    refine ∨ₑ (UpairD x b a hx) _ _
    { assume he; rewrite he; refine UpairI2 a b }
    { assume he; rewrite he; refine UpairI1 a b } }
end;

// Port companion of doubleton_eq_iff, on Upair:
// Upair(a,b) = Upair(c,d) ⟷ (a=c ∧ b=d) ∨ (a=d ∧ b=c)
opaque symbol Upair_eq_iff (a b c d : τ ι) :
  π (Upair a b = Upair c d ⇔ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ≔
begin
  assume a b c d;
  apply ∧ᵢ
  { assume heq;
    have hagcd : π (a = c ∨ a = d)
      { refine UpairD a c d _; rewrite (eq_sym heq); refine UpairI1 a b };
    have hbgcd : π (b = c ∨ b = d)
      { refine UpairD b c d _; rewrite (eq_sym heq); refine UpairI2 a b };
    have hcgab : π (c = a ∨ c = b)
      { refine UpairD c a b _; rewrite heq; refine UpairI1 c d };
    have hdgab : π (d = a ∨ d = b)
      { refine UpairD d a b _; rewrite heq; refine UpairI2 c d };
    refine ∨ₑ hagcd _ _
    { assume hac;
      refine ∨ₑ hbgcd _ _
      { assume hbc;
        refine ∨ᵢ₂ (∧ᵢ _ hbc);
        refine ∨ₑ hdgab _ _
        { assume hda; refine eq_sym hda }
        { assume hdb; rewrite hac; rewrite (eq_sym hbc); refine eq_sym hdb } }
      { assume hbd; refine ∨ᵢ₁ (∧ᵢ hac hbd) } }
    { assume had;
      refine ∨ₑ hbgcd _ _
      { assume hbc; refine ∨ᵢ₂ (∧ᵢ had hbc) }
      { assume hbd;
        refine ∨ᵢ₁ (∧ᵢ _ hbd);
        refine ∨ₑ hcgab _ _
        { assume hca; refine eq_sym hca }
        { assume hcb; rewrite had; rewrite (eq_sym hbd); refine eq_sym hcb } } } }
  { assume hdisj;
    refine ∨ₑ hdisj _ _
    { assume hc; rewrite (∧ₑ₁ hc); rewrite (∧ₑ₂ hc); reflexivity }
    { assume hc; rewrite (∧ₑ₁ hc); rewrite (∧ₑ₂ hc); refine Upair_comm d c } }
end;

// {x,y} = cons(x, cons(y, 0)) is the doubleton Upair(x,y).
private opaque symbol cons_doubleton_Upair (x y : τ ι) :
  π (cons x (cons y empty) = Upair x y) ≔
begin
  assume x y;
  refine equality_iffI (cons x (cons y empty)) (Upair x y) _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine ∨ₑ (∧ₑ₁ (cons_iff z x (cons y empty)) hz) _ _
    { assume h; rewrite h; refine UpairI1 x y }
    { assume h; rewrite (∧ₑ₁ (singleton_iff z y) h); refine UpairI2 x y } }
  { assume hz;
    refine ∨ₑ (UpairD z x y hz) _ _
    { assume h; rewrite h; refine consI1 x (cons y empty) }
    { assume h; rewrite h; refine consI2 y x (cons y empty) (consI1 y empty) } }
end;

// {a,b} = cons(a,{b}) is the unordered pair Upair(a,b) (port bridge lemma)
opaque symbol doubleton_eq_Upair (a b : τ ι) : π (cons a (singleton b) = Upair a b) ≔
begin
  assume a b; refine cons_doubleton_Upair a b
end;

// {a,b} = {c,d} ⟷ (a=c ∧ b=d) | (a=d ∧ b=c)
opaque symbol doubleton_eq_iff (a b c d : τ ι) :
  π (cons a (singleton b) = cons c (singleton d) ⇔
     ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ≔
begin
  assume a b c d;
  refine ind_eq (cons_doubleton_Upair a b)
    (λ s, (s = cons c (singleton d)) ⇔ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) _;
  refine ind_eq (cons_doubleton_Upair c d)
    (λ s, (Upair a b = s) ⇔ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) _;
  refine Upair_eq_iff a b c d
end;

// ===========================================================================
// Ordered pairs ⟨a,b⟩ = {{a,a},{a,b}}
// ===========================================================================

// Pair_eq_Upair: Isabelle's {{a,a},{a,b}} is the Kuratowski Upair form
// {{a},{a,b}} used by the proofs below (port bridge lemma).
opaque symbol Pair_eq_Upair (a b : τ ι) :
  π (Pair a b = Upair (singleton a) (Upair a b)) ≔
begin
  assume a b;
  rewrite Pair_def;
  rewrite cons_doubleton_Upair (cons a (cons a empty)) (cons a (cons b empty));
  rewrite cons_doubleton_Upair a b;
  rewrite cons_doubleton_Upair a a;
  refine equality_iffI (Upair (Upair a a) (Upair a b)) (Upair (singleton a) (Upair a b)) _;
  assume z;
  have hsing : π (Upair a a = singleton a)
    { refine equality_iffI (Upair a a) (singleton a) _;
      assume w;
      apply ∧ᵢ
      { assume hw; refine ∨ₑ (UpairD w a a hw) _ _
        { assume h; rewrite h; refine singletonI a }
        { assume h; rewrite h; refine singletonI a } }
      { assume hw; rewrite (∧ₑ₁ (singleton_iff w a) hw); refine UpairI1 a a } };
  rewrite hsing;
  refine ⇔_refl
end;

// lemmas Pair_inject1 = Pair_iff [THEN iffD1, THEN conjunct1]
opaque symbol Pair_inject1 (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (a = c) ≔
begin
  assume a b c d heq;
  have heq' : π (Upair (singleton a) (Upair a b) = Upair (singleton c) (Upair c d))
    { rewrite left (Pair_eq_Upair a b); rewrite left (Pair_eq_Upair c d); refine heq };
  have hcase : π ((singleton a = singleton c ∧ Upair a b = Upair c d) ∨
                  (singleton a = Upair c d ∧ Upair a b = singleton c))
    { refine ∧ₑ₁ (Upair_eq_iff (singleton a) (Upair a b) (singleton c) (Upair c d)) heq' };
  refine ∨ₑ hcase _ _
  { assume hc; refine singleton_inject a c (∧ₑ₁ hc) }
  { assume hc;
    have hsa : π (singleton a = Upair c d) { refine ∧ₑ₁ hc };
    have hcin : π (c ∈ singleton a) { rewrite hsa; refine UpairI1 c d };
    refine eq_sym (∧ₑ₁ (singleton_iff c a) hcin) }
end;

// lemmas Pair_inject2 = Pair_iff [THEN iffD1, THEN conjunct2]
opaque symbol Pair_inject2 (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (b = d) ≔
begin
  assume a b c d heq;
  have heq' : π (Upair (singleton a) (Upair a b) = Upair (singleton c) (Upair c d))
    { rewrite left (Pair_eq_Upair a b); rewrite left (Pair_eq_Upair c d); refine heq };
  have hcase : π ((singleton a = singleton c ∧ Upair a b = Upair c d) ∨
                  (singleton a = Upair c d ∧ Upair a b = singleton c))
    { refine ∧ₑ₁ (Upair_eq_iff (singleton a) (Upair a b) (singleton c) (Upair c d)) heq' };
  refine ∨ₑ hcase _ _
  { assume hc;
    have hac : π (a = c) { refine singleton_inject a c (∧ₑ₁ hc) };
    have hud : π (Upair a b = Upair c d) { refine ∧ₑ₂ hc };
    refine ∨ₑ (∧ₑ₁ (Upair_eq_iff a b c d) hud) _ _
    { assume h2; refine ∧ₑ₂ h2 }
    { assume h2;
      have had : π (a = d) { refine ∧ₑ₁ h2 };
      have hbc : π (b = c) { refine ∧ₑ₂ h2 };
      rewrite hbc; rewrite (eq_sym hac); refine had } }
  { assume hc;
    have hsa : π (singleton a = Upair c d) { refine ∧ₑ₁ hc };
    have hab : π (Upair a b = singleton c) { refine ∧ₑ₂ hc };
    have hbc : π (b = c) {
      have hbin : π (b ∈ singleton c) { rewrite (eq_sym hab); refine UpairI2 a b };
      refine ∧ₑ₁ (singleton_iff b c) hbin };
    have hac : π (a = c) {
      have hain : π (a ∈ singleton c) { rewrite (eq_sym hab); refine UpairI1 a b };
      refine ∧ₑ₁ (singleton_iff a c) hain };
    have hda : π (d = a) {
      have hdin : π (d ∈ singleton a) { rewrite hsa; refine UpairI2 c d };
      refine ∧ₑ₁ (singleton_iff d a) hdin };
    rewrite hbc; rewrite (eq_sym hac); refine eq_sym hda }
end;

// Port companion of Pair_inject: Pair_iff [THEN iffD1] as a conjunction.
opaque symbol Pair_injectD (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (a = c ∧ b = d) ≔
begin
  assume a b c d heq;
  apply ∧ᵢ
  { refine Pair_inject1 a b c d heq }
  { refine Pair_inject2 a b c d heq }
end;

opaque symbol Pair_iff (a b c d : τ ι) :
  π (Pair a b = Pair c d ⇔ (a = c ∧ b = d)) ≔
begin
  assume a b c d;
  apply ∧ᵢ
  { refine Pair_injectD a b c d }
  { assume h; rewrite (∧ₑ₁ h); rewrite (∧ₑ₂ h); reflexivity }
end;

// lemmas Pair_inject = Pair_iff [THEN iffD1, THEN conjE, elim!]
opaque symbol Pair_inject (a b c d : τ ι) (R : Prop) :
  π (Pair a b = Pair c d) → (π (a = c) → π (b = d) → π R) → π R ≔
begin
  assume a b c d R heq h;
  refine h (Pair_inject1 a b c d heq) (Pair_inject2 a b c d heq)
end;

opaque symbol Pair_not_0 (a b : τ ι) : π (Pair a b ≠ empty) ≔
begin
  assume a b heq;
  refine not_mem_empty (singleton a) _;
  rewrite (eq_sym heq);
  rewrite Pair_eq_Upair;
  refine UpairI1 (singleton a) (Upair a b)
end;

// lemmas Pair_neq_0 = Pair_not_0 [THEN notE, elim!]
opaque symbol Pair_neq_0 (a b : τ ι) (R : Prop) :
  π (Pair a b = empty) → π R ≔
begin
  assume a b R h;
  refine ⊥ₑ (Pair_not_0 a b h)
end;

// ⟨a,b⟩ = a is impossible: {a,a} ∈ ⟨a,b⟩ = a and a ∈ {a,a} (mem_asym).
opaque symbol Pair_neq_fst (a b : τ ι) (P : Prop) :
  π (Pair a b = a) → π P ≔
begin
  assume a b P heq;
  have hs : π (singleton a ∈ Pair a b)
    { rewrite Pair_eq_Upair; refine UpairI1 (singleton a) (Upair a b) };
  have hsa : π (singleton a ∈ a)
    { refine ind_eq (eq_sym heq) (λ s, singleton a ∈ s) hs };
  refine mem_asym a (singleton a) P (singletonI a) _;
  assume hn; refine hsa
end;

// ⟨a,b⟩ = b is impossible: {a,b} ∈ ⟨a,b⟩ = b and b ∈ {a,b} (mem_asym).
opaque symbol Pair_neq_snd (a b : τ ι) (P : Prop) :
  π (Pair a b = b) → π P ≔
begin
  assume a b P heq;
  have hs : π (Upair a b ∈ Pair a b)
    { rewrite Pair_eq_Upair; refine UpairI2 (singleton a) (Upair a b) };
  have hsb : π (Upair a b ∈ b)
    { refine ind_eq (eq_sym heq) (λ s, Upair a b ∈ s) hs };
  refine mem_asym b (Upair a b) P (UpairI2 a b) _;
  assume hn; refine hsb
end;

// Pair(a,b) is not transitive: transitivity would require a ∈ Pair(a,b),
// giving a = {a} or a = {a,b}, both implying a ∈ a (contradicts Foundation).
// (port helper)
opaque symbol Pair_not_Transset (a b : τ ι) :
  π (¬ (`∀ x : τ ι, x ∈ Pair a b ⇒ x ⊆ Pair a b)) ≔
begin
  assume a b hT;
  have hsin : π (singleton a ∈ Pair a b)
    { refine ind_eq (Pair_eq_Upair a b) (λ s, singleton a ∈ s)
        (UpairI1 (singleton a) (Upair a b)) };
  have hsub : π (singleton a ⊆ Pair a b)
    { refine hT (singleton a) hsin };
  have haP : π (a ∈ Pair a b)
    { refine hsub a (singletonI a) };
  have haU : π (a ∈ Upair (singleton a) (Upair a b))
    { refine ind_eq (eq_sym (Pair_eq_Upair a b)) (λ s, a ∈ s) haP };
  have hdisj : π (a = singleton a ∨ a = Upair a b)
    { refine UpairD a (singleton a) (Upair a b) haU };
  refine ∨ₑ hdisj _ _
  { assume heq;
    refine mem_not_refl a (ind_eq heq (λ s, a ∈ s) (singletonI a)) }
  { assume heq;
    refine mem_not_refl a (ind_eq heq (λ s, a ∈ s) (UpairI1 a b)) }
end;

// ===========================================================================
// Sigma: Disjoint Union of a Family of Sets
// ===========================================================================

// Sigma(A,B) ≡ ⋃x∈A. ⋃y∈B(x). {⟨x,y⟩}  (ZF_Base.lp). Membership, unfolded
// once (port helper): p ∈ Sigma(A,B) ⟷ ∃x∈A. ∃y∈B(x). p = ⟨x,y⟩.
opaque symbol Sigma_mem_iff (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B ⇔ Bex A (λ x, Bex (B x) (λ y, p = Pair x y))) ≔
begin
  assume p A B;
  rewrite Sigma_def;
  apply ∧ᵢ
  { assume hp;
    refine UN_E p A (λ x, Union (RepFun (B x) (λ y, cons (Pair x y) empty)))
      (Bex A (λ x, Bex (B x) (λ y, p = Pair x y))) hp _;
    assume x hx hpx;
    refine UN_E p (B x) (λ y, cons (Pair x y) empty)
      (Bex A (λ x, Bex (B x) (λ y, p = Pair x y))) hpx _;
    assume y hy hpy;
    refine ∃ᵢ x (∧ᵢ hx (∃ᵢ y (∧ᵢ hy (∧ₑ₁ (singleton_iff p (Pair x y)) hpy)))) }
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    refine UN_I x p A (λ x, Union (RepFun (B x) (λ y, cons (Pair x y) empty))) (∧ₑ₁ hx) _;
    refine UN_I y p (B x) (λ y, cons (Pair x y) empty) (∧ₑ₁ hy) _;
    rewrite (∧ₑ₂ hy); refine singletonI (Pair x y) }
end;

opaque symbol Sigma_iff (a b A : τ ι) (B : τ ι → τ ι) :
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
  { assume h;
    refine ∧ₑ₂ (Sigma_mem_iff (Pair a b) A B)
      (∃ᵢ a (∧ᵢ (∧ₑ₁ h) (∃ᵢ b (∧ᵢ (∧ₑ₂ h) (eq_refl (Pair a b)))))) }
end;

// SigmaI: x ∈ A → y ∈ B(x) → Pair(x,y) ∈ Sigma(A,B)
opaque symbol SigmaI (x y A : τ ι) (B : τ ι → τ ι) :
  π (x ∈ A) → π (y ∈ B x) → π (Pair x y ∈ Sigma A B) ≔
begin
  assume x y A B hxA hyB;
  refine ∧ₑ₂ (Sigma_iff x y A B) (∧ᵢ hxA hyB)
end;

// lemmas SigmaD1 = Sigma_iff [THEN iffD1, THEN conjunct1]
opaque symbol SigmaD1 (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (a ∈ A) ≔
begin
  assume a b A B h;
  refine ∧ₑ₁ (∧ₑ₁ (Sigma_iff a b A B) h)
end;

// lemmas SigmaD2 = Sigma_iff [THEN iffD1, THEN conjunct2]
opaque symbol SigmaD2 (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (b ∈ B a) ≔
begin
  assume a b A B h;
  refine ∧ₑ₂ (∧ₑ₁ (Sigma_iff a b A B) h)
end;

// Port companion of SigmaE: p ∈ Sigma(A,B) → ∃x∈A. ∃y∈B(x). p = ⟨x,y⟩
opaque symbol SigmaD (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y))) ≔
begin
  assume p A B hp;
  refine ∧ₑ₁ (Sigma_mem_iff p A B) hp
end;

// The general elimination rule
opaque symbol SigmaE (c A : τ ι) (B : τ ι → τ ι) (P : Prop) :
  π (c ∈ Sigma A B) →
  (Π (x y : τ ι), π (x ∈ A) → π (y ∈ B x) → π (c = Pair x y) → π P) →
  π P ≔
begin
  assume c A B P hc h;
  refine ∃ₑ (SigmaD c A B hc) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  refine h x y (∧ₑ₁ hx) (∧ₑ₁ hy) (∧ₑ₂ hy)
end;

opaque symbol SigmaE2 (a b A : τ ι) (B : τ ι → τ ι) (P : Prop) :
  π (Pair a b ∈ Sigma A B) → (π (a ∈ A) → π (b ∈ B a) → π P) → π P ≔
begin
  assume a b A B P h h1;
  refine h1 (SigmaD1 a b A B h) (SigmaD2 a b A B h)
end;

opaque symbol Sigma_cong (A A' : τ ι) (B B' : τ ι → τ ι) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (B x = B' x)) →
  π (Sigma A B = Sigma A' B') ≔
begin
  assume A A' B B' hA hB;
  refine equality_iffI _ _ _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine SigmaE p A B _ hp _;
    assume x y hx hy hpe;
    have hx' : π (x ∈ A') { refine ind_eq (eq_sym hA) (λ s, x ∈ s) hx };
    have hy' : π (y ∈ B' x) { refine ind_eq (eq_sym (hB x hx')) (λ s, y ∈ s) hy };
    rewrite hpe;
    refine SigmaI x y A' B' hx' hy' }
  { assume hp;
    refine SigmaE p A' B' _ hp _;
    assume x y hx hy hpe;
    have hx' : π (x ∈ A) { refine ind_eq hA (λ s, x ∈ s) hx };
    have hy' : π (y ∈ B x) { refine ind_eq (hB x hx) (λ s, y ∈ s) hy };
    rewrite hpe;
    refine SigmaI x y A B hx' hy' }
end;

opaque symbol Sigma_empty1 (B : τ ι → τ ι) : π (Sigma empty B = empty) ≔
begin
  assume B;
  refine equals0I _ _;
  assume p hp;
  refine SigmaE p empty B ⊥ hp _;
  assume x y hx hy hpe;
  refine not_mem_empty x hx
end;

opaque symbol Sigma_empty2 (A : τ ι) : π (Sigma A (λ _, empty) = empty) ≔
begin
  assume A;
  refine equals0I _ _;
  assume p hp;
  refine SigmaE p A (λ _, empty) ⊥ hp _;
  assume x y hx hy hpe;
  refine not_mem_empty y hy
end;

opaque symbol Sigma_empty_iff (A B : τ ι) :
  π (Sigma A (λ _, B) = empty ⇔ (A = empty ∨ B = empty)) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume h;
    refine ∨ₑ (em (A = empty)) _ _
    { assume hA; refine ∨ᵢ₁ hA }
    { assume hnA;
      refine ∨ᵢ₂ (equals0I B _);
      assume y hy;
      refine hnA (equals0I A _);
      assume x hx;
      refine not_mem_empty (Pair x y) _;
      rewrite left h;
      refine SigmaI x y A (λ _, B) hx hy } }
  { assume h;
    refine ∨ₑ h _ _
    { assume hA; rewrite hA; refine Sigma_empty1 (λ _, B) }
    { assume hB; rewrite hB; refine Sigma_empty2 A } }
end;

// ===========================================================================
// Projections fst and snd
// ===========================================================================

// fst(p) = THE a. ∃b. p = ⟨a,b⟩      snd(p) = THE b. ∃a. p = ⟨a,b⟩
opaque symbol fst_conv (a b : τ ι) : π (fst (Pair a b) = a) ≔
begin
  assume a b;
  rewrite fst_def;
  refine the_equality (λ x, `∃ (y : τ ι), Pair a b = Pair x y) a _ _
  { refine ∃ᵢ b (eq_refl (Pair a b)) }
  { assume x hx;
    refine ∃ₑ hx _;
    assume y hxy;
    refine eq_sym (Pair_inject1 a b x y hxy) }
end;

opaque symbol snd_conv (a b : τ ι) : π (snd (Pair a b) = b) ≔
begin
  assume a b;
  rewrite snd_def;
  refine the_equality (λ y, `∃ (x : τ ι), Pair a b = Pair x y) b _ _
  { refine ∃ᵢ a (eq_refl (Pair a b)) }
  { assume y hy;
    refine ∃ₑ hy _;
    assume x hxy;
    refine eq_sym (Pair_inject2 a b x y hxy) }
end;

opaque symbol fst_type (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (fst p ∈ A) ≔
begin
  assume p A B hp;
  refine SigmaE p A B _ hp _;
  assume x y hx hy hpeq;
  rewrite hpeq;
  rewrite (fst_conv x y);
  refine hx
end;

opaque symbol snd_type (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (snd p ∈ B (fst p)) ≔
begin
  assume p A B hp;
  refine SigmaE p A B _ hp _;
  assume x y hx hy hpeq;
  rewrite hpeq;
  rewrite (fst_conv x y);
  rewrite (snd_conv x y);
  refine hy
end;

// Surjective pairing on a Sigma: a ∈ Sigma(A,B) ⟹ ⟨fst(a),snd(a)⟩ = a
opaque symbol Pair_fst_snd_eq (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (Pair (fst p) (snd p) = p) ≔
begin
  assume p A B hp;
  refine SigmaE p A B _ hp _;
  assume x y hx hy hpeq;
  rewrite hpeq;
  rewrite (fst_conv x y);
  rewrite (snd_conv x y);
  reflexivity
end;

// ===========================================================================
// The Eliminator, split
// ===========================================================================

// split(λx y. c(x,y), ⟨a,b⟩) ≡ c(a,b) — Isabelle's meta-equality at any
// result type 'a; here object equality at any sort T. (The Isabelle name
// `split` is taken by the constant.)
// isa: split
opaque symbol split_Pair [T : Set] (c : τ ι → τ ι → τ T) (a b : τ ι) :
  π (split c (Pair a b) = c a b) ≔
begin
  assume T c a b;
  rewrite split_def;
  rewrite fst_conv;
  rewrite snd_conv;
  reflexivity
end;

opaque symbol split_type (p A : τ ι) (B : τ ι → τ ι)
  (c : τ ι → τ ι → τ ι) (C : τ ι → τ ι) :
  π (p ∈ Sigma A B) →
  (Π (x y : τ ι), π (x ∈ A) → π (y ∈ B x) → π (c x y ∈ C (Pair x y))) →
  π (split c p ∈ C p) ≔
begin
  assume p A B c C hp h;
  refine SigmaE p A B _ hp _;
  assume x y hx hy hpeq;
  rewrite hpeq;
  rewrite split_Pair;
  refine h x y hx hy
end;

opaque symbol expand_split [T : Set] (u A B : τ ι) (R : τ T → Prop)
  (c : τ ι → τ ι → τ T) :
  π (u ∈ Sigma A (λ _, B)) →
  π (R (split c u) ⇔ Ball A (λ x, Ball B (λ y, u = Pair x y ⇒ R (c x y)))) ≔
begin
  assume T u A B R c hu;
  refine SigmaE u A (λ _, B) _ hu _;
  assume x y hx hy hue;
  rewrite hue;
  rewrite split_Pair;
  apply ∧ᵢ
  { assume hR x' hx' y' hy' he;
    rewrite left (Pair_inject1 x y x' y' he);
    rewrite left (Pair_inject2 x y x' y' he);
    refine hR }
  { assume h; refine h x hx y hy (eq_refl (Pair x y)) }
end;

// ===========================================================================
// A version of split for Formulae: Result Type o
// ===========================================================================

opaque symbol splitI (R : τ ι → τ ι → Prop) (a b : τ ι) :
  π (R a b) → π (split R (Pair a b)) ≔
begin
  assume R a b h;
  rewrite split_Pair;
  refine h
end;

opaque symbol splitE (R : τ ι → τ ι → Prop) (z A : τ ι) (B : τ ι → τ ι)
  (P : Prop) :
  π (split R z) → π (z ∈ Sigma A B) →
  (Π (x y : τ ι), π (z = Pair x y) → π (R x y) → π P) → π P ≔
begin
  assume R z A B P hs hz h;
  refine SigmaE z A B P hz _;
  assume x y hx hy hze;
  refine h x y hze _;
  have hs' : π (split R (Pair x y)) { rewrite left hze; refine hs };
  rewrite left (split_Pair R x y);
  refine hs'
end;

opaque symbol splitD (R : τ ι → τ ι → Prop) (a b : τ ι) :
  π (split R (Pair a b)) → π (R a b) ≔
begin
  assume R a b h;
  rewrite left (split_Pair R a b);
  refine h
end;

// ===========================================================================
// Complex rules for Sigma
// ===========================================================================

opaque symbol split_paired_Bex_Sigma (A : τ ι) (B : τ ι → τ ι)
  (P : τ ι → Prop) :
  π (Bex (Sigma A B) P ⇔ Bex A (λ x, Bex (B x) (λ y, P (Pair x y)))) ≔
begin
  assume A B P;
  apply ∧ᵢ
  { assume h;
    refine ∃ₑ h _; assume z hz;
    refine SigmaE z A B _ (∧ₑ₁ hz) _;
    assume x y hx hy hze;
    refine ∃ᵢ x (∧ᵢ hx (∃ᵢ y (∧ᵢ hy _)));
    rewrite left hze;
    refine ∧ₑ₂ hz }
  { assume h;
    refine ∃ₑ h _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    refine ∃ᵢ (Pair x y) (∧ᵢ (SigmaI x y A B (∧ₑ₁ hx) (∧ₑ₁ hy)) (∧ₑ₂ hy)) }
end;

opaque symbol split_paired_Ball_Sigma (A : τ ι) (B : τ ι → τ ι)
  (P : τ ι → Prop) :
  π (Ball (Sigma A B) P ⇔ Ball A (λ x, Ball (B x) (λ y, P (Pair x y)))) ≔
begin
  assume A B P;
  apply ∧ᵢ
  { assume h x hx y hy; refine h (Pair x y) (SigmaI x y A B hx hy) }
  { assume h z hz;
    refine SigmaE z A B _ hz _;
    assume x y hx hy hze;
    rewrite hze;
    refine h x hx y hy }
end;
