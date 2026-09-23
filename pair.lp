// pair: ordered pairs, Sigma, fst/snd/split
//
// Isabelle source: pair.thy. Pair, fst, snd, split and Sigma are defined in
// ZF_Base.lp exactly as in Isabelle's ZF_Base.thy: Pair(a,b) ≡ {{a,a},{a,b}}
// (concrete, CLAUDE.md §3). fst(Pair a b) does NOT reduce definitionally —
// project with the proved lemmas fst_conv / snd_conv.

require open ZF.ZF_Base ZF.upair;

// ===========================================================================
// Helper lemmas (the Kuratowski pair needs doubleton/singleton reasoning)
// ===========================================================================

// the_equality now lives in ZF.upair (ε-free, next to The itself).

// singleton_inject: {a} = {b} → a = b
opaque symbol singleton_inject (a b : τ ι) :
  π (singleton a = singleton b) → π (a = b) ≔
begin
  assume a b h;
  have ha : π (a ∈ singleton b) { rewrite (eq_sym h); refine singletonI a };
  refine ∧ₑ₁ (singleton_iff a b) ha
end;

// Upair_comm: {a,b} = {b,a}
opaque symbol Upair_comm (a b : τ ι) : π (Upair a b = Upair b a) ≔
begin
  assume a b;
  refine equality_iffI (Upair a b) (Upair b a) _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    refine ∨ₑ (UpairE x a b hx) _ _
    { assume he; rewrite he; refine UpairI2 b a }
    { assume he; rewrite he; refine UpairI1 b a } }
  { assume hx;
    refine ∨ₑ (UpairE x b a hx) _ _
    { assume he; rewrite he; refine UpairI2 a b }
    { assume he; rewrite he; refine UpairI1 a b } }
end;

// doubleton_eq_iff: {a,b} = {c,d} ⟷ (a=c ∧ b=d) ∨ (a=d ∧ b=c)
opaque symbol doubleton_eq_iff (a b c d : τ ι) :
  π (Upair a b = Upair c d ⇔ ((a = c ∧ b = d) ∨ (a = d ∧ b = c))) ≔
begin
  assume a b c d;
  apply ∧ᵢ
  { assume heq;
    have hagcd : π (a = c ∨ a = d)
      { refine UpairE a c d _; rewrite (eq_sym heq); refine UpairI1 a b };
    have hbgcd : π (b = c ∨ b = d)
      { refine UpairE b c d _; rewrite (eq_sym heq); refine UpairI2 a b };
    have hcgab : π (c = a ∨ c = b)
      { refine UpairE c a b _; rewrite heq; refine UpairI1 c d };
    have hdgab : π (d = a ∨ d = b)
      { refine UpairE d a b _; rewrite heq; refine UpairI2 c d };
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

// ===========================================================================
// Ordered pair — Kuratowski encoding ⟨a,b⟩ = {{a}, {a,b}}
// ===========================================================================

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
    refine ∨ₑ (UpairE z x y hz) _ _
    { assume h; rewrite h; refine consI1 x (cons y empty) }
    { assume h; rewrite h; refine consI2 y x (cons y empty) (consI1 y empty) } }
end;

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
      { assume hw; refine ∨ₑ (UpairE w a a hw) _ _
        { assume h; rewrite h; refine singletonI a }
        { assume h; rewrite h; refine singletonI a } }
      { assume hw; rewrite (∧ₑ₁ (singleton_iff w a) hw); refine UpairI1 a a } };
  rewrite hsing;
  refine ⇔_refl
end;

opaque symbol Pair_inject1 (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (a = c) ≔
begin
  assume a b c d heq;
  have heq' : π (Upair (singleton a) (Upair a b) = Upair (singleton c) (Upair c d))
    { rewrite left (Pair_eq_Upair a b); rewrite left (Pair_eq_Upair c d); refine heq };
  have hcase : π ((singleton a = singleton c ∧ Upair a b = Upair c d) ∨
                  (singleton a = Upair c d ∧ Upair a b = singleton c))
    { refine ∧ₑ₁ (doubleton_eq_iff (singleton a) (Upair a b) (singleton c) (Upair c d)) heq' };
  refine ∨ₑ hcase _ _
  { assume hc; refine singleton_inject a c (∧ₑ₁ hc) }
  { assume hc;
    have hsa : π (singleton a = Upair c d) { refine ∧ₑ₁ hc };
    have hcin : π (c ∈ singleton a) { rewrite hsa; refine UpairI1 c d };
    refine eq_sym (∧ₑ₁ (singleton_iff c a) hcin) }
end;

// Injectivity: Pair(a,b) = Pair(c,d) → b = d
opaque symbol Pair_inject2 (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (b = d) ≔
begin
  assume a b c d heq;
  have heq' : π (Upair (singleton a) (Upair a b) = Upair (singleton c) (Upair c d))
    { rewrite left (Pair_eq_Upair a b); rewrite left (Pair_eq_Upair c d); refine heq };
  have hcase : π ((singleton a = singleton c ∧ Upair a b = Upair c d) ∨
                  (singleton a = Upair c d ∧ Upair a b = singleton c))
    { refine ∧ₑ₁ (doubleton_eq_iff (singleton a) (Upair a b) (singleton c) (Upair c d)) heq' };
  refine ∨ₑ hcase _ _
  { assume hc;
    have hac : π (a = c) { refine singleton_inject a c (∧ₑ₁ hc) };
    have hud : π (Upair a b = Upair c d) { refine ∧ₑ₂ hc };
    refine ∨ₑ (∧ₑ₁ (doubleton_eq_iff a b c d) hud) _ _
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

// Combined injectivity
opaque symbol Pair_inject (a b c d : τ ι) :
  π (Pair a b = Pair c d) → π (a = c ∧ b = d) ≔
begin
  assume a b c d heq;
  apply ∧ᵢ
  { refine Pair_inject1 a b c d heq }
  { refine Pair_inject2 a b c d heq }
end;

// Non-emptiness: Pair(a,b) ≠ ∅  (it is a Upair, which contains {a})
opaque symbol Pair_neq_0 (a b : τ ι) : π (Pair a b ≠ empty) ≔
begin
  assume a b heq;
  refine emptyE (singleton a) _;
  rewrite (eq_sym heq);
  rewrite Pair_eq_Upair;
  refine UpairI1 (singleton a) (Upair a b)
end;


// Pair(a,b) is not transitive: transitivity would require a ∈ Pair(a,b),
// giving a = {a} or a = {a,b}, both implying a ∈ a (contradicts Foundation).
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
    { refine UpairE a (singleton a) (Upair a b) haU };
  refine ∨ₑ hdisj _ _
  { assume heq;
    refine mem_irrefl a (ind_eq heq (λ s, a ∈ s) (singletonI a)) }
  { assume heq;
    refine mem_irrefl a (ind_eq heq (λ s, a ∈ s) (UpairI1 a b)) }
end;

// ---------------------------------------------------------------------------
// Projections fst/snd via definite description, and their conversions
// ---------------------------------------------------------------------------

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

// ---------------------------------------------------------------------------
// split — split(c, p) = c(fst(p), snd(p))
// ---------------------------------------------------------------------------

// ---------------------------------------------------------------------------
// Sigma — dependent product (set of ordered pairs)
// ---------------------------------------------------------------------------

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

// SigmaI: x ∈ A → y ∈ B(x) → Pair(x,y) ∈ Sigma(A,B)
opaque symbol SigmaI (x y A : τ ι) (B : τ ι → τ ι) :
  π (x ∈ A) → π (y ∈ B x) → π (Pair x y ∈ Sigma A B) ≔
begin
  assume x y A B hxA hyB;
  refine ∧ₑ₂ (Sigma_mem_iff (Pair x y) A B)
    (∃ᵢ x (∧ᵢ hxA (∃ᵢ y (∧ᵢ hyB (eq_refl (Pair x y))))))
end;

// SigmaE: p ∈ Sigma(A,B) → ∃x ∈ A. ∃y ∈ B(x). p = Pair(x,y)
opaque symbol SigmaE (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y))) ≔
begin
  assume p A B hp;
  refine ∧ₑ₁ (Sigma_mem_iff p A B) hp
end;

// SigmaD1: p ∈ Sigma(A,B) → fst(p) ∈ A
opaque symbol SigmaD1 (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (fst p ∈ A) ≔
begin
  assume p A B hp;
  have hbex : π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y)))
    { refine SigmaE p A B hp };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  rewrite hpeq;
  rewrite (fst_conv x y);
  refine hxA
end;

// SigmaD2: p ∈ Sigma(A,B) → snd(p) ∈ B(fst(p))
opaque symbol SigmaD2 (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (snd p ∈ B (fst p)) ≔
begin
  assume p A B hp;
  have hbex : π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y)))
    { refine SigmaE p A B hp };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  have hyB : π (y ∈ B x) { refine ∧ₑ₁ hy };
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  rewrite hpeq;
  rewrite (fst_conv x y);
  rewrite (snd_conv x y);
  refine hyB
end;

// Pair_fst_snd (surjective pairing): every element of a Sigma equals the pair
// of its projections.  p ∈ Sigma(A,B) → Pair(fst p, snd p) = p.
opaque symbol Pair_fst_snd (p A : τ ι) (B : τ ι → τ ι) :
  π (p ∈ Sigma A B) → π (Pair (fst p) (snd p) = p) ≔
begin
  assume p A B hp;
  refine ∃ₑ (SigmaE p A B hp) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  have hfst : π (fst p = x) { rewrite hpeq; refine fst_conv x y };
  have hsnd : π (snd p = y) { rewrite hpeq; refine snd_conv x y };
  rewrite hfst; rewrite hsnd; rewrite hpeq; reflexivity
end;

