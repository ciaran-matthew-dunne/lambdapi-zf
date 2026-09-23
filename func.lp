// func: functions, function application, λ-abstraction, restriction, images
//
// Isabelle source: func.thy. function, fapply (Isabelle's `apply`), Lambda,
// Pi, restrict, Image and vimage are defined in ZF_Base.lp exactly as in
// Isabelle's ZF_Base.thy; `update` is defined here (func.thy §10).
//
// Every func.thy fact is ported under its Isabelle name, in func.thy's
// section order (a few early port helpers — LambdaI, Lambda_function, beta,
// lam_type, Pi_iff, fapply_type, … — sit before the section that states them
// in Isabelle, because the helpers below them are proved with them).
// Port helpers with non-Isabelle names are kept for downstream modules:
// Pi_function (= fun_is_function), Pi_subset_Sigma (= fun_is_rel),
// Pi_apply_Pair / fapply_type (= apply_Pair / apply_type, other argument
// order), LambdaI (= lamI), restrict_apply, lam_cong_Ball,
// function_apply_iff, Image_fun_iff/Image_fun_eq/Image_mono/Image_fun_subset.

require open ZF.ZF_Base ZF.upair ZF.pair ZF.equalities ZF.Sum;

// functionD: unfold a function-hypothesis to its ∀-form (via function_def).
opaque symbol functionD (f : τ ι) :
  π (function f) →
  π (`∀ (x : τ ι), `∀ (y : τ ι), `∀ (yp : τ ι),
     Pair x y ∈ f ⇒ Pair x yp ∈ f ⇒ y = yp) ≔
begin
  assume f h x y yp h1 h2;
  have hf : π (`∀ (x : τ ι), `∀ (y : τ ι),
       Pair x y ∈ f ⇒ (`∀ (y' : τ ι), Pair x y' ∈ f ⇒ y = y'))
    { refine ind_eq (eq_sym (function_def f)) (λ p, p) h };
  refine hf x y h1 yp h2
end;

// ---------------------------------------------------------------------------
// Private helpers: Isabelle-shaped eliminations and a few upstream facts
// (ZF_Base/upair/pair/equalities) that are not yet ported there in this form.
// ---------------------------------------------------------------------------

// ZF_Base.thy UnionE_bex: ⟦A ∈ ⋃(C); ⋀B. ⟦A ∈ B; B ∈ C⟧ ⟹ R⟧ ⟹ R
private opaque symbol UnionE_h (A C : τ ι) (R : Prop) :
  π (A ∈ Union C) → (Π (B : τ ι), π (A ∈ B) → π (B ∈ C) → π R) → π R ≔
begin
  assume A C R h hR;
  refine ∃ₑ (∧ₑ₁ (Union_iff A C) h) _; assume B hB;
  refine hR B (∧ₑ₂ hB) (∧ₑ₁ hB)
end;

// equalities.thy domainE_ex: ⟦a ∈ domain(r); ⋀y. ⟨a,y⟩ ∈ r ⟹ R⟧ ⟹ R
private opaque symbol domainE_h (a r : τ ι) (R : Prop) :
  π (a ∈ domain r) → (Π (y : τ ι), π (Pair a y ∈ r) → π R) → π R ≔
begin
  assume a r R h hR;
  refine ∃ₑ (∧ₑ₁ (domain_iff a r) h) _; assume y hy; refine hR y hy
end;

// equalities.thy rangeE_ex: ⟦b ∈ range(r); ⋀x. ⟨x,b⟩ ∈ r ⟹ R⟧ ⟹ R
private opaque symbol rangeE_h (b r : τ ι) (R : Prop) :
  π (b ∈ range r) → (Π (x : τ ι), π (Pair x b ∈ r) → π R) → π R ≔
begin
  assume b r R h hR;
  refine ∃ₑ (rangeE_ex b r h) _; assume x hx; refine hR x hx
end;

// equalities.thy converseE_ex: ⟦yx ∈ converse(r); ⋀x y. ⟦yx=⟨y,x⟩; ⟨x,y⟩ ∈ r⟧ ⟹ R⟧ ⟹ R
private opaque symbol converseE_h (yx r : τ ι) (R : Prop) :
  π (yx ∈ converse r) →
  (Π (x y : τ ι), π (yx = Pair y x) → π (Pair x y ∈ r) → π R) → π R ≔
begin
  assume yx r R h hR;
  refine ∃ₑ (converseE_ex yx r h) _; assume y hy;
  refine ∃ₑ hy _; assume x hx;
  refine hR x y (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

// pair.thy SigmaD: ⟦c ∈ Sigma(A,B); ⋀x y. ⟦x ∈ A; y ∈ B(x); c=⟨x,y⟩⟧ ⟹ R⟧ ⟹ R
private opaque symbol SigmaE_h (c A : τ ι) (B : τ ι → τ ι) (R : Prop) :
  π (c ∈ Sigma A B) →
  (Π (x y : τ ι), π (x ∈ A) → π (y ∈ B x) → π (c = Pair x y) → π R) → π R ≔
begin
  assume c A B R h hR;
  refine ∃ₑ (∧ₑ₁ (Sigma_mem_iff c A B) h) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  refine hR x y (∧ₑ₁ hx) (∧ₑ₁ hy) (∧ₑ₂ hy)
end;

// pair.thy Sigma_iff: ⟨a,b⟩ ∈ Sigma(A,B) ⟷ a ∈ A ∧ b ∈ B(a)
private opaque symbol Sigma_iff_h (a b A : τ ι) (B : τ ι → τ ι) :
  π ((Pair a b ∈ Sigma A B) ⇔ (a ∈ A ∧ b ∈ B a)) ≔
begin
  assume a b A B;
  apply ∧ᵢ
  { assume h;
    refine SigmaE_h (Pair a b) A B (a ∈ A ∧ b ∈ B a) h _;
    assume x y hx hy heq;
    rewrite (Pair_inject1 a b x y heq); rewrite (Pair_inject2 a b x y heq);
    refine ∧ᵢ hx hy }
  { assume h; refine SigmaI a b A B (∧ₑ₁ h) (∧ₑ₂ h) }
end;

// pair.thy fst_type: ⟨a,b⟩ ∈ Sigma(A,B) ⟹ a ∈ A
private opaque symbol SigmaD1_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (a ∈ A) ≔
begin
  assume a b A B h; refine ∧ₑ₁ (∧ₑ₁ (Sigma_iff_h a b A B) h)
end;

// pair.thy snd_type: ⟨a,b⟩ ∈ Sigma(A,B) ⟹ b ∈ B(a)
private opaque symbol SigmaD2_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (b ∈ B a) ≔
begin
  assume a b A B h; refine ∧ₑ₂ (∧ₑ₁ (Sigma_iff_h a b A B) h)
end;

// pair.thy Sigma_cong
private opaque symbol Sigma_cong_h (A A' : τ ι) (B B' : τ ι → τ ι) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (B x = B' x)) →
  π (Sigma A B = Sigma A' B') ≔
begin
  assume A A' B B' hA hB;
  rewrite hA;
  refine equality_iffI (Sigma A' B) (Sigma A' B') _;
  assume c; apply ∧ᵢ
  { assume hc; refine SigmaE_h c A' B (c ∈ Sigma A' B') hc _;
    assume x y hx hy heq; rewrite heq;
    refine SigmaI x y A' B' hx _; rewrite left (hB x hx); refine hy }
  { assume hc; refine SigmaE_h c A' B' (c ∈ Sigma A' B) hc _;
    assume x y hx hy heq; rewrite heq;
    refine SigmaI x y A' B hx _; rewrite (hB x hx); refine hy }
end;

// equalities.thy cons_eq: {a} ∪ B = cons(a,B)
private opaque symbol cons_eq_h (a B : τ ι) : π (Un (singleton a) B = cons a B) ≔
begin
  assume a B;
  refine equality_iffI (Un (singleton a) B) (cons a B) _;
  assume x; apply ∧ᵢ
  { assume hx; refine ∨ₑ (∧ₑ₁ (Un_iff x (singleton a) B) hx) _ _
    { assume h; refine ∧ₑ₂ (cons_iff x a B) (∨ᵢ₁ (∧ₑ₁ (singleton_iff x a) h)) }
    { assume h; refine consI2 x a B h } }
  { assume hx; refine ∨ₑ (∧ₑ₁ (cons_iff x a B) hx) _ _
    { assume h; refine UnI1 x (singleton a) B (∧ₑ₂ (singleton_iff x a) h) }
    { assume h; refine UnI2 x (singleton a) B h } }
end;

// upair.thy cons_absorb: a ∈ B ⟹ cons(a,B) = B
private opaque symbol cons_absorb_h (a B : τ ι) : π (a ∈ B) → π (cons a B = B) ≔
begin
  assume a B ha;
  refine equality_iffI (cons a B) B _;
  assume x; apply ∧ᵢ
  { assume hx; refine ∨ₑ (∧ₑ₁ (cons_iff x a B) hx) _ (λ h, h);
    assume e; rewrite e; refine ha }
  { assume hx; refine consI2 x a B hx }
end;

// relation(r) as an elimination: every element of r is a pair.
private opaque symbol relationD_h (r z : τ ι) (R : Prop) :
  π (relation r) → π (z ∈ r) → (Π (x y : τ ι), π (z = Pair x y) → π R) → π R ≔
begin
  assume r z R hr hz hR;
  have hr' : π (Ball r (λ w, `∃ (x : τ ι), `∃ (y : τ ι), w = Pair x y))
    { refine ind_eq (eq_sym (relation_def r)) (λ p, p) hr };
  refine ∃ₑ (hr' z hz) _; assume x hx;
  refine ∃ₑ hx _; assume y hy; refine hR x y hy
end;

// f`a only depends on the pairs ⟨a,y⟩ ∈ f  (f`a ≡ ⋃(f``{a}))
private opaque symbol fapply_cong_h (r s a : τ ι) :
  (Π (y : τ ι), π (Pair a y ∈ r) → π (Pair a y ∈ s)) →
  (Π (y : τ ι), π (Pair a y ∈ s) → π (Pair a y ∈ r)) →
  π (fapply r a = fapply s a) ≔
begin
  assume r s a h1 h2;
  have hI : π (Image r (singleton a) = Image s (singleton a))
    { refine equality_iffI (Image r (singleton a)) (Image s (singleton a)) _;
      assume y; apply ∧ᵢ
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y a s) (h1 y (∧ₑ₁ (image_singleton_iff y a r) hy)) }
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y a r) (h2 y (∧ₑ₁ (image_singleton_iff y a s) hy)) } };
  rewrite (fapply_def r a); rewrite (fapply_def s a);
  rewrite hI; reflexivity
end;

// ===========================================================================
// Key Theorems
// ===========================================================================

// ---------------------------------------------------------------------------
// Lambda membership: Pair(a, b(a)) ∈ Lambda(A, b) when a ∈ A
// ---------------------------------------------------------------------------

opaque symbol LambdaI (a A : τ ι) (b : τ ι → τ ι) :
  π (a ∈ A) → π (Pair a (b a) ∈ Lambda A b) ≔
begin
  assume a A b ha;
  rewrite Lambda_def;
  refine RepFunI a A (λ x, Pair x (b x)) ha
end;

// Lambda is a function
opaque symbol Lambda_function (A : τ ι) (b : τ ι → τ ι) :
  π (function (Lambda A b)) ≔
begin
  assume A b;
  rewrite function_def;
  assume x y h1 yp h2;
  // h1 : Pair(x,y) ∈ Lambda(A,b) — unfold to RepFun form via Lambda_def
  // h2 : Pair(x,yp) ∈ Lambda(A,b)
  have h1' : π (Pair x y ∈ RepFun A (λ z, Pair z (b z)))
    { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, Pair x y ∈ s) h1 };
  have h2' : π (Pair x yp ∈ RepFun A (λ z, Pair z (b z)))
    { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, Pair x yp ∈ s) h2 };
  have hbex1 : π (Bex A (λ z, Pair x y = Pair z (b z)))
    { refine ∧ₑ₁ (RepFun_iff (Pair x y) A (λ z, Pair z (b z))) h1' };
  have hbex2 : π (Bex A (λ z, Pair x yp = Pair z (b z)))
    { refine ∧ₑ₁ (RepFun_iff (Pair x yp) A (λ z, Pair z (b z))) h2' };
  refine ∃ₑ hbex1 _;
  assume z1 hz1;
  have hz1A : π (z1 ∈ A) { refine ∧ₑ₁ hz1 };
  have heq1 : π (Pair x y = Pair z1 (b z1)) { refine ∧ₑ₂ hz1 };
  have hy : π (y = b z1) { refine Pair_inject2 x y z1 (b z1) heq1 };
  have hxz1 : π (x = z1) { refine Pair_inject1 x y z1 (b z1) heq1 };
  refine ∃ₑ hbex2 _;
  assume z2 hz2;
  have heq2 : π (Pair x yp = Pair z2 (b z2)) { refine ∧ₑ₂ hz2 };
  have hyp : π (yp = b z2) { refine Pair_inject2 x yp z2 (b z2) heq2 };
  have hxz2 : π (x = z2) { refine Pair_inject1 x yp z2 (b z2) heq2 };
  // z1 = x = z2, so b(z1) = b(z2)
  have hxz1s : π (z1 = x) { symmetry; apply hxz1 };
  have hz12 : π (z1 = z2)
    { rewrite hxz1s; apply hxz2 };
  rewrite hy; rewrite hyp;
  rewrite hz12; reflexivity
end;

// function_apply_equality: ⟨a,b⟩ ∈ f → function(f) → f`a = b.
// With Isabelle's f`a ≡ ⋃(f``{a}): f``{a} = {b} by functionality, ⋃{b} = b.
opaque symbol function_apply_equality (a b f : τ ι) :
  π (Pair a b ∈ f) → π (function f) → π (fapply f a = b) ≔
begin
  assume a b f hmem hfunc;
  rewrite fapply_def;
  have himg : π (Image f (singleton a) = singleton b)
    { refine equality_iffI (Image f (singleton a)) (singleton b) _;
      assume y;
      apply ∧ᵢ
      { assume hy;
        refine ∧ₑ₂ (singleton_iff y b) _;
        refine functionD f hfunc a y b (∧ₑ₁ (image_singleton_iff y a f) hy) hmem }
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y a f) _;
        rewrite (∧ₑ₁ (singleton_iff y b) hy); refine hmem } };
  rewrite himg;
  refine equality_iffI (Union (singleton b)) b _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    refine ∃ₑ (UnionE_bex x (singleton b) hx) _; assume B hB;
    rewrite left (∧ₑ₁ (singleton_iff B b) (∧ₑ₁ hB)); refine ∧ₑ₂ hB }
  { assume hx; refine UnionI x b (singleton b) hx (singletonI b) }
end;

opaque symbol apply_0 (a f : τ ι) :
  π (a ∉ domain f) → π (fapply f a = empty) ≔
begin
  assume a f hna;
  rewrite fapply_def;
  refine equals0I (Union (Image f (singleton a))) _;
  assume x hx;
  refine ∃ₑ (UnionE_bex x (Image f (singleton a)) hx) _; assume B hB;
  refine hna (domainI a B f (∧ₑ₁ (image_singleton_iff B a f) (∧ₑ₁ hB)))
end;

// ---------------------------------------------------------------------------
// Beta: a ∈ A → fapply(Lambda(A,b), a) = b(a)
// ---------------------------------------------------------------------------

opaque symbol beta (A : τ ι) (b : τ ι → τ ι) (a : τ ι) :
  π (a ∈ A) → π (fapply (Lambda A b) a = b a) ≔
begin
  assume A b a ha;
  refine function_apply_equality a (b a) (Lambda A b) (LambdaI a A b ha)
    (Lambda_function A b)
end;

// ---------------------------------------------------------------------------
// Lambda domain: domain(Lambda(A,b)) = A  (we prove ⊇ and ⊆)
// ---------------------------------------------------------------------------

opaque symbol Lambda_domain_subset (A : τ ι) (b : τ ι → τ ι) :
  π (A ⊆ domain (Lambda A b)) ≔
begin
  assume A b x hx;
  refine domainI x (b x) (Lambda A b) (LambdaI x A b hx)
end;

opaque symbol domain_Lambda_subset (A : τ ι) (b : τ ι → τ ι) :
  π (domain (Lambda A b) ⊆ A) ≔
begin
  assume A b x hx;
  have hex : π (`∃ (y : τ ι), Pair x y ∈ Lambda A b)
    { refine domainE_ex x (Lambda A b) hx };
  refine ∃ₑ hex _;
  assume y hy;
  have hy' : π (Pair x y ∈ RepFun A (λ z, Pair z (b z)))
    { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, Pair x y ∈ s) hy };
  have hbex : π (Bex A (λ z, Pair x y = Pair z (b z)))
    { refine ∧ₑ₁ (RepFun_iff (Pair x y) A (λ z, Pair z (b z))) hy' };
  refine ∃ₑ hbex _;
  assume z hz;
  have hzA : π (z ∈ A) { refine ∧ₑ₁ hz };
  have heq : π (Pair x y = Pair z (b z)) { refine ∧ₑ₂ hz };
  have hxz : π (x = z) { refine Pair_inject1 x y z (b z) heq };
  rewrite hxz; apply hzA
end;

// ---------------------------------------------------------------------------
// Lambda subset Sigma: Lambda(A,b) ⊆ Sigma(A, B) when ∀x∈A. b(x) ∈ B(x)
// ---------------------------------------------------------------------------

opaque symbol Lambda_subset_Sigma (A : τ ι) (b : τ ι → τ ι) (B : τ ι → τ ι) :
  π (Ball A (λ x, b x ∈ B x)) → π (Lambda A b ⊆ Sigma A B) ≔
begin
  assume A b B hall p hp;
  // p ∈ Lambda(A,b) = RepFun(A, λx. Pair(x,b(x)))
  have hp' : π (p ∈ RepFun A (λ x, Pair x (b x)))
    { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, p ∈ s) hp };
  have hbex : π (Bex A (λ x, p = Pair x (b x)))
    { refine ∧ₑ₁ (RepFun_iff p A (λ x, Pair x (b x))) hp' };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hpeq : π (p = Pair x (b x)) { refine ∧ₑ₂ hx };
  have hbxB : π (b x ∈ B x) { refine hall x hxA };
  rewrite hpeq;
  refine SigmaI x (b x) A B hxA hbxB
end;

// ---------------------------------------------------------------------------
// lam_type: Ball A (λ x, b(x) ∈ B(x)) → Lambda(A,b) ∈ Pi(A,B)
// ---------------------------------------------------------------------------

opaque symbol lam_type (A : τ ι) (b : τ ι → τ ι) (B : τ ι → τ ι) :
  π (Ball A (λ x, b x ∈ B x)) → π (Lambda A b ∈ Pi A B) ≔
begin
  assume A b B hall;
  // Pi(A,B) = Collect(Pow(Sigma(A,B)), λ f. A ⊆ domain(f) ∧ function(f))
  rewrite Pi_def;
  refine CollectI (Lambda A b) (Pow (Sigma A B))
    (λ f, A ⊆ domain f ∧ function f) _ _
  { // Lambda(A,b) ∈ Pow(Sigma(A,B))
    refine PowI (Lambda A b) (Sigma A B) (Lambda_subset_Sigma A b B hall) }
  { // A ⊆ domain(Lambda(A,b)) ∧ function(Lambda(A,b))
    apply ∧ᵢ
    { refine Lambda_domain_subset A b }
    { refine Lambda_function A b } }
end;

// ---------------------------------------------------------------------------
// Pi implies function and relation
// ---------------------------------------------------------------------------

opaque symbol Pi_function (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (function f) ≔
begin
  assume f A B hf;
  // Pi(A,B) = Collect(Pow(Sigma(A,B)), λ f. A ⊆ domain(f) ∧ function(f))
  have hf' : π (f ∈ Collect (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g))
    { refine ind_eq (eq_sym (Pi_def A B)) (λ s, f ∈ s) hf };
  have hcond : π (A ⊆ domain f ∧ function f)
    { refine CollectD2 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) hf' };
  refine ∧ₑ₂ hcond
end;

opaque symbol Pi_relation (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (relation f) ≔
begin
  assume f A B hf;
  // f ∈ Pow(Sigma(A,B)), so f ⊆ Sigma(A,B)
  have hf' : π (f ∈ Collect (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g))
    { refine ind_eq (eq_sym (Pi_def A B)) (λ s, f ∈ s) hf };
  have hpow : π (f ∈ Pow (Sigma A B))
    { refine CollectD1 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) hf' };
  have hsub : π (f ⊆ Sigma A B) { refine PowD f (Sigma A B) hpow };
  // relation(f) = ∀p∈f. ∃x y. p = Pair(x,y)
  rewrite relation_def;
  assume p hp;
  // p ∈ f and f ⊆ Sigma(A,B), so p ∈ Sigma(A,B)
  have hpS : π (p ∈ Sigma A B) { refine hsub p hp };
  // By SigmaD: ∃x∈A. ∃y∈B(x). p = Pair(x,y)
  have hbex : π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y)))
    { refine SigmaD p A B hpS };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hbex2 : π (Bex (B x) (λ y, p = Pair x y)) { refine ∧ₑ₂ hx };
  refine ∃ₑ hbex2 _;
  assume y hy;
  have hyB : π (y ∈ B x) { refine ∧ₑ₁ hy };
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  refine ∃ᵢ x (∃ᵢ y hpeq)
end;

// Image_fun_iff: for a FUNCTION f, z ∈ f``C ⟷ ∃x ∈ C ∩ domain(f). z = f`x
// (port helper; Isabelle's relational image_iff lives in equalities.lp).
opaque symbol Image_fun_iff (z f C : τ ι) :
  π (function f) →
  π ((z ∈ Image f C) ⇔ Bex (Int C (domain f)) (λ x, z = fapply f x)) ≔
begin
  assume z f C hf;
  apply ∧ᵢ
  { assume hz;
    refine imageE z f C (Bex (Int C (domain f)) (λ x, z = fapply f x)) hz _;
    assume x hxz hxC;
    refine ∃ᵢ x (∧ᵢ (IntI x C (domain f) hxC (domainI x z f hxz)) _);
    symmetry; refine function_apply_equality x z f hxz hf }
  { assume h;
    refine ∃ₑ h _; assume x hx;
    have hxd : π (x ∈ domain f) { refine IntD2 x C (domain f) (∧ₑ₁ hx) };
    refine ∃ₑ (domainE_ex x f hxd) _; assume y hy;
    refine imageI x z f C _ (IntD1 x C (domain f) (∧ₑ₁ hx));
    rewrite (∧ₑ₂ hx); rewrite (function_apply_equality x y f hy hf); refine hy }
end;

// Image_fun_eq: for a FUNCTION f, f``C = {f`x. x ∈ C ∩ domain(f)} (port helper)
opaque symbol Image_fun_eq (f C : τ ι) :
  π (function f) → π (Image f C = RepFun (Int C (domain f)) (λ x, fapply f x)) ≔
begin
  assume f C hf;
  refine equality_iffI (Image f C) (RepFun (Int C (domain f)) (λ x, fapply f x)) _;
  assume z;
  apply ∧ᵢ
  { assume hz; refine ∧ₑ₂ (RepFun_iff z (Int C (domain f)) (λ x, fapply f x))
      (∧ₑ₁ (Image_fun_iff z f C hf) hz) }
  { assume hz; refine ∧ₑ₂ (Image_fun_iff z f C hf)
      (∧ₑ₁ (RepFun_iff z (Int C (domain f)) (λ x, fapply f x)) hz) }
end;

// Pi_iff (Isabelle func.thy): membership in Pi unpacked to its three parts.
// The one-stop interface for Pi — use it instead of unfolding Pi_def raw.
opaque symbol Pi_iff (f A : τ ι) (B : τ ι → τ ι) :
  π ((f ∈ Pi A B) ⇔ (function f ∧ (f ⊆ Sigma A B ∧ A ⊆ domain f))) ≔
begin
  assume f A B;
  rewrite Pi_def;
  apply ∧ᵢ
  { assume h;
    have h1 : π (f ∈ Pow (Sigma A B))
      { refine CollectD1 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) h };
    have h2 : π (A ⊆ domain f ∧ function f)
      { refine CollectD2 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) h };
    refine ∧ᵢ (∧ₑ₂ h2) (∧ᵢ (PowD f (Sigma A B) h1) (∧ₑ₁ h2)) }
  { assume h;
    refine CollectI f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g)
      (PowI f (Sigma A B) (∧ₑ₁ (∧ₑ₂ h))) (∧ᵢ (∧ₑ₂ (∧ₑ₂ h)) (∧ₑ₁ h)) }
end;

// ===========================================================================
// The Pi Operator: Dependent Function Space   (func.thy §1)
// ===========================================================================

opaque symbol subset_Sigma_imp_relation (r A : τ ι) (B : τ ι → τ ι) :
  π (r ⊆ Sigma A B) → π (relation r) ≔
begin
  assume r A B hsub;
  rewrite relation_def;
  assume z hz;
  refine SigmaE_h z A B (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y) (hsub z hz) _;
  assume x y hx hy heq;
  refine ∃ᵢ x (∃ᵢ y heq)
end;

opaque symbol relation_converse_converse (r : τ ι) :
  π (relation r) → π (converse (converse r) = r) ≔
begin
  assume r hr;
  refine equality_iffI (converse (converse r)) r _;
  assume z; apply ∧ᵢ
  { assume hz;
    refine converseE_h z (converse r) (z ∈ r) hz _;
    assume x y heq hxy;
    rewrite heq;
    refine converseD x y r hxy }
  { assume hz;
    refine relationD_h r z (z ∈ converse (converse r)) hr hz _;
    assume x y heq;
    have hxy : π (Pair x y ∈ r) { rewrite left heq; refine hz };
    rewrite heq;
    refine converseI y x (converse r) (converseI x y r hxy) }
end;

// For upward compatibility with the former definition
opaque symbol Pi_iff_old (f A : τ ι) (B : τ ι → τ ι) :
  π ((f ∈ Pi A B) ⇔ (f ⊆ Sigma A B ∧ Ball A (λ x, Ex1 (λ y, Pair x y ∈ f)))) ≔
begin
  assume f A B;
  apply ∧ᵢ
  { assume hf;
    have hp : π (function f ∧ (f ⊆ Sigma A B ∧ A ⊆ domain f))
      { refine ∧ₑ₁ (Pi_iff f A B) hf };
    refine ∧ᵢ (∧ₑ₁ (∧ₑ₂ hp)) _;
    assume x hx;
    refine domainE_h x f (Ex1 (λ y, Pair x y ∈ f)) (∧ₑ₂ (∧ₑ₂ hp) x hx) _;
    assume y hy;
    refine ∃ᵢ y (∧ᵢ hy _);
    assume y' hy';
    refine functionD f (∧ₑ₁ hp) x y' y hy' hy }
  { assume h;
    refine ∧ₑ₂ (Pi_iff f A B) (∧ᵢ _ (∧ᵢ (∧ₑ₁ h) _))
    { rewrite function_def;
      assume x y hxy y' hxy';
      have hxA : π (x ∈ A) { refine SigmaD1_h x y A B (∧ₑ₁ h (Pair x y) hxy) };
      refine ∃ₑ (∧ₑ₂ h x hxA) _; assume z hz;
      rewrite ((∧ₑ₂ hz) y hxy); rewrite ((∧ₑ₂ hz) y' hxy'); reflexivity }
    { assume x hx;
      refine ∃ₑ (∧ₑ₂ h x hx) _; assume y hy;
      refine domainI x y f (∧ₑ₁ hy) } }
end;

opaque symbol fun_is_function (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (function f) ≔
begin
  assume f A B hf; refine ∧ₑ₁ (∧ₑ₁ (Pi_iff f A B) hf)
end;

opaque symbol function_imp_Pi (f : τ ι) :
  π (function f) → π (relation f) → π (f ∈ Pi (domain f) (λ _, range f)) ≔
begin
  assume f hfun hrel;
  refine ∧ₑ₂ (Pi_iff f (domain f) (λ _, range f))
    (∧ᵢ hfun (∧ᵢ _ (subset_refl (domain f))));
  assume z hz;
  refine relationD_h f z (z ∈ Sigma (domain f) (λ _, range f)) hrel hz _;
  assume x y heq;
  have hxy : π (Pair x y ∈ f) { rewrite left heq; refine hz };
  rewrite heq;
  refine SigmaI x y (domain f) (λ _, range f) (domainI x y f hxy) (rangeI x y f hxy)
end;

opaque symbol functionI (r : τ ι) :
  (Π (x y y' : τ ι), π (Pair x y ∈ r) → π (Pair x y' ∈ r) → π (y = y')) →
  π (function r) ≔
begin
  assume r h;
  rewrite function_def;
  assume x y hxy y' hxy';
  refine h x y y' hxy hxy'
end;

// Functions are relations
opaque symbol fun_is_rel (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (f ⊆ Sigma A B) ≔
begin
  assume f A B hf; refine ∧ₑ₁ (∧ₑ₂ (∧ₑ₁ (Pi_iff f A B) hf))
end;

opaque symbol Pi_cong (A A' : τ ι) (B B' : τ ι → τ ι) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (B x = B' x)) →
  π (Pi A B = Pi A' B') ≔
begin
  assume A A' B B' hA hB;
  have hS : π (Sigma A' B = Sigma A' B') { refine Sigma_cong_h A' A' B B' (eq_refl A') hB };
  rewrite hA;
  refine equality_iffI (Pi A' B) (Pi A' B') _;
  assume f; apply ∧ᵢ
  { assume hf;
    have hp : π (function f ∧ (f ⊆ Sigma A' B ∧ A' ⊆ domain f))
      { refine ∧ₑ₁ (Pi_iff f A' B) hf };
    refine ∧ₑ₂ (Pi_iff f A' B') (∧ᵢ (∧ₑ₁ hp) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ hp))));
    rewrite left hS; refine ∧ₑ₁ (∧ₑ₂ hp) }
  { assume hf;
    have hp : π (function f ∧ (f ⊆ Sigma A' B' ∧ A' ⊆ domain f))
      { refine ∧ₑ₁ (Pi_iff f A' B') hf };
    refine ∧ₑ₂ (Pi_iff f A' B) (∧ᵢ (∧ₑ₁ hp) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ hp))));
    rewrite hS; refine ∧ₑ₁ (∧ₑ₂ hp) }
end;

// ---------------------------------------------------------------------------
// fapply_type: f ∈ Pi(A,B) → a ∈ A → fapply(f,a) ∈ B(a)
// ---------------------------------------------------------------------------

// Helper: function(f) → a ∈ domain(f) → Pair(a, fapply(f,a)) ∈ f
opaque symbol function_apply_Pair (f a : τ ι) :
  π (function f) → π (a ∈ domain f) → π (Pair a (fapply f a) ∈ f) ≔
begin
  assume f a hfunc hdom;
  refine ∃ₑ (domainE_ex a f hdom) _;
  assume y hy;
  rewrite (function_apply_equality a y f hy hfunc);
  refine hy
end;

// Helper: f ∈ Pi(A,B) → a ∈ A → Pair(a, fapply(f,a)) ∈ f
opaque symbol Pi_apply_Pair (f a A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (a ∈ A) → π (Pair a (fapply f a) ∈ f) ≔
begin
  assume f a A B hf ha;
  have hfunc : π (function f) { refine Pi_function f A B hf };
  have hf' : π (f ∈ Collect (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g))
    { refine ind_eq (eq_sym (Pi_def A B)) (λ s, f ∈ s) hf };
  have hcond : π (A ⊆ domain f ∧ function f)
    { refine CollectD2 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) hf' };
  have hAsub : π (A ⊆ domain f) { refine ∧ₑ₁ hcond };
  have hdom : π (a ∈ domain f) { refine hAsub a ha };
  refine function_apply_Pair f a hfunc hdom
end;

// Helper: f ∈ Pi(A,B) → f ⊆ Sigma(A,B)
opaque symbol Pi_subset_Sigma (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (f ⊆ Sigma A B) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Collect (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g))
    { refine ind_eq (eq_sym (Pi_def A B)) (λ s, f ∈ s) hf };
  have hpow : π (f ∈ Pow (Sigma A B))
    { refine CollectD1 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) hf' };
  refine PowD f (Sigma A B) hpow
end;

opaque symbol fapply_type (f a A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (a ∈ A) → π (fapply f a ∈ B a) ≔
begin
  assume f a A B hf ha;
  have hmem : π (Pair a (fapply f a) ∈ f) { refine Pi_apply_Pair f a A B hf ha };
  have hsub : π (f ⊆ Sigma A B) { refine Pi_subset_Sigma f A B hf };
  have hpS : π (Pair a (fapply f a) ∈ Sigma A B) { refine hsub (Pair a (fapply f a)) hmem };
  // SigmaD gives ∃x∈A. ∃y∈B(x). Pair(a, fapply(f,a)) = Pair(x,y)
  have hbex : π (Bex A (λ x, Bex (B x) (λ y, Pair a (fapply f a) = Pair x y)))
    { refine SigmaD (Pair a (fapply f a)) A B hpS };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hbex2 : π (Bex (B x) (λ y, Pair a (fapply f a) = Pair x y)) { refine ∧ₑ₂ hx };
  refine ∃ₑ hbex2 _;
  assume y hy;
  have hyB : π (y ∈ B x) { refine ∧ₑ₁ hy };
  have hpeq : π (Pair a (fapply f a) = Pair x y) { refine ∧ₑ₂ hy };
  have hax : π (a = x) { refine Pair_inject1 a (fapply f a) x y hpeq };
  have hfy : π (fapply f a = y) { refine Pair_inject2 a (fapply f a) x y hpeq };
  rewrite hfy;
  rewrite hax;
  apply hyB
end;

// ===========================================================================
// Function Application   (func.thy §2)
// ===========================================================================

opaque symbol apply_equality2 (a b f c A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (Pair a c ∈ f) → π (f ∈ Pi A B) → π (b = c) ≔
begin
  assume a b f c A B hb hc hf;
  refine functionD f (fun_is_function f A B hf) a b c hb hc
end;

opaque symbol apply_equality (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (fapply f a = b) ≔
begin
  assume a b f A B hab hf;
  refine function_apply_equality a b f hab (fun_is_function f A B hf)
end;

opaque symbol Pi_memberD (f A : τ ι) (B : τ ι → τ ι) (c : τ ι) :
  π (f ∈ Pi A B) → π (c ∈ f) → π (Bex A (λ x, c = Pair x (fapply f x))) ≔
begin
  assume f A B c hf hc;
  refine SigmaE_h c A B (Bex A (λ x, c = Pair x (fapply f x))) (fun_is_rel f A B hf c hc) _;
  assume x y hx hy heq;
  refine ∃ᵢ x (∧ᵢ hx _);
  have hxy : π (Pair x y ∈ f) { rewrite left heq; refine hc };
  rewrite (apply_equality x y f A B hxy hf); refine heq
end;

opaque symbol apply_Pair (f A : τ ι) (B : τ ι → τ ι) (a : τ ι) :
  π (f ∈ Pi A B) → π (a ∈ A) → π (Pair a (fapply f a) ∈ f) ≔
begin
  assume f A B a hf ha; refine Pi_apply_Pair f a A B hf ha
end;

// Conclusion is flexible -- use apply_funtype below where possible
opaque symbol apply_type (f A : τ ι) (B : τ ι → τ ι) (a : τ ι) :
  π (f ∈ Pi A B) → π (a ∈ A) → π (fapply f a ∈ B a) ≔
begin
  assume f A B a hf ha; refine fapply_type f a A B hf ha
end;

opaque symbol apply_funtype (f A B a : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (a ∈ A) → π (fapply f a ∈ B) ≔
begin
  assume f A B a hf ha; refine fapply_type f a A (λ _, B) hf ha
end;

opaque symbol apply_iff (f A : τ ι) (B : τ ι → τ ι) (a b : τ ι) :
  π (f ∈ Pi A B) → π ((Pair a b ∈ f) ⇔ (a ∈ A ∧ fapply f a = b)) ≔
begin
  assume f A B a b hf;
  apply ∧ᵢ
  { assume hab;
    refine ∧ᵢ (SigmaD1_h a b A B (fun_is_rel f A B hf (Pair a b) hab))
      (apply_equality a b f A B hab hf) }
  { assume h; rewrite left (∧ₑ₂ h); refine apply_Pair f A B a hf (∧ₑ₁ h) }
end;

// Refining one Pi type to another
opaque symbol Pi_type (f A : τ ι) (C B : τ ι → τ ι) :
  π (f ∈ Pi A C) → (Π (x : τ ι), π (x ∈ A) → π (fapply f x ∈ B x)) →
  π (f ∈ Pi A B) ≔
begin
  assume f A C B hf hB;
  have hp : π (function f ∧ (f ⊆ Sigma A C ∧ A ⊆ domain f))
    { refine ∧ₑ₁ (Pi_iff f A C) hf };
  refine ∧ₑ₂ (Pi_iff f A B) (∧ᵢ (∧ₑ₁ hp) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ hp))));
  assume p hp';
  refine SigmaE_h p A C (p ∈ Sigma A B) (∧ₑ₁ (∧ₑ₂ hp) p hp') _;
  assume x y hx hy heq;
  have hxy : π (Pair x y ∈ f) { rewrite left heq; refine hp' };
  rewrite heq;
  refine SigmaI x y A B hx _;
  rewrite left (function_apply_equality x y f hxy (∧ₑ₁ hp));
  refine hB x hx
end;

// Such functions arise in non-standard datatypes, ZF/ex/Ntree for instance
opaque symbol Pi_Collect_iff (f A : τ ι) (B : τ ι → τ ι) (P : τ ι → τ ι → Prop) :
  π ((f ∈ Pi A (λ x, Collect (B x) (λ y, P x y))) ⇔
     (f ∈ Pi A B ∧ Ball A (λ x, P x (fapply f x)))) ≔
begin
  assume f A B P;
  apply ∧ᵢ
  { assume hf;
    refine ∧ᵢ _ _
    { refine Pi_type f A (λ x, Collect (B x) (λ y, P x y)) B hf _;
      assume x hx;
      refine CollectD1 (fapply f x) (B x) (λ y, P x y)
        (apply_type f A (λ x, Collect (B x) (λ y, P x y)) x hf hx) }
    { assume x hx;
      refine CollectD2 (fapply f x) (B x) (λ y, P x y)
        (apply_type f A (λ x, Collect (B x) (λ y, P x y)) x hf hx) } }
  { assume h;
    refine Pi_type f A B (λ x, Collect (B x) (λ y, P x y)) (∧ₑ₁ h) _;
    assume x hx;
    refine CollectI (fapply f x) (B x) (λ y, P x y)
      (apply_type f A B x (∧ₑ₁ h) hx) (∧ₑ₂ h x hx) }
end;

// Elimination of membership in a function

opaque symbol domain_type (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (a ∈ A) ≔
begin
  assume a b f A B hab hf;
  refine SigmaD1_h a b A B (fun_is_rel f A B hf (Pair a b) hab)
end;

opaque symbol range_type (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (b ∈ B a) ≔
begin
  assume a b f A B hab hf;
  refine SigmaD2_h a b A B (fun_is_rel f A B hf (Pair a b) hab)
end;

opaque symbol Pair_mem_PiD (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (a ∈ A ∧ (b ∈ B a ∧ fapply f a = b)) ≔
begin
  assume a b f A B hab hf;
  refine ∧ᵢ (domain_type a b f A B hab hf)
    (∧ᵢ (range_type a b f A B hab hf) (apply_equality a b f A B hab hf))
end;

// ===========================================================================
// Lambda Abstraction   (func.thy §3; LambdaI, Lambda_function, beta, lam_type
// are above)
// ===========================================================================

opaque symbol lamI (a A : τ ι) (b : τ ι → τ ι) :
  π (a ∈ A) → π (Pair a (b a) ∈ Lambda A b) ≔
begin
  assume a A b ha; refine LambdaI a A b ha
end;

opaque symbol lamE (p A : τ ι) (b : τ ι → τ ι) (P : Prop) :
  π (p ∈ Lambda A b) →
  (Π (x : τ ι), π (x ∈ A) → π (p = Pair x (b x)) → π P) → π P ≔
begin
  assume p A b P hp hP;
  have hp' : π (p ∈ RepFun A (λ x, Pair x (b x)))
    { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, p ∈ s) hp };
  refine RepFunE p A (λ x, Pair x (b x)) P hp' _;
  assume x hx heq; refine hP x hx heq
end;

opaque symbol lamD (a c A : τ ι) (b : τ ι → τ ι) :
  π (Pair a c ∈ Lambda A b) → π (c = b a) ≔
begin
  assume a c A b h;
  refine lamE (Pair a c) A b (c = b a) h _;
  assume x hx heq;
  rewrite (Pair_inject1 a c x (b x) heq);
  refine Pair_inject2 a c x (b x) heq
end;

opaque symbol lam_funtype (A : τ ι) (b : τ ι → τ ι) :
  π (Lambda A b ∈ Pi A (λ _, RepFun A b)) ≔
begin
  assume A b;
  refine lam_type A b (λ _, RepFun A b) _;
  assume x hx; refine RepFunI x A b hx
end;

opaque symbol function_lam (A : τ ι) (b : τ ι → τ ι) :
  π (function (Lambda A b)) ≔
begin
  assume A b; refine Lambda_function A b
end;

opaque symbol relation_lam (A : τ ι) (b : τ ι → τ ι) :
  π (relation (Lambda A b)) ≔
begin
  assume A b;
  rewrite relation_def;
  assume z hz;
  refine lamE z A b (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y) hz _;
  assume x hx heq; refine ∃ᵢ x (∃ᵢ (b x) heq)
end;

opaque symbol beta_if (A : τ ι) (b : τ ι → τ ι) (a : τ ι) :
  π (fapply (Lambda A b) a = If (a ∈ A) (b a) empty) ≔
begin
  assume A b a;
  refine ∨ₑ (em (a ∈ A)) _ _
  { assume ha;
    rewrite (if_P (a ∈ A) (b a) empty ha);
    refine beta A b a ha }
  { assume hna;
    rewrite (if_not_P (a ∈ A) (b a) empty hna);
    refine apply_0 a (Lambda A b) _;
    assume hd; refine hna (domain_Lambda_subset A b a hd) }
end;

opaque symbol lam_empty (b : τ ι → τ ι) : π (Lambda empty b = empty) ≔
begin
  assume b;
  refine equals0I (Lambda empty b) _;
  assume y hy;
  refine lamE y empty b ⊥ hy _;
  assume x hx heq; refine not_mem_empty x hx
end;

opaque symbol domain_lam (A : τ ι) (b : τ ι → τ ι) : π (domain (Lambda A b) = A) ≔
begin
  assume A b;
  refine subset_antisym (domain (Lambda A b)) A
    (domain_Lambda_subset A b) (Lambda_domain_subset A b)
end;

// congruence rule for lambda abstraction
opaque symbol lam_cong (A A' : τ ι) (b b' : τ ι → τ ι) :
  π (A = A') → (Π (x : τ ι), π (x ∈ A') → π (b x = b' x)) →
  π (Lambda A b = Lambda A' b') ≔
begin
  assume A A' b b' hA hb;
  rewrite (Lambda_def A b); rewrite (Lambda_def A' b');
  refine RepFun_cong A A' (λ x, Pair x (b x)) (λ x, Pair x (b' x)) hA _;
  assume x hx;
  refine ind_eq (hb x hx) (λ w, Pair x w = Pair x (b' x)) (eq_refl (Pair x (b' x)))
end;

opaque symbol lam_theI (A : τ ι) (Q : τ ι → τ ι → Prop) :
  (Π (x : τ ι), π (x ∈ A) → π (Ex1 (λ y, Q x y))) →
  π (`∃ (f : τ ι), Ball A (λ x, Q x (fapply f x))) ≔
begin
  assume A Q h;
  refine ∃ᵢ (Lambda A (λ x, The (λ y, Q x y))) _;
  assume x hx;
  refine ind_eq (beta A (λ x, The (λ y, Q x y)) x hx) (λ w, Q x w)
    (theI (λ y, Q x y) (h x hx))
end;

opaque symbol lam_eqE (A : τ ι) (f g : τ ι → τ ι) (a : τ ι) :
  π (Lambda A f = Lambda A g) → π (a ∈ A) → π (f a = g a) ≔
begin
  assume A f g a heq ha;
  have h1 : π (Pair a (f a) ∈ Lambda A g) { rewrite left heq; refine lamI a A f ha };
  refine lamD a (f a) A g h1
end;

// Empty function spaces
opaque symbol Pi_empty1 (A : τ ι → τ ι) : π (Pi empty A = singleton empty) ≔
begin
  assume A;
  refine equality_iffI (Pi empty A) (singleton empty) _;
  assume f; apply ∧ᵢ
  { assume hf;
    refine ∧ₑ₂ (singleton_iff f empty) _;
    refine equals0I f _;
    assume c hc;
    refine SigmaE_h c empty A ⊥ (fun_is_rel f empty A hf c hc) _;
    assume x y hx hy heq; refine not_mem_empty x hx }
  { assume hf;
    rewrite (∧ₑ₁ (singleton_iff f empty) hf);
    refine ∧ₑ₂ (Pi_iff empty empty A)
      (∧ᵢ _ (∧ᵢ (empty_subset (Sigma empty A)) (empty_subset (domain empty))));
    refine functionI empty _;
    assume x y y' hxy; refine ⊥ₑ (not_mem_empty (Pair x y) hxy) }
end;

// The singleton function
opaque symbol singleton_fun (a b : τ ι) :
  π (singleton (Pair a b) ∈ Pi (singleton a) (λ _, singleton b)) ≔
begin
  assume a b;
  refine ∧ₑ₂ (Pi_iff (singleton (Pair a b)) (singleton a) (λ _, singleton b))
    (∧ᵢ _ (∧ᵢ _ _))
  { refine functionI (singleton (Pair a b)) _;
    assume x y y' h1 h2;
    have e1 : π (Pair x y = Pair a b) { refine ∧ₑ₁ (singleton_iff (Pair x y) (Pair a b)) h1 };
    have e2 : π (Pair x y' = Pair a b) { refine ∧ₑ₁ (singleton_iff (Pair x y') (Pair a b)) h2 };
    rewrite (Pair_inject2 x y a b e1); rewrite (Pair_inject2 x y' a b e2); reflexivity }
  { assume p hp;
    rewrite (∧ₑ₁ (singleton_iff p (Pair a b)) hp);
    refine SigmaI a b (singleton a) (λ _, singleton b) (singletonI a) (singletonI b) }
  { assume x hx;
    rewrite (∧ₑ₁ (singleton_iff x a) hx);
    refine domainI a b (singleton (Pair a b)) (singletonI (Pair a b)) }
end;

opaque symbol Pi_empty2 (A : τ ι) :
  π (Pi A (λ _, empty) = If (A = empty) (singleton empty) empty) ≔
begin
  assume A;
  refine ∨ₑ (em (A = empty)) _ _
  { assume hA;
    rewrite (if_P (A = empty) (singleton empty) empty hA);
    rewrite hA; refine Pi_empty1 (λ _, empty) }
  { assume hA;
    rewrite (if_not_P (A = empty) (singleton empty) empty hA);
    refine equals0I (Pi A (λ _, empty)) _;
    assume f hf;
    refine not_emptyE A ⊥ hA _;
    assume x hx; refine not_mem_empty (fapply f x) (apply_funtype f A empty x hf hx) }
end;

opaque symbol fun_space_empty_iff (A X : τ ι) :
  π ((Pi A (λ _, X) = empty) ⇔ (X = empty ∧ A ≠ empty)) ≔
begin
  assume A X;
  apply ∧ᵢ
  { assume h;
    refine ∧ᵢ _ _
    { refine equals0I X _;
      assume y hy;
      have hl : π (Lambda A (λ _, y) ∈ Pi A (λ _, X))
        { refine lam_type A (λ _, y) (λ _, X) _; assume x hx; refine hy };
      refine not_mem_empty (Lambda A (λ _, y))
        (ind_eq (eq_sym h) (λ s, Lambda A (λ _, y) ∈ s) hl) }
    { assume hA;
      have h0 : π (empty ∈ Pi A (λ _, X))
        { rewrite hA; rewrite (Pi_empty1 (λ _, X)); refine singletonI empty };
      refine not_mem_empty empty (ind_eq (eq_sym h) (λ s, empty ∈ s) h0) } }
  { assume h;
    rewrite (∧ₑ₁ h);
    rewrite (Pi_empty2 A);
    refine if_not_P (A = empty) (singleton empty) empty (∧ₑ₂ h) }
end;

// ---------------------------------------------------------------------------
// fun_extension: f ∈ Pi(A,B) → g ∈ Pi(A,B) → Ball A (λ x, fapply(f,x) = fapply(g,x)) → f = g
// ---------------------------------------------------------------------------

// Helper: f ∈ Pi(A,B) → domain(f) = A
opaque symbol domain_of_fun (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (domain f = A) ≔
begin
  assume f A B hf;
  have hsub : π (f ⊆ Sigma A B) { refine Pi_subset_Sigma f A B hf };
  have hf' : π (f ∈ Collect (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g))
    { refine ind_eq (eq_sym (Pi_def A B)) (λ s, f ∈ s) hf };
  have hcond : π (A ⊆ domain f ∧ function f)
    { refine CollectD2 f (Pow (Sigma A B)) (λ g, A ⊆ domain g ∧ function g) hf' };
  have hAsub : π (A ⊆ domain f) { refine ∧ₑ₁ hcond };
  // domain(f) ⊆ A: if x ∈ domain(f), then ∃y. Pair(x,y) ∈ f ⊆ Sigma(A,B),
  // so by SigmaD, x ∈ A
  have hdomsub : π (domain f ⊆ A)
  { assume x hx;
    have hex : π (`∃ (y : τ ι), Pair x y ∈ f) { refine domainE_ex x f hx };
    refine ∃ₑ hex _;
    assume y hy;
    have hpS : π (Pair x y ∈ Sigma A B) { refine hsub (Pair x y) hy };
    have hbex : π (Bex A (λ a, Bex (B a) (λ b, Pair x y = Pair a b)))
      { refine SigmaD (Pair x y) A B hpS };
    refine ∃ₑ hbex _;
    assume a ha;
    have haA : π (a ∈ A) { refine ∧ₑ₁ ha };
    have hbex2 : π (Bex (B a) (λ b, Pair x y = Pair a b)) { refine ∧ₑ₂ ha };
    refine ∃ₑ hbex2 _;
    assume b hb;
    have hpeq : π (Pair x y = Pair a b) { refine ∧ₑ₂ hb };
    have hxa : π (x = a) { refine Pair_inject1 x y a b hpeq };
    rewrite hxa; apply haA };
  refine subset_antisym (domain f) A hdomsub hAsub
end;

// fun_subset: f ∈ Pi(A,B) → g ∈ Pi(C,D) → A ⊆ C →
//   Ball A (λ x, fapply f x = fapply g x) → f ⊆ g
opaque symbol fun_subset (f g A : τ ι) (B : τ ι → τ ι) (C : τ ι) (D : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (g ∈ Pi C D) → π (A ⊆ C) →
  π (Ball A (λ x, fapply f x = fapply g x)) → π (f ⊆ g) ≔
begin
  assume f g A B C D hf hg hAC hall p hp;
  // p ∈ f. Since f is a relation, ∃x y. p = Pair(x,y)
  have hrel : π (relation f) { refine Pi_relation f A B hf };
  have hrel' : π (`∀ (z : τ ι), z ∈ f ⇒ `∃ (u : τ ι), `∃ (v : τ ι), z = Pair u v)
    { refine ind_eq (eq_sym (relation_def f)) (λ q, q) hrel };
  have hpair : π (`∃ (u : τ ι), `∃ (v : τ ι), p = Pair u v)
    { refine hrel' p hp };
  refine ∃ₑ hpair _;
  assume u hu;
  refine ∃ₑ hu _;
  assume v hpeq;
  // p = Pair(u,v) and Pair(u,v) ∈ f
  have hmem : π (Pair u v ∈ f) { rewrite left hpeq; apply hp };
  // fapply(f,u) = v
  have hfunc : π (function f) { refine Pi_function f A B hf };
  have hfv : π (fapply f u = v) { refine function_apply_equality u v f hmem hfunc };
  // u ∈ domain(f) = A
  have hdom : π (domain f = A) { refine domain_of_fun f A B hf };
  have hudom : π (u ∈ domain f) { refine domainI u v f hmem };
  have huA : π (u ∈ A) { refine ind_eq (eq_sym hdom) (λ z, u ∈ z) hudom };
  // fapply(f,u) = fapply(g,u)
  have heqfg : π (fapply f u = fapply g u) { refine hall u huA };
  // fapply(g,u) = v
  have hgv : π (fapply g u = v) { rewrite left heqfg; apply hfv };
  // u ∈ C
  have huC : π (u ∈ C) { refine hAC u huA };
  // Pair(u, fapply(g,u)) ∈ g
  have hgmem : π (Pair u (fapply g u) ∈ g) { refine Pi_apply_Pair g u C D hg huC };
  // Pair(u, v) ∈ g since fapply(g,u) = v
  have hmemg : π (Pair u v ∈ g)
    { rewrite left hgv; apply hgmem };
  // p = Pair(u,v) ∈ g
  rewrite hpeq; apply hmemg
end;

// fun_extension: f∈Pi(A,B) → g∈Pi(A,D) → (∀x∈A. f`x=g`x) → f=g
// Faithful to Isabelle: g's codomain family D may differ from f's B.
opaque symbol fun_extension (f g A : τ ι) (B D : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (g ∈ Pi A D) →
  π (Ball A (λ x, fapply f x = fapply g x)) →
  π (f = g) ≔
begin
  assume f g A B D hf hg hall;
  // f ⊆ g
  have hfg : π (f ⊆ g)
    { refine fun_subset f g A B A D hf hg (subset_refl A) hall };
  // g ⊆ f: need Ball A (λ x, fapply g x = fapply f x)
  have hallr : π (Ball A (λ x, fapply g x = fapply f x))
    { assume x hxA;
      symmetry;
      refine hall x hxA };
  have hgf : π (g ⊆ f)
    { refine fun_subset g f A D A B hg hf (subset_refl A) hallr };
  refine subset_antisym f g hfg hgf
end;

// ---------------------------------------------------------------------------
// eta: f ∈ Pi(A,B) → Lambda(A, λ x. fapply(f,x)) = f
// ---------------------------------------------------------------------------

opaque symbol eta (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (Lambda A (λ x, fapply f x) = f) ≔
begin
  assume f A B hf;
  // Lambda(A, λ x. fapply(f,x)) ∈ Pi(A,B)
  have hlam : π (Lambda A (λ x, fapply f x) ∈ Pi A B)
    { refine lam_type A (λ x, fapply f x) B _;
      assume x hxA;
      refine fapply_type f x A B hf hxA };
  // For all x ∈ A, fapply(Lambda(A, λ x. fapply(f,x)), x) = fapply(f,x)
  have hall : π (Ball A (λ x, fapply (Lambda A (λ z, fapply f z)) x = fapply f x))
    { assume x hxA;
      refine beta A (λ z, fapply f z) x hxA };
  refine fun_extension (Lambda A (λ x, fapply f x)) f A B B hlam hf hall
end;

opaque symbol fun_extension_iff (f A : τ ι) (B : τ ι → τ ι) (g : τ ι) (C : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (g ∈ Pi A C) →
  π (Ball A (λ a, fapply f a = fapply g a) ⇔ (f = g)) ≔
begin
  assume f A B g C hf hg;
  apply ∧ᵢ
  { assume h; refine fun_extension f g A B C hf hg h }
  { assume h a ha; rewrite h; reflexivity }
end;

// thm by Mark Staples, proof by lcp
opaque symbol fun_subset_eq (f A : τ ι) (B : τ ι → τ ι) (g : τ ι) (C : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (g ∈ Pi A C) → π ((f ⊆ g) ⇔ (f = g)) ≔
begin
  assume f A B g C hf hg;
  apply ∧ᵢ
  { assume h;
    refine fun_extension f g A B C hf hg _;
    assume x hx;
    symmetry;
    refine apply_equality x (fapply f x) g A C
      (h (Pair x (fapply f x)) (apply_Pair f A B x hf hx)) hg }
  { assume h; rewrite h; refine subset_refl g }
end;

// Every element of Pi(A,B) may be expressed as a lambda abstraction!
opaque symbol Pi_lamE (f A : τ ι) (B : τ ι → τ ι) (P : Prop) :
  π (f ∈ Pi A B) →
  (Π (b : τ ι → τ ι), π (Ball A (λ x, b x ∈ B x)) → π (f = Lambda A b) → π P) →
  π P ≔
begin
  assume f A B P hf hm;
  refine hm (λ x, fapply f x) _ _
  { assume x hx; refine apply_type f A B x hf hx }
  { symmetry; refine eta f A B hf }
end;

// ===========================================================================
// Images of Functions   (func.thy §5; see also Image_fun_iff/Image_fun_eq)
// ===========================================================================

opaque symbol image_lam (C A : τ ι) (b : τ ι → τ ι) :
  π (C ⊆ A) → π (Image (Lambda A b) C = RepFun C b) ≔
begin
  assume C A b hCA;
  refine equality_iffI (Image (Lambda A b) C) (RepFun C b) _;
  assume y; apply ∧ᵢ
  { assume hy;
    refine imageE y (Lambda A b) C (y ∈ RepFun C b) hy _;
    assume x hxy hxC;
    rewrite (lamD x y A b hxy);
    refine RepFunI x C b hxC }
  { assume hy;
    refine RepFunE y C b (y ∈ Image (Lambda A b) C) hy _;
    assume x hxC hyx;
    rewrite hyx;
    refine imageI x (b x) (Lambda A b) C (lamI x A b (hCA x hxC)) hxC }
end;

opaque symbol Repfun_function_if (f C : τ ι) :
  π (function f) →
  π (RepFun C (λ x, fapply f x) =
     If (C ⊆ domain f) (Image f C) (cons empty (Image f C))) ≔
begin
  assume f C hf;
  // every element of the image is a value at a point of C
  have himg : Π (y : τ ι), π (y ∈ Image f C) → π (y ∈ RepFun C (λ x, fapply f x))
    { assume y hy;
      refine imageE y f C (y ∈ RepFun C (λ x, fapply f x)) hy _;
      assume x hxy hxC;
      refine RepFun_eqI y x C (λ x, fapply f x) _ hxC;
      symmetry; refine function_apply_equality x y f hxy hf };
  refine ∨ₑ (em (C ⊆ domain f)) _ _
  { assume hC;
    rewrite (if_P (C ⊆ domain f) (Image f C) (cons empty (Image f C)) hC);
    refine equality_iffI (RepFun C (λ x, fapply f x)) (Image f C) _;
    assume y; apply ∧ᵢ
    { assume hy;
      refine RepFunE y C (λ x, fapply f x) (y ∈ Image f C) hy _;
      assume x hxC hyx;
      rewrite hyx;
      refine imageI x (fapply f x) f C (function_apply_Pair f x hf (hC x hxC)) hxC }
    { refine himg y } }
  { assume hC;
    rewrite (if_not_P (C ⊆ domain f) (Image f C) (cons empty (Image f C)) hC);
    refine equality_iffI (RepFun C (λ x, fapply f x)) (cons empty (Image f C)) _;
    assume y; apply ∧ᵢ
    { assume hy;
      refine RepFunE y C (λ x, fapply f x) (y ∈ cons empty (Image f C)) hy _;
      assume x hxC hyx;
      rewrite hyx;
      refine ∨ₑ (em (x ∈ domain f)) _ _
      { assume hxd;
        refine consI2 (fapply f x) empty (Image f C)
          (imageI x (fapply f x) f C (function_apply_Pair f x hf hxd) hxC) }
      { assume hxd;
        refine ind_eq (apply_0 x f hxd) (λ w, w ∈ cons empty (Image f C))
          (consI1 empty (Image f C)) } }
    { assume hy;
      refine ∨ₑ (∧ₑ₁ (cons_iff y empty (Image f C)) hy) _ _
      { assume hy0;
        refine ∨ₑ (em (y ∈ RepFun C (λ x, fapply f x))) (λ h, h) _;
        assume hn;
        refine ⊥ₑ (hC _);
        assume x hxC;
        refine ∨ₑ (em (x ∈ domain f)) (λ h, h) _;
        assume hxd;
        refine ⊥ₑ (hn (RepFun_eqI y x C (λ x, fapply f x) _ hxC));
        rewrite hy0; symmetry; refine apply_0 x f hxd }
      { refine himg y } } }
end;

// For this lemma and the next, the right-hand side could equivalently
// be written ⋃x∈C. {f`x}
opaque symbol image_function (f C : τ ι) :
  π (function f) → π (C ⊆ domain f) → π (Image f C = RepFun C (λ x, fapply f x)) ≔
begin
  assume f C hf hC;
  rewrite (Repfun_function_if f C hf);
  rewrite (if_P (C ⊆ domain f) (Image f C) (cons empty (Image f C)) hC);
  reflexivity
end;

opaque symbol image_fun (f A : τ ι) (B : τ ι → τ ι) (C : τ ι) :
  π (f ∈ Pi A B) → π (C ⊆ A) → π (Image f C = RepFun C (λ x, fapply f x)) ≔
begin
  assume f A B C hf hCA;
  refine image_function f C (fun_is_function f A B hf) _;
  assume x hx;
  rewrite (domain_of_fun f A B hf); refine hCA x hx
end;

opaque symbol image_eq_UN (f A : τ ι) (B : τ ι → τ ι) (C : τ ι) :
  π (f ∈ Pi A B) → π (C ⊆ A) →
  π (Image f C = Union (RepFun C (λ x, singleton (fapply f x)))) ≔
begin
  assume f A B C hf hCA;
  rewrite (image_fun f A B C hf hCA);
  refine equality_iffI (RepFun C (λ x, fapply f x))
    (Union (RepFun C (λ x, singleton (fapply f x)))) _;
  assume y; apply ∧ᵢ
  { assume hy;
    refine RepFunE y C (λ x, fapply f x)
      (y ∈ Union (RepFun C (λ x, singleton (fapply f x)))) hy _;
    assume x hxC hyx;
    refine UN_I x y C (λ x, singleton (fapply f x)) hxC _;
    refine ∧ₑ₂ (singleton_iff y (fapply f x)) hyx }
  { assume hy;
    refine UN_E y C (λ x, singleton (fapply f x)) (y ∈ RepFun C (λ x, fapply f x)) hy _;
    assume x hxC hyx;
    refine RepFun_eqI y x C (λ x, fapply f x)
      (∧ₑ₁ (singleton_iff y (fapply f x)) hyx) hxC }
end;

opaque symbol Pi_image_cons (f A : τ ι) (B : τ ι → τ ι) (x y : τ ι) :
  π (f ∈ Pi A B) → π (x ∈ A) →
  π (Image f (cons x y) = cons (fapply f x) (Image f y)) ≔
begin
  assume f A B x y hf hx;
  refine equality_iffI (Image f (cons x y)) (cons (fapply f x) (Image f y)) _;
  assume z; apply ∧ᵢ
  { assume hz;
    refine imageE z f (cons x y) (z ∈ cons (fapply f x) (Image f y)) hz _;
    assume w hwz hw;
    refine ∨ₑ (∧ₑ₁ (cons_iff w x y) hw) _ _
    { assume hwx;
      refine ∧ₑ₂ (cons_iff z (fapply f x) (Image f y)) (∨ᵢ₁ _);
      symmetry; rewrite left hwx; refine apply_equality w z f A B hwz hf }
    { assume hwy;
      refine consI2 z (fapply f x) (Image f y) (imageI w z f y hwz hwy) } }
  { assume hz;
    refine ∨ₑ (∧ₑ₁ (cons_iff z (fapply f x) (Image f y)) hz) _ _
    { assume hzx; rewrite hzx;
      refine imageI x (fapply f x) f (cons x y) (apply_Pair f A B x hf hx) (consI1 x y) }
    { assume hzy;
      refine imageE z f y (z ∈ Image f (cons x y)) hzy _;
      assume w hwz hwy; refine imageI w z f (cons x y) hwz (consI2 w x y hwy) } }
end;

// ===========================================================================
// Restrict lemmas
// ===========================================================================

// restrictI: Pair(a,b) ∈ f → a ∈ A → Pair(a,b) ∈ restrict(f, A)
opaque symbol restrictI (a b f A : τ ι) :
  π (Pair a b ∈ f) → π (a ∈ A) → π (Pair a b ∈ restrict f A) ≔
begin
  assume a b f A hpf haA;
  rewrite restrict_def;
  refine CollectI (Pair a b) f (λ p, Bex A (λ x, `∃ (y : τ ι), p = Pair x y)) hpf _;
  refine ∃ᵢ a _;
  apply ∧ᵢ haA _;
  refine ∃ᵢ b (eq_refl (Pair a b))
end;

// restrictD1: p ∈ restrict(f, A) → p ∈ f
opaque symbol restrictD1 (p f A : τ ι) :
  π (p ∈ restrict f A) → π (p ∈ f) ≔
begin
  assume p f A h;
  have h' : π (p ∈ Collect f (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)))
    { refine ind_eq (eq_sym (restrict_def f A)) (λ s, p ∈ s) h };
  refine CollectD1 p f (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)) h'
end;

// restrictE: p ∈ restrict(f, A) → p ∈ f ∧ Bex A (λ x, ∃y. p = Pair(x,y))
opaque symbol restrictE (p f A : τ ι) :
  π (p ∈ restrict f A) → π (p ∈ f ∧ Bex A (λ x, `∃ (y : τ ι), p = Pair x y)) ≔
begin
  assume p f A h;
  have h' : π (p ∈ Collect f (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)))
    { refine ind_eq (eq_sym (restrict_def f A)) (λ s, p ∈ s) h };
  apply ∧ᵢ
  { refine CollectD1 p f (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)) h' }
  { refine CollectD2 p f (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)) h' }
end;

// restrict_subset: restrict(f, A) ⊆ f
opaque symbol restrict_subset (f A : τ ι) :
  π (restrict f A ⊆ f) ≔
begin
  assume f A p hp;
  refine restrictD1 p f A hp
end;

// function_restrictI: function(f) → function(restrict(f, A))
opaque symbol function_restrictI (f A : τ ι) :
  π (function f) → π (function (restrict f A)) ≔
begin
  assume f A hfunc;
  rewrite function_def;
  assume x y h1 yp h2;
  have h1f : π (Pair x y ∈ f) { refine restrictD1 (Pair x y) f A h1 };
  have h2f : π (Pair x yp ∈ f) { refine restrictD1 (Pair x yp) f A h2 };
  refine functionD f hfunc x y yp h1f h2f
end;

// restrict_apply: function(f) → a ∈ A → a ∈ domain(f) →
//   fapply(restrict(f,A), a) = fapply(f, a)
opaque symbol restrict_apply (f A a : τ ι) :
  π (function f) → π (a ∈ A) → π (a ∈ domain f) →
  π (fapply (restrict f A) a = fapply f a) ≔
begin
  assume f A a hfunc haA hadom;
  // Pair(a, fapply(f,a)) ∈ f
  have hpf : π (Pair a (fapply f a) ∈ f)
    { refine function_apply_Pair f a hfunc hadom };
  // Pair(a, fapply(f,a)) ∈ restrict(f, A)
  have hpr : π (Pair a (fapply f a) ∈ restrict f A)
    { refine restrictI a (fapply f a) f A hpf haA };
  // function(restrict(f,A))
  have hfuncr : π (function (restrict f A))
    { refine function_restrictI f A hfunc };
  // a ∈ domain(restrict(f,A))
  have hadomr : π (a ∈ domain (restrict f A))
    { refine domainI a (fapply f a) (restrict f A) hpr };
  // Pair(a, fapply(restrict(f,A),a)) ∈ restrict(f,A)
  have hpr2 : π (Pair a (fapply (restrict f A) a) ∈ restrict f A)
    { refine function_apply_Pair (restrict f A) a hfuncr hadomr };
  // Both in restrict, so by function: fapply(restrict(f,A),a) = fapply(f,a)
  refine functionD (restrict f A) hfuncr a (fapply (restrict f A) a) (fapply f a)
    hpr2 hpr
end;

// restrict_lam_eq: A ⊆ C → restrict(Lambda(C,b), A) = Lambda(A,b)
opaque symbol restrict_lam_eq (A C : τ ι) (b : τ ι → τ ι) :
  π (A ⊆ C) → π (restrict (Lambda C b) A = Lambda A b) ≔
begin
  assume A C b hAC;
  refine subset_antisym (restrict (Lambda C b) A) (Lambda A b) _ _
  { // restrict(Lambda(C,b), A) ⊆ Lambda(A,b)
    assume p hp;
    have hp' : π (p ∈ Collect (Lambda C b) (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)))
      { refine ind_eq (eq_sym (restrict_def (Lambda C b) A)) (λ s, p ∈ s) hp };
    have hpf : π (p ∈ Lambda C b) { refine restrictD1 p (Lambda C b) A hp };
    have hpf' : π (p ∈ RepFun C (λ z, Pair z (b z)))
      { refine ind_eq (eq_sym (Lambda_def C b)) (λ s, p ∈ s) hpf };
    have hbex_outer : π (Bex A (λ x, `∃ (y : τ ι), p = Pair x y))
      { refine CollectD2 p (Lambda C b) (λ q, Bex A (λ x, `∃ (y : τ ι), q = Pair x y)) hp' };
    // p ∈ Lambda(C,b) = RepFun(C, λx.Pair(x,b(x))), so ∃z∈C. p = Pair(z,b(z))
    have hrep : π (Bex C (λ z, p = Pair z (b z)))
      { refine ∧ₑ₁ (RepFun_iff p C (λ z, Pair z (b z))) hpf' };
    // From hbex_outer: ∃x∈A. ∃y. p = Pair(x,y)
    refine ∃ₑ hbex_outer _;
    assume x hx;
    have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
    have hex_y : π (`∃ (y : τ ι), p = Pair x y) { refine ∧ₑ₂ hx };
    refine ∃ₑ hex_y _;
    assume y hpeq_xy;
    // From hrep: ∃z∈C. p = Pair(z, b(z))
    refine ∃ₑ hrep _;
    assume z hz;
    have hzC : π (z ∈ C) { refine ∧ₑ₁ hz };
    have hpeq_zb : π (p = Pair z (b z)) { refine ∧ₑ₂ hz };
    // p = Pair(x,y) = Pair(z, b(z)), so x = z and y = b(z)
    have heq_pairs : π (Pair x y = Pair z (b z))
      { rewrite left hpeq_xy; apply hpeq_zb };
    have hxz : π (x = z) { refine Pair_inject1 x y z (b z) heq_pairs };
    // p = Pair(z, b(z)) = Pair(x, b(x))
    rewrite hpeq_zb;
    rewrite left hxz;
    rewrite Lambda_def;
    refine RepFunI x A (λ w, Pair w (b w)) hxA }
  { // Lambda(A,b) ⊆ restrict(Lambda(C,b), A)
    assume p hp;
    // p ∈ Lambda(A,b) = RepFun(A, λx.Pair(x,b(x)))
    have hp' : π (p ∈ RepFun A (λ z, Pair z (b z)))
      { refine ind_eq (eq_sym (Lambda_def A b)) (λ s, p ∈ s) hp };
    have hrep : π (Bex A (λ z, p = Pair z (b z)))
      { refine ∧ₑ₁ (RepFun_iff p A (λ z, Pair z (b z))) hp' };
    refine ∃ₑ hrep _;
    assume x hx;
    have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
    have hpeq : π (p = Pair x (b x)) { refine ∧ₑ₂ hx };
    have hxC : π (x ∈ C) { refine hAC x hxA };
    // Pair(x, b(x)) ∈ Lambda(C, b)
    have hpC : π (Pair x (b x) ∈ Lambda C b)
      { rewrite Lambda_def; refine RepFunI x C (λ z, Pair z (b z)) hxC };
    // p ∈ Lambda(C, b)
    have hpinC : π (p ∈ Lambda C b) { rewrite hpeq; apply hpC };
    // Bex condition: x ∈ A witnesses it
    rewrite restrict_def;
    refine CollectI p (Lambda C b) (λ q, Bex A (λ w, `∃ (y : τ ι), q = Pair w y)) hpinC _;
    refine ∃ᵢ x _;
    apply ∧ᵢ hxA _;
    refine ∃ᵢ (b x) hpeq }
end;

// (func.thy §1 — placed here, after restrictE)
opaque symbol relation_restrict (r A : τ ι) : π (relation (restrict r A)) ≔
begin
  assume r A;
  rewrite relation_def;
  assume z hz;
  refine ∃ₑ (∧ₑ₂ (restrictE z r A hz)) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  refine ∃ᵢ x (∃ᵢ y hy)
end;

opaque symbol restrict_iff (z r A : τ ι) :
  π ((z ∈ restrict r A) ⇔ (z ∈ r ∧ Bex A (λ x, `∃ (y : τ ι), z = Pair x y))) ≔
begin
  assume z r A;
  apply ∧ᵢ
  { assume h; refine restrictE z r A h }
  { assume h;
    rewrite restrict_def;
    refine CollectI z r (λ p, Bex A (λ x, `∃ (y : τ ι), p = Pair x y)) (∧ₑ₁ h) (∧ₑ₂ h) }
end;

opaque symbol restrict_type2 (f C : τ ι) (B : τ ι → τ ι) (A : τ ι) :
  π (f ∈ Pi C B) → π (A ⊆ C) → π (restrict f A ∈ Pi A B) ≔
begin
  assume f C B A hf hAC;
  refine ∧ₑ₂ (Pi_iff (restrict f A) A B)
    (∧ᵢ (function_restrictI f A (fun_is_function f C B hf)) (∧ᵢ _ _))
  { assume z hz;
    have hz' : π (z ∈ f ∧ Bex A (λ x, `∃ (y : τ ι), z = Pair x y))
      { refine restrictE z f A hz };
    refine ∃ₑ (∧ₑ₂ hz') _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    have hxy : π (Pair x y ∈ f) { rewrite left hy; refine ∧ₑ₁ hz' };
    rewrite hy;
    refine SigmaI x y A B (∧ₑ₁ hx) (range_type x y f C B hxy hf) }
  { assume x hx;
    refine domainI x (fapply f x) (restrict f A)
      (restrictI x (fapply f x) f A (apply_Pair f C B x hf (hAC x hx)) hx) }
end;

// Isabelle's lemma `restrict` (the name is taken by the constant restrict)
// isa: restrict
opaque symbol restrict_apply_if (f A a : τ ι) :
  π (fapply (restrict f A) a = If (a ∈ A) (fapply f a) empty) ≔
begin
  assume f A a;
  refine ∨ₑ (em (a ∈ A)) _ _
  { assume ha;
    rewrite (if_P (a ∈ A) (fapply f a) empty ha);
    refine fapply_cong_h (restrict f A) f a _ _
    { assume y hy; refine restrictD1 (Pair a y) f A hy }
    { assume y hy; refine restrictI a y f A hy ha } }
  { assume hna;
    rewrite (if_not_P (a ∈ A) (fapply f a) empty hna);
    refine apply_0 a (restrict f A) _;
    assume hd;
    refine domainE_h a (restrict f A) ⊥ hd _;
    assume y hy;
    refine ∃ₑ (∧ₑ₂ (restrictE (Pair a y) f A hy)) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y' hy';
    refine hna _;
    rewrite (Pair_inject1 a y x y' hy'); refine ∧ₑ₁ hx }
end;

opaque symbol restrict_empty (f : τ ι) : π (restrict f empty = empty) ≔
begin
  assume f;
  refine equals0I (restrict f empty) _;
  assume z hz;
  refine ∃ₑ (∧ₑ₂ (restrictE z f empty hz)) _; assume x hx;
  refine not_mem_empty x (∧ₑ₁ hx)
end;

opaque symbol restrict_restrict (r A B : τ ι) :
  π (restrict (restrict r A) B = restrict r (Int A B)) ≔
begin
  assume r A B;
  refine equality_iffI (restrict (restrict r A) B) (restrict r (Int A B)) _;
  assume z; apply ∧ᵢ
  { assume hz;
    have h1 : π (z ∈ restrict r A ∧ Bex B (λ x, `∃ (y : τ ι), z = Pair x y))
      { refine restrictE z (restrict r A) B hz };
    have h2 : π (z ∈ r ∧ Bex A (λ x, `∃ (y : τ ι), z = Pair x y))
      { refine restrictE z r A (∧ₑ₁ h1) };
    refine ∧ₑ₂ (restrict_iff z r (Int A B)) (∧ᵢ (∧ₑ₁ h2) _);
    refine ∃ₑ (∧ₑ₂ h1) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ h2) _; assume x' hx';
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    refine ∃ₑ (∧ₑ₂ hx') _; assume y' hy';
    have hxx : π (x' = x)
      { refine Pair_inject1 x' y' x y _; rewrite left hy'; rewrite left hy; reflexivity };
    refine ∃ᵢ x (∧ᵢ (IntI x A B _ (∧ₑ₁ hx)) (∃ᵢ y hy));
    rewrite left hxx; refine ∧ₑ₁ hx' }
  { assume hz;
    have h1 : π (z ∈ r ∧ Bex (Int A B) (λ x, `∃ (y : τ ι), z = Pair x y))
      { refine restrictE z r (Int A B) hz };
    refine ∃ₑ (∧ₑ₂ h1) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    refine ∧ₑ₂ (restrict_iff z (restrict r A) B)
      (∧ᵢ _ (∃ᵢ x (∧ᵢ (IntD2 x A B (∧ₑ₁ hx)) (∃ᵢ y hy))));
    refine ∧ₑ₂ (restrict_iff z r A)
      (∧ᵢ (∧ₑ₁ h1) (∃ᵢ x (∧ᵢ (IntD1 x A B (∧ₑ₁ hx)) (∃ᵢ y hy)))) }
end;

opaque symbol domain_restrict (f C : τ ι) :
  π (domain (restrict f C) = Int (domain f) C) ≔
begin
  assume f C;
  refine equality_iffI (domain (restrict f C)) (Int (domain f) C) _;
  assume x; apply ∧ᵢ
  { assume hx;
    refine domainE_h x (restrict f C) (x ∈ Int (domain f) C) hx _;
    assume y hy;
    have h1 : π (Pair x y ∈ f ∧ Bex C (λ a, `∃ (b : τ ι), Pair x y = Pair a b))
      { refine restrictE (Pair x y) f C hy };
    refine ∃ₑ (∧ₑ₂ h1) _; assume a ha;
    refine ∃ₑ (∧ₑ₂ ha) _; assume b hb;
    refine IntI x (domain f) C (domainI x y f (∧ₑ₁ h1)) _;
    rewrite (Pair_inject1 x y a b hb); refine ∧ₑ₁ ha }
  { assume hx;
    refine domainE_h x f (x ∈ domain (restrict f C)) (IntD1 x (domain f) C hx) _;
    assume y hy;
    refine domainI x y (restrict f C) (restrictI x y f C hy (IntD2 x (domain f) C hx)) }
end;

opaque symbol restrict_idem (f A : τ ι) (B : τ ι → τ ι) :
  π (f ⊆ Sigma A B) → π (restrict f A = f) ≔
begin
  assume f A B hf;
  refine subset_antisym (restrict f A) f (restrict_subset f A) _;
  assume z hz;
  refine SigmaE_h z A B (z ∈ restrict f A) (hf z hz) _;
  assume x y hx hy heq;
  refine ∧ₑ₂ (restrict_iff z f A) (∧ᵢ hz (∃ᵢ x (∧ᵢ hx (∃ᵢ y heq))))
end;

// converse probably holds too
opaque symbol domain_restrict_idem (r A : τ ι) :
  π (domain r ⊆ A) → π (relation r) → π (restrict r A = r) ≔
begin
  assume r A hd hr;
  refine subset_antisym (restrict r A) r (restrict_subset r A) _;
  assume z hz;
  refine relationD_h r z (z ∈ restrict r A) hr hz _;
  assume x y heq;
  have hxy : π (Pair x y ∈ r) { rewrite left heq; refine hz };
  refine ∧ₑ₂ (restrict_iff z r A)
    (∧ᵢ hz (∃ᵢ x (∧ᵢ (hd x (domainI x y r hxy)) (∃ᵢ y heq))))
end;

opaque symbol domain_restrict_lam (A : τ ι) (f : τ ι → τ ι) (C : τ ι) :
  π (domain (restrict (Lambda A f) C) = Int A C) ≔
begin
  assume A f C;
  rewrite (domain_restrict (Lambda A f) C);
  rewrite (domain_lam A f);
  reflexivity
end;

opaque symbol restrict_if (f A a : τ ι) :
  π (fapply (restrict f A) a = If (a ∈ A) (fapply f a) empty) ≔
begin
  assume f A a; refine restrict_apply_if f A a
end;

opaque symbol fun_cons_restrict_eq (f a b B : τ ι) :
  π (f ∈ Pi (cons a b) (λ _, B)) → π (f = cons (Pair a (fapply f a)) (restrict f b)) ≔
begin
  assume f a b B hf;
  refine equality_iffI f (cons (Pair a (fapply f a)) (restrict f b)) _;
  assume z; apply ∧ᵢ
  { assume hz;
    refine ∃ₑ (Pi_memberD f (cons a b) (λ _, B) z hf hz) _; assume x hx;
    refine ∨ₑ (∧ₑ₁ (cons_iff x a b) (∧ₑ₁ hx)) _ _
    { assume hxa;
      refine ∧ₑ₂ (cons_iff z (Pair a (fapply f a)) (restrict f b)) (∨ᵢ₁ _);
      rewrite left hxa; refine ∧ₑ₂ hx }
    { assume hxb;
      refine consI2 z (Pair a (fapply f a)) (restrict f b) _;
      rewrite (∧ₑ₂ hx);
      refine restrictI x (fapply f x) f b _ hxb;
      rewrite left (∧ₑ₂ hx); refine hz } }
  { assume hz;
    refine ∨ₑ (∧ₑ₁ (cons_iff z (Pair a (fapply f a)) (restrict f b)) hz) _ _
    { assume hza; rewrite hza;
      refine apply_Pair f (cons a b) (λ _, B) a hf (consI1 a b) }
    { assume hzr; refine restrictD1 z f b hzr } }
end;

// ===========================================================================
// lam_cong_Ball (port helper; Isabelle's lam_cong is above):
//   A = B → Ball A (λ x, f x = g x) → Lambda(A,f) = Lambda(B,g)
// ===========================================================================

opaque symbol lam_cong_Ball (A B : τ ι) (f g : τ ι → τ ι) :
  π (A = B) → π (Ball A (λ x, f x = g x)) → π (Lambda A f = Lambda B g) ≔
begin
  assume A B f g hAB hfg;
  refine subset_antisym (Lambda A f) (Lambda B g) _ _
  { // Lambda(A,f) ⊆ Lambda(B,g)
    assume p hp;
    have hp' : π (p ∈ RepFun A (λ z, Pair z (f z)))
      { refine ind_eq (eq_sym (Lambda_def A f)) (λ s, p ∈ s) hp };
    have hrep : π (Bex A (λ z, p = Pair z (f z)))
      { refine ∧ₑ₁ (RepFun_iff p A (λ z, Pair z (f z))) hp' };
    refine ∃ₑ hrep _;
    assume x hx;
    have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
    have hpeq : π (p = Pair x (f x)) { refine ∧ₑ₂ hx };
    have hxB : π (x ∈ B) { refine ind_eq (eq_sym hAB) (λ z, x ∈ z) hxA };
    have hfxgx : π (f x = g x) { refine hfg x hxA };
    // p = Pair(x, f(x)) = Pair(x, g(x))
    rewrite hpeq;
    rewrite hfxgx;
    rewrite Lambda_def;
    refine RepFunI x B (λ z, Pair z (g z)) hxB }
  { // Lambda(B,g) ⊆ Lambda(A,f)
    assume p hp;
    have hp' : π (p ∈ RepFun B (λ z, Pair z (g z)))
      { refine ind_eq (eq_sym (Lambda_def B g)) (λ s, p ∈ s) hp };
    have hrep : π (Bex B (λ z, p = Pair z (g z)))
      { refine ∧ₑ₁ (RepFun_iff p B (λ z, Pair z (g z))) hp' };
    refine ∃ₑ hrep _;
    assume x hx;
    have hxB : π (x ∈ B) { refine ∧ₑ₁ hx };
    have hpeq : π (p = Pair x (g x)) { refine ∧ₑ₂ hx };
    have hxA : π (x ∈ A) { refine ind_eq hAB (λ z, x ∈ z) hxB };
    have hfxgx : π (f x = g x) { refine hfg x hxA };
    rewrite hpeq;
    rewrite left hfxgx;
    rewrite Lambda_def;
    refine RepFunI x A (λ z, Pair z (f z)) hxA }
end;

// ===========================================================================
// function_apply_iff (port helper; Isabelle's apply_iff is above):
//   function(f) → a ∈ domain(f) → (Pair(a,b) ∈ f ⇔ fapply(f,a) = b)
// ===========================================================================

opaque symbol function_apply_iff (f a b : τ ι) :
  π (function f) → π (a ∈ domain f) →
  π ((Pair a b ∈ f) ⇔ (fapply f a = b)) ≔
begin
  assume f a b hfunc hdom;
  apply ∧ᵢ
  { // Forward: Pair(a,b) ∈ f → fapply(f,a) = b
    assume hmem;
    refine function_apply_equality a b f hmem hfunc }
  { // Backward: fapply(f,a) = b → Pair(a,b) ∈ f
    assume heq;
    have hpf : π (Pair a (fapply f a) ∈ f)
      { refine function_apply_Pair f a hfunc hdom };
    rewrite left heq;
    apply hpf }
end;

// Image_mono: C ⊆ D → f``C ⊆ f``D   (image is monotone in the argument set)
opaque symbol Image_mono (f C D : τ ι) :
  π (C ⊆ D) → π (Image f C ⊆ Image f D) ≔
begin
  assume f C D hCD z hz;
  refine imageE z f C (z ∈ Image f D) hz _;
  assume x hxz hxC;
  refine imageI x z f D hxz (hCD x hxC)
end;

// Image_fun_subset: f ∈ A→B → f``C ⊆ B   (the image of anything lands in the
// codomain)
opaque symbol Image_fun_subset (f A B C : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (Image f C ⊆ B) ≔
begin
  assume f A B C hf z hz;
  refine imageE z f C (z ∈ B) hz _;
  assume x hxz hxC;
  have hS : π (Pair x z ∈ Sigma A (λ _, B))
    { refine Pi_subset_Sigma f A (λ _, B) hf (Pair x z) hxz };
  refine ind_eq (eq_sym (snd_conv x z)) (λ w, w ∈ B) (snd_type (Pair x z) A (λ _, B) hS)
end;

// Pi_weaken_type: weaken the codomain family pointwise (func.thy)
opaque symbol Pi_weaken_type (f A : τ ι) (B D : τ ι → τ ι) :
  π (f ∈ Pi A B) → (Π x : τ ι, π (x ∈ A) → π (B x ⊆ D x)) → π (f ∈ Pi A D) ≔
begin
  assume f A B D hf hBD;
  have hparts : π (function f ∧ (f ⊆ Sigma A B ∧ A ⊆ domain f))
    { refine ∧ₑ₁ (Pi_iff f A B) hf };
  refine ∧ₑ₂ (Pi_iff f A D) _;
  refine ∧ᵢ (∧ₑ₁ hparts) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ hparts)));
  assume p hp;
  have hpS : π (p ∈ Sigma A B) { refine ∧ₑ₁ (∧ₑ₂ hparts) p hp };
  refine ∃ₑ (SigmaD p A B hpS) _;
  assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  rewrite hpeq;
  refine SigmaI x y A D (∧ₑ₁ hx) (hBD x (∧ₑ₁ hx) y (∧ₑ₁ hy))
end;

// fun_weaken_type: weaken a non-dependent codomain (func.thy)
opaque symbol fun_weaken_type (f A B D : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (B ⊆ D) → π (f ∈ Pi A (λ _, D)) ≔
begin
  assume f A B D hf hBD;
  refine Pi_weaken_type f A (λ _, B) (λ _, D) hf _;
  assume x hx;
  refine hBD
end;

// ===========================================================================
// Unions of Functions   (func.thy §7)
// ===========================================================================

// The Union of a set of COMPATIBLE functions is a function
opaque symbol function_Union (S : τ ι) :
  π (Ball S (λ x, function x)) →
  π (Ball S (λ x, Ball S (λ y, x ⊆ y ∨ y ⊆ x))) →
  π (function (Union S)) ≔
begin
  assume S hfun hcomp;
  refine functionI (Union S) _;
  assume x y y' h1 h2;
  refine UnionE_h (Pair x y) S (y = y') h1 _; assume F hF1 hFS;
  refine UnionE_h (Pair x y') S (y = y') h2 _; assume G hG1 hGS;
  refine ∨ₑ (hcomp F hFS G hGS) _ _
  { assume hFG; refine functionD G (hfun G hGS) x y y' (hFG (Pair x y) hF1) hG1 }
  { assume hGF; refine functionD F (hfun F hFS) x y y' hF1 (hGF (Pair x y') hG1) }
end;

opaque symbol fun_Union (S : τ ι) :
  π (Ball S (λ f, `∃ (C : τ ι), `∃ (D : τ ι), f ∈ Pi C (λ _, D))) →
  π (Ball S (λ f, Ball S (λ y, f ⊆ y ∨ y ⊆ f))) →
  π (Union S ∈ Pi (domain (Union S)) (λ _, range (Union S))) ≔
begin
  assume S hS hcomp;
  refine function_imp_Pi (Union S) _ _
  { refine function_Union S _ hcomp;
    assume F hF;
    refine ∃ₑ (hS F hF) _; assume C hC;
    refine ∃ₑ hC _; assume D hD;
    refine fun_is_function F C (λ _, D) hD }
  { rewrite relation_def;
    assume z hz;
    refine UnionE_h z S (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y) hz _;
    assume F hzF hFS;
    refine ∃ₑ (hS F hFS) _; assume C hC;
    refine ∃ₑ hC _; assume D hD;
    refine relationD_h F z (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y)
      (Pi_relation F C (λ _, D) hD) hzF _;
    assume x y heq; refine ∃ᵢ x (∃ᵢ y heq) }
end;

opaque symbol gen_relation_Union (F : τ ι) :
  (Π (f : τ ι), π (f ∈ F) → π (relation f)) → π (relation (Union F)) ≔
begin
  assume F h;
  rewrite relation_def;
  assume z hz;
  refine UnionE_h z F (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y) hz _;
  assume f hzf hfF;
  refine relationD_h f z (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y) (h f hfF) hzf _;
  assume x y heq; refine ∃ᵢ x (∃ᵢ y heq)
end;

// The Union of 2 disjoint functions is a function
opaque symbol fun_disjoint_Un (f A B g C D : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (g ∈ Pi C (λ _, D)) → π (Int A C = empty) →
  π (Un f g ∈ Pi (Un A C) (λ _, Un B D)) ≔
begin
  assume f A B g C D hf hg hAC;
  have hdisj : Π (x y y' : τ ι), π (Pair x y ∈ f) → π (Pair x y' ∈ g) → π ⊥
    { assume x y y' h1 h2;
      refine not_mem_empty x _;
      rewrite left hAC;
      refine IntI x A C (domain_type x y f A (λ _, B) h1 hf)
        (domain_type x y' g C (λ _, D) h2 hg) };
  refine ∧ₑ₂ (Pi_iff (Un f g) (Un A C) (λ _, Un B D)) (∧ᵢ _ (∧ᵢ _ _))
  { refine functionI (Un f g) _;
    assume x y y' h1 h2;
    refine ∨ₑ (∧ₑ₁ (Un_iff (Pair x y) f g) h1) _ _
    { assume h1f;
      refine ∨ₑ (∧ₑ₁ (Un_iff (Pair x y') f g) h2) _ _
      { assume h2f; refine apply_equality2 x y f y' A (λ _, B) h1f h2f hf }
      { assume h2g; refine ⊥ₑ (hdisj x y y' h1f h2g) } }
    { assume h1g;
      refine ∨ₑ (∧ₑ₁ (Un_iff (Pair x y') f g) h2) _ _
      { assume h2f; refine ⊥ₑ (hdisj x y' y h2f h1g) }
      { assume h2g; refine apply_equality2 x y g y' C (λ _, D) h1g h2g hg } } }
  { assume z hz;
    refine ∨ₑ (∧ₑ₁ (Un_iff z f g) hz) _ _
    { assume hzf;
      refine SigmaE_h z A (λ _, B) (z ∈ Sigma (Un A C) (λ _, Un B D))
        (fun_is_rel f A (λ _, B) hf z hzf) _;
      assume x y hx hy heq; rewrite heq;
      refine SigmaI x y (Un A C) (λ _, Un B D) (UnI1 x A C hx) (UnI1 y B D hy) }
    { assume hzg;
      refine SigmaE_h z C (λ _, D) (z ∈ Sigma (Un A C) (λ _, Un B D))
        (fun_is_rel g C (λ _, D) hg z hzg) _;
      assume x y hx hy heq; rewrite heq;
      refine SigmaI x y (Un A C) (λ _, Un B D) (UnI2 x A C hx) (UnI2 y B D hy) } }
  { assume x hx;
    refine ∨ₑ (∧ₑ₁ (Un_iff x A C) hx) _ _
    { assume hxA;
      refine domainI x (fapply f x) (Un f g)
        (UnI1 (Pair x (fapply f x)) f g (apply_Pair f A (λ _, B) x hf hxA)) }
    { assume hxC;
      refine domainI x (fapply g x) (Un f g)
        (UnI2 (Pair x (fapply g x)) f g (apply_Pair g C (λ _, D) x hg hxC)) } }
end;

opaque symbol fun_disjoint_apply1 (a g f : τ ι) :
  π (a ∉ domain g) → π (fapply (Un f g) a = fapply f a) ≔
begin
  assume a g f ha;
  refine fapply_cong_h (Un f g) f a _ _
  { assume y hy;
    refine ∨ₑ (∧ₑ₁ (Un_iff (Pair a y) f g) hy) (λ h, h) _;
    assume hg; refine ⊥ₑ (ha (domainI a y g hg)) }
  { assume y hy; refine UnI1 (Pair a y) f g hy }
end;

opaque symbol fun_disjoint_apply2 (c f g : τ ι) :
  π (c ∉ domain f) → π (fapply (Un f g) c = fapply g c) ≔
begin
  assume c f g hc;
  refine fapply_cong_h (Un f g) g c _ _
  { assume y hy;
    refine ∨ₑ (∧ₑ₁ (Un_iff (Pair c y) f g) hy) _ (λ h, h);
    assume hf; refine ⊥ₑ (hc (domainI c y f hf)) }
  { assume y hy; refine UnI2 (Pair c y) f g hy }
end;

// ===========================================================================
// Domain and Range of a Function or Relation   (func.thy §8; domain_of_fun
// is above)
// ===========================================================================

opaque symbol apply_rangeI (f A : τ ι) (B : τ ι → τ ι) (a : τ ι) :
  π (f ∈ Pi A B) → π (a ∈ A) → π (fapply f a ∈ range f) ≔
begin
  assume f A B a hf ha; refine rangeI a (fapply f a) f (apply_Pair f A B a hf ha)
end;

opaque symbol range_of_fun (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (f ∈ Pi A (λ _, range f)) ≔
begin
  assume f A B hf;
  refine Pi_type f A B (λ _, range f) hf _;
  assume x hx; refine apply_rangeI f A B x hf hx
end;

// ===========================================================================
// Extensions of Functions   (func.thy §9)
// ===========================================================================

opaque symbol fun_extend (f A B c b : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (c ∉ A) →
  π (cons (Pair c b) f ∈ Pi (cons c A) (λ _, cons b B)) ≔
begin
  assume f A B c b hf hc;
  have hdisj : π (Int (singleton c) A = empty)
    { refine equals0I (Int (singleton c) A) _;
      assume x hx;
      refine hc _;
      rewrite left (∧ₑ₁ (singleton_iff x c) (IntD1 x (singleton c) A hx));
      refine IntD2 x (singleton c) A hx };
  have h : π (Un (singleton (Pair c b)) f ∈
              Pi (Un (singleton c) A) (λ _, Un (singleton b) B))
    { refine fun_disjoint_Un (singleton (Pair c b)) (singleton c) (singleton b) f A B
        (singleton_fun c b) hf hdisj };
  rewrite left (cons_eq_h (Pair c b) f);
  rewrite left (cons_eq_h c A);
  rewrite left (cons_eq_h b B);
  refine h
end;

opaque symbol fun_extend3 (f A B c b : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (c ∉ A) → π (b ∈ B) →
  π (cons (Pair c b) f ∈ Pi (cons c A) (λ _, B)) ≔
begin
  assume f A B c b hf hc hb;
  refine fun_weaken_type (cons (Pair c b) f) (cons c A) (cons b B) B
    (fun_extend f A B c b hf hc) _;
  assume x hx;
  refine ∨ₑ (∧ₑ₁ (cons_iff x b B) hx) _ (λ h, h);
  assume hxb; rewrite hxb; refine hb
end;

opaque symbol extend_apply (c f b a : τ ι) :
  π (c ∉ domain f) → π (fapply (cons (Pair c b) f) a = If (a = c) b (fapply f a)) ≔
begin
  assume c f b a hc;
  refine ∨ₑ (em (a = c)) _ _
  { assume hac;
    rewrite (if_P (a = c) b (fapply f a) hac);
    rewrite hac;
    have e : π (fapply (cons (Pair c b) f) c = fapply (singleton (Pair c b)) c)
      { refine fapply_cong_h (cons (Pair c b) f) (singleton (Pair c b)) c _ _
        { assume y hy;
          refine ∨ₑ (∧ₑ₁ (cons_iff (Pair c y) (Pair c b) f) hy) _ _
          { assume h; refine ∧ₑ₂ (singleton_iff (Pair c y) (Pair c b)) h }
          { assume h; refine ⊥ₑ (hc (domainI c y f h)) } }
        { assume y hy;
          refine ∧ₑ₂ (cons_iff (Pair c y) (Pair c b) f)
            (∨ᵢ₁ (∧ₑ₁ (singleton_iff (Pair c y) (Pair c b)) hy)) } };
    rewrite e;
    refine function_apply_equality c b (singleton (Pair c b)) (singletonI (Pair c b))
      (fun_is_function (singleton (Pair c b)) (singleton c) (λ _, singleton b)
        (singleton_fun c b)) }
  { assume hac;
    rewrite (if_not_P (a = c) b (fapply f a) hac);
    refine fapply_cong_h (cons (Pair c b) f) f a _ _
    { assume y hy;
      refine ∨ₑ (∧ₑ₁ (cons_iff (Pair a y) (Pair c b) f) hy) _ (λ h, h);
      assume h; refine ⊥ₑ (hac (Pair_inject1 a y c b h)) }
    { assume y hy; refine consI2 (Pair a y) (Pair c b) f hy } }
end;

opaque symbol fun_extend_apply (f A B c b a : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (c ∉ A) →
  π (fapply (cons (Pair c b) f) a = If (a = c) b (fapply f a)) ≔
begin
  assume f A B c b a hf hc;
  refine extend_apply c f b a _;
  rewrite (domain_of_fun f A (λ _, B) hf); refine hc
end;

// lemmas singleton_apply = apply_equality [OF singletonI singleton_fun, simp]
opaque symbol singleton_apply (a b : τ ι) : π (fapply (singleton (Pair a b)) a = b) ≔
begin
  assume a b;
  refine apply_equality a b (singleton (Pair a b)) (singleton a) (λ _, singleton b)
    (singletonI (Pair a b)) (singleton_fun a b)
end;

// For Finite.ML.  Inclusion of right into left is easy
opaque symbol cons_fun_eq (c A B : τ ι) :
  π (c ∉ A) →
  π (Pi (cons c A) (λ _, B) =
     Union (RepFun (Pi A (λ _, B))
       (λ f, Union (RepFun B (λ b, singleton (cons (Pair c b) f)))))) ≔
begin
  assume c A B hc;
  refine equality_iffI (Pi (cons c A) (λ _, B))
    (Union (RepFun (Pi A (λ _, B))
       (λ f, Union (RepFun B (λ b, singleton (cons (Pair c b) f)))))) _;
  assume g; apply ∧ᵢ
  { assume hg;
    have hsub : π (A ⊆ cons c A) { assume x hx; refine consI2 x c A hx };
    refine UN_I (restrict g A) g (Pi A (λ _, B))
      (λ f, Union (RepFun B (λ b, singleton (cons (Pair c b) f))))
      (restrict_type2 g (cons c A) (λ _, B) A hg hsub) _;
    refine UN_I (fapply g c) g B (λ b, singleton (cons (Pair c b) (restrict g A)))
      (apply_funtype g (cons c A) B c hg (consI1 c A)) _;
    refine ∧ₑ₂ (singleton_iff g (cons (Pair c (fapply g c)) (restrict g A))) _;
    refine fun_cons_restrict_eq g c A B hg }
  { assume hg;
    refine UN_E g (Pi A (λ _, B))
      (λ f, Union (RepFun B (λ b, singleton (cons (Pair c b) f))))
      (g ∈ Pi (cons c A) (λ _, B)) hg _;
    assume f hf hg1;
    refine UN_E g B (λ b, singleton (cons (Pair c b) f))
      (g ∈ Pi (cons c A) (λ _, B)) hg1 _;
    assume b hb hg2;
    rewrite (∧ₑ₁ (singleton_iff g (cons (Pair c b) f)) hg2);
    refine fun_extend3 f A B c b hf hc hb }
end;

opaque symbol succ_fun_eq (n B : τ ι) :
  π (Pi (succ n) (λ _, B) =
     Union (RepFun (Pi n (λ _, B))
       (λ f, Union (RepFun B (λ b, singleton (cons (Pair n b) f)))))) ≔
begin
  assume n B;
  rewrite (succ_def n);
  refine cons_fun_eq n n B (mem_not_refl n)
end;

// ===========================================================================
// Function Updates   (func.thy §10)
// ===========================================================================

// update(f,a,b) ≡ λx∈cons(a, domain(f)). if(x=a, b, f`x)     (f(a:=b))
constant symbol update (f a b : τ ι) : τ ι;
constant symbol update_def (f a b : τ ι) :
  π (update f a b = Lambda (cons a (domain f)) (λ x, If (x = a) b (fapply f x)));

opaque symbol update_apply (f x y z : τ ι) :
  π (fapply (update f x y) z = If (z = x) y (fapply f z)) ≔
begin
  assume f x y z;
  rewrite (update_def f x y);
  refine ∨ₑ (em (z ∈ cons x (domain f))) _ _
  { assume hz;
    rewrite (beta (cons x (domain f)) (λ w, If (w = x) y (fapply f w)) z hz);
    reflexivity }
  { assume hz;
    have h0 : π (fapply (Lambda (cons x (domain f)) (λ w, If (w = x) y (fapply f w))) z
                 = empty)
      { refine apply_0 z (Lambda (cons x (domain f)) (λ w, If (w = x) y (fapply f w))) _;
        rewrite (domain_lam (cons x (domain f)) (λ w, If (w = x) y (fapply f w)));
        refine hz };
    rewrite h0;
    have hzx : π (¬ (z = x)) { assume e; refine hz _; rewrite e; refine consI1 x (domain f) };
    rewrite (if_not_P (z = x) y (fapply f z) hzx);
    symmetry; refine apply_0 z f _;
    assume hd; refine hz (consI2 z x (domain f) hd) }
end;

opaque symbol update_idem (f x y A : τ ι) (B : τ ι → τ ι) :
  π (fapply f x = y) → π (f ∈ Pi A B) → π (x ∈ A) → π (update f x y = f) ≔
begin
  assume f x y A B hfx hf hx;
  have hdom : π (cons x (domain f) = A)
    { rewrite (domain_of_fun f A B hf); refine cons_absorb_h x A hx };
  rewrite (update_def f x y);
  refine eq_trans _ (eta f A B hf);
  refine lam_cong (cons x (domain f)) A (λ w, If (w = x) y (fapply f w))
    (λ w, fapply f w) hdom _;
  assume w hw;
  refine ∨ₑ (em (w = x)) _ _
  { assume hwx;
    refine eq_trans (if_P (w = x) y (fapply f w) hwx) _;
    rewrite hwx; symmetry; refine hfx }
  { assume hwx; refine if_not_P (w = x) y (fapply f w) hwx }
end;

opaque symbol domain_update (f x y : τ ι) :
  π (domain (update f x y) = cons x (domain f)) ≔
begin
  assume f x y;
  rewrite (update_def f x y);
  refine domain_lam (cons x (domain f)) (λ w, If (w = x) y (fapply f w))
end;

opaque symbol update_type (f A : τ ι) (B : τ ι → τ ι) (x y : τ ι) :
  π (f ∈ Pi A B) → π (x ∈ A) → π (y ∈ B x) → π (update f x y ∈ Pi A B) ≔
begin
  assume f A B x y hf hx hy;
  have hdom : π (cons x (domain f) = A)
    { rewrite (domain_of_fun f A B hf); refine cons_absorb_h x A hx };
  rewrite (update_def f x y);
  rewrite hdom;
  refine lam_type A (λ w, If (w = x) y (fapply f w)) B _;
  assume w hw;
  refine ∨ₑ (em (w = x)) _ _
  { assume hwx;
    refine ind_eq (if_P (w = x) y (fapply f w) hwx) (λ t, t ∈ B w)
      (ind_eq hwx (λ t, y ∈ B t) hy) }
  { assume hwx;
    refine ind_eq (if_not_P (w = x) y (fapply f w) hwx) (λ t, t ∈ B w)
      (apply_type f A B w hf hw) }
end;

// ===========================================================================
// Monotonicity Theorems   (func.thy §11)
// ===========================================================================

// Replacement in its Various Forms

// Not easy to express monotonicity in P, since any "bigger" predicate
// would have to be single-valued
opaque symbol Replace_mono (A B : τ ι) (P : τ ι → τ ι → Prop) :
  π (A ⊆ B) → π (Replace A P ⊆ Replace B P) ≔
begin
  assume A B P hAB b hb;
  refine ReplaceE b A P (b ∈ Replace B P) hb _;
  assume x hx hP hu;
  refine ReplaceI x b B P hP (hAB x hx) _;
  assume y hy; refine hu y hy
end;

opaque symbol RepFun_mono (A B : τ ι) (f : τ ι → τ ι) :
  π (A ⊆ B) → π (RepFun A f ⊆ RepFun B f) ≔
begin
  assume A B f hAB y hy;
  refine RepFunE y A f (y ∈ RepFun B f) hy _;
  assume x hx hyx; refine RepFun_eqI y x B f hyx (hAB x hx)
end;

opaque symbol Union_mono (A B : τ ι) : π (A ⊆ B) → π (Union A ⊆ Union B) ≔
begin
  assume A B hAB x hx;
  refine UnionE_h x A (x ∈ Union B) hx _;
  assume C hxC hCA; refine UnionI x C B hxC (hAB C hCA)
end;

opaque symbol UN_mono (A C : τ ι) (B D : τ ι → τ ι) :
  π (A ⊆ C) → (Π (x : τ ι), π (x ∈ A) → π (B x ⊆ D x)) →
  π (Union (RepFun A B) ⊆ Union (RepFun C D)) ≔
begin
  assume A C B D hAC hBD y hy;
  refine UN_E y A B (y ∈ Union (RepFun C D)) hy _;
  assume x hx hyx; refine UN_I x y C D (hAC x hx) (hBD x hx y hyx)
end;

// Intersection is ANTI-monotonic.  There are TWO premises!
opaque symbol Inter_anti_mono (A B : τ ι) :
  π (A ⊆ B) → π (A ≠ empty) → π (Inter B ⊆ Inter A) ≔
begin
  assume A B hAB hA x hx;
  refine InterI x A _ hA;
  assume y hy; refine InterD x y B hx (hAB y hy)
end;

opaque symbol cons_mono (C D a : τ ι) : π (C ⊆ D) → π (cons a C ⊆ cons a D) ≔
begin
  assume C D a hCD x hx;
  refine ∨ₑ (∧ₑ₁ (cons_iff x a C) hx) _ _
  { assume e; rewrite e; refine consI1 a D }
  { assume h; refine consI2 x a D (hCD x h) }
end;

opaque symbol Un_mono (A C B D : τ ι) :
  π (A ⊆ C) → π (B ⊆ D) → π (Un A B ⊆ Un C D) ≔
begin
  assume A C B D hAC hBD x hx;
  refine ∨ₑ (∧ₑ₁ (Un_iff x A B) hx) _ _
  { assume h; refine UnI1 x C D (hAC x h) }
  { assume h; refine UnI2 x C D (hBD x h) }
end;

opaque symbol Int_mono (A C B D : τ ι) :
  π (A ⊆ C) → π (B ⊆ D) → π (Int A B ⊆ Int C D) ≔
begin
  assume A C B D hAC hBD x hx;
  refine IntI x C D (hAC x (IntD1 x A B hx)) (hBD x (IntD2 x A B hx))
end;

// Standard Products, Sums and Function Spaces

opaque symbol Sigma_mono (A C : τ ι) (B D : τ ι → τ ι) :
  π (A ⊆ C) → (Π (x : τ ι), π (x ∈ A ⇒ B x ⊆ D x)) →
  π (Sigma A B ⊆ Sigma C D) ≔
begin
  assume A C B D hAC hBD z hz;
  refine SigmaE_h z A B (z ∈ Sigma C D) hz _;
  assume x y hx hy heq; rewrite heq;
  refine SigmaI x y C D (hAC x hx) (hBD x hx y hy)
end;

opaque symbol sum_mono (A C B D : τ ι) :
  π (A ⊆ C) → π (B ⊆ D) → π (sum A B ⊆ sum C D) ≔
begin
  assume A C B D hAC hBD u hu;
  refine sumE u A B (u ∈ sum C D) hu _ _
  { assume x hx e; rewrite e; refine InlI x C D (hAC x hx) }
  { assume y hy e; rewrite e; refine InrI y C D (hBD y hy) }
end;

// Note that B->A and C->A are typically disjoint!
opaque symbol Pi_mono (B C A : τ ι) :
  π (B ⊆ C) → π (Pi A (λ _, B) ⊆ Pi A (λ _, C)) ≔
begin
  assume B C A hBC f hf; refine fun_weaken_type f A B C hf hBC
end;

opaque symbol lam_mono (A B : τ ι) (c : τ ι → τ ι) :
  π (A ⊆ B) → π (Lambda A c ⊆ Lambda B c) ≔
begin
  assume A B c hAB p hp;
  refine lamE p A c (p ∈ Lambda B c) hp _;
  assume x hx e; rewrite e; refine lamI x B c (hAB x hx)
end;

// Converse, Domain, Range, Field

opaque symbol converse_mono (r s : τ ι) : π (r ⊆ s) → π (converse r ⊆ converse s) ≔
begin
  assume r s hrs z hz;
  refine converseE_h z r (z ∈ converse s) hz _;
  assume x y e hxy; rewrite e; refine converseI x y s (hrs (Pair x y) hxy)
end;

opaque symbol domain_mono (r s : τ ι) : π (r ⊆ s) → π (domain r ⊆ domain s) ≔
begin
  assume r s hrs x hx;
  refine domainE_h x r (x ∈ domain s) hx _;
  assume y hy; refine domainI x y s (hrs (Pair x y) hy)
end;

// lemmas domain_rel_subset = subset_trans [OF domain_mono domain_subset]
opaque symbol domain_rel_subset (r A : τ ι) (B : τ ι → τ ι) :
  π (r ⊆ Sigma A B) → π (domain r ⊆ A) ≔
begin
  assume r A B hr x hx;
  refine domainE_h x r (x ∈ A) hx _;
  assume y hy; refine SigmaD1_h x y A B (hr (Pair x y) hy)
end;

opaque symbol range_mono (r s : τ ι) : π (r ⊆ s) → π (range r ⊆ range s) ≔
begin
  assume r s hrs y hy;
  refine rangeE_h y r (y ∈ range s) hy _;
  assume x hx; refine rangeI x y s (hrs (Pair x y) hx)
end;

// lemmas range_rel_subset = subset_trans [OF range_mono range_subset]
opaque symbol range_rel_subset (r A B : τ ι) :
  π (r ⊆ Sigma A (λ _, B)) → π (range r ⊆ B) ≔
begin
  assume r A B hr y hy;
  refine rangeE_h y r (y ∈ B) hy _;
  assume x hx; refine SigmaD2_h x y A (λ _, B) (hr (Pair x y) hx)
end;

opaque symbol field_mono (r s : τ ι) : π (r ⊆ s) → π (field r ⊆ field s) ≔
begin
  assume r s hrs;
  rewrite (field_def r); rewrite (field_def s);
  refine Un_mono (domain r) (domain s) (range r) (range s)
    (domain_mono r s hrs) (range_mono r s hrs)
end;

// Images

opaque symbol image_pair_mono (r s A B : τ ι) :
  (Π (x y : τ ι), π (Pair x y ∈ r) → π (Pair x y ∈ s)) → π (A ⊆ B) →
  π (Image r A ⊆ Image s B) ≔
begin
  assume r s A B hrs hAB y hy;
  refine imageE y r A (y ∈ Image s B) hy _;
  assume x hxy hx; refine imageI x y s B (hrs x y hxy) (hAB x hx)
end;

opaque symbol vimage_pair_mono (r s A B : τ ι) :
  (Π (x y : τ ι), π (Pair x y ∈ r) → π (Pair x y ∈ s)) → π (A ⊆ B) →
  π (vimage r A ⊆ vimage s B) ≔
begin
  assume r s A B hrs hAB x hx;
  refine vimageE x r A (x ∈ vimage s B) hx _;
  assume y hxy hy; refine vimageI x y s B (hrs x y hxy) (hAB y hy)
end;

opaque symbol image_mono (r s A B : τ ι) :
  π (r ⊆ s) → π (A ⊆ B) → π (Image r A ⊆ Image s B) ≔
begin
  assume r s A B hrs hAB;
  refine image_pair_mono r s A B _ hAB;
  assume x y h; refine hrs (Pair x y) h
end;

opaque symbol vimage_mono (r s A B : τ ι) :
  π (r ⊆ s) → π (A ⊆ B) → π (vimage r A ⊆ vimage s B) ≔
begin
  assume r s A B hrs hAB;
  refine vimage_pair_mono r s A B _ hAB;
  assume x y h; refine hrs (Pair x y) h
end;

opaque symbol Collect_mono (A B : τ ι) (P Q : τ ι → Prop) :
  π (A ⊆ B) → (Π (x : τ ι), π (x ∈ A) → π (P x ⇒ Q x)) →
  π (Collect A P ⊆ Collect B Q) ≔
begin
  assume A B P Q hAB hPQ x hx;
  refine CollectE x A P (x ∈ Collect B Q) hx _;
  assume hxA hPx; refine CollectI x B Q (hAB x hxA) (hPQ x hxA hPx)
end;

// Useful with simp; contributed by Clemens Ballarin.

opaque symbol bex_image_simp (f X : τ ι) (Y : τ ι → τ ι) (A : τ ι) (P : τ ι → Prop) :
  π (f ∈ Pi X Y) → π (A ⊆ X) →
  π (Bex (Image f A) P ⇔ Bex A (λ x, P (fapply f x))) ≔
begin
  assume f X Y A P hf hA;
  apply ∧ᵢ
  { assume h; refine ∃ₑ h _; assume y hy;
    refine imageE y f A (Bex A (λ x, P (fapply f x))) (∧ₑ₁ hy) _;
    assume x hxy hx;
    refine ∃ᵢ x (∧ᵢ hx _);
    rewrite (apply_equality x y f X Y hxy hf); refine ∧ₑ₂ hy }
  { assume h; refine ∃ₑ h _; assume x hx;
    refine ∃ᵢ (fapply f x) (∧ᵢ _ (∧ₑ₂ hx));
    refine imageI x (fapply f x) f A (apply_Pair f X Y x hf (hA x (∧ₑ₁ hx))) (∧ₑ₁ hx) }
end;

opaque symbol ball_image_simp (f X : τ ι) (Y : τ ι → τ ι) (A : τ ι) (P : τ ι → Prop) :
  π (f ∈ Pi X Y) → π (A ⊆ X) →
  π (Ball (Image f A) P ⇔ Ball A (λ x, P (fapply f x))) ≔
begin
  assume f X Y A P hf hA;
  apply ∧ᵢ
  { assume h x hx;
    refine h (fapply f x)
      (imageI x (fapply f x) f A (apply_Pair f X Y x hf (hA x hx)) hx) }
  { assume h y hy;
    refine imageE y f A (P y) hy _;
    assume x hxy hx;
    rewrite left (apply_equality x y f X Y hxy hf); refine h x hx }
end;
