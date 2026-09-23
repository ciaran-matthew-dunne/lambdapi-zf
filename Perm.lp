// Perm: Injections, Surjections, Bijections, Composition
//
// Isabelle source: Perm.thy
// The theory underlying permutation groups:
//   -- Composition of relations, the identity relation
//   -- Injections, surjections, bijections
//   -- Lemmas for the Schroeder-Bernstein Theorem

require open ZF.ZF_Base ZF.upair ZF.pair ZF.equalities ZF.func;

// ===========================================================================
// Definitions
// ===========================================================================

// composition of relations and functions; NOT Suppes's relative product
//   r O s ≡ {xz ∈ domain(s)*range(r) . ∃x y z. xz=⟨x,z⟩ ∧ ⟨x,y⟩:s ∧ ⟨y,z⟩:r}
// isa: comp
constant symbol rcomp (r s : τ ι) : τ ι;
// isa: comp_def
constant symbol rcomp_def (r s : τ ι) :
  π (rcomp r s = Collect (cart_prod (domain s) (range r))
    (λ xz, `∃ (x : τ ι), `∃ (y : τ ι), `∃ (z : τ ι),
       xz = Pair x z ∧ Pair x y ∈ s ∧ Pair y z ∈ r));

// the identity function for A:  id(A) ≡ (λx∈A. x)
// isa: id
constant symbol id_fun (A : τ ι) : τ ι;
// isa: id_def
constant symbol id_fun_def (A : τ ι) : π (id_fun A = Lambda A (λ x, x));

// one-to-one functions from A to B:
//   inj(A,B) ≡ { f ∈ A->B. ∀w∈A. ∀x∈A. f`w=f`x ⟶ w=x}
constant symbol inj (A B : τ ι) : τ ι;
constant symbol inj_def (A B : τ ι) :
  π (inj A B =
     Collect (Pi A (λ _, B))
       (λ f, Ball A (λ w, Ball A (λ x, fapply f w = fapply f x ⇒ w = x))));

// onto functions from A to B:  surj(A,B) ≡ { f ∈ A->B . ∀y∈B. ∃x∈A. f`x=y}
constant symbol surj (A B : τ ι) : τ ι;
constant symbol surj_def (A B : τ ι) :
  π (surj A B =
     Collect (Pi A (λ _, B))
       (λ f, Ball B (λ y, Bex A (λ x, fapply f x = y))));

// one-to-one and onto functions:  bij(A,B) ≡ inj(A,B) ∩ surj(A,B)
constant symbol bij (A B : τ ι) : τ ι;
constant symbol bij_def (A B : τ ι) : π (bij A B = Int (inj A B) (surj A B));

// ===========================================================================
// Port helpers: func.thy / equalities.thy facts used throughout this theory
// ===========================================================================

// apply_equality (func.thy): ⟦⟨a,b⟩ ∈ f; f ∈ Pi(A,B)⟧ ⟹ f`a = b
opaque symbol apply_equality (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (fapply f a = b) ≔
begin
  assume a b f A B hmem hfPi;
  refine function_apply_equality a b f hmem (Pi_function f A B hfPi)
end;

// domain_type (func.thy): ⟦⟨a,b⟩ ∈ f; f ∈ Pi(A,B)⟧ ⟹ a ∈ A
opaque symbol domain_type (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (a ∈ A) ≔
begin
  assume a b f A B hmem hfPi;
  have hsub : π (f ⊆ Sigma A B) { refine Pi_subset_Sigma f A B hfPi };
  have hSig : π (Pair a b ∈ Sigma A B) { refine subsetD f (Sigma A B) (Pair a b) hsub hmem };
  refine ind_eq (eq_sym (fst_conv a b)) (λ w, w ∈ A) (fst_type (Pair a b) A B hSig)
end;

// range_type (func.thy): ⟦⟨a,b⟩ ∈ f; f ∈ Pi(A,B)⟧ ⟹ b ∈ B(a)
opaque symbol range_type (a b f A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ f) → π (f ∈ Pi A B) → π (b ∈ B a) ≔
begin
  assume a b f A B hmem hfPi;
  have hsub : π (f ⊆ Sigma A B) { refine Pi_subset_Sigma f A B hfPi };
  have hSig : π (Pair a b ∈ Sigma A B) { refine subsetD f (Sigma A B) (Pair a b) hsub hmem };
  have h2 : π (snd (Pair a b) ∈ B (fst (Pair a b))) { refine snd_type (Pair a b) A B hSig };
  have h3 : π (b ∈ B (fst (Pair a b)))
    { refine ind_eq (eq_sym (snd_conv a b)) (λ w, w ∈ B (fst (Pair a b))) h2 };
  refine ind_eq (eq_sym (fst_conv a b)) (λ w, b ∈ B w) h3
end;

// converse_converse (equalities.thy): r<=Sigma(A,B) ⟹ converse(converse(r)) = r
opaque symbol converse_converse (r A : τ ι) (B : τ ι → τ ι) :
  π (r ⊆ Sigma A B) → π (converse (converse r) = r) ≔
begin
  assume r A B hsub;
  refine equality_iffI (converse (converse r)) r _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine ∃ₑ (converseE_ex z (converse r) hz) _;
    assume x hx;
    refine ∃ₑ hx _;
    assume y hy;
    have hzeq : π (z = Pair x y) { refine ∧ₑ₁ hy };
    have hyx : π (Pair y x ∈ converse r) { refine ∧ₑ₂ hy };
    have hxy : π (Pair x y ∈ r) { refine converseD y x r hyx };
    rewrite hzeq;
    refine hxy }
  { assume hz;
    have hzS : π (z ∈ Sigma A B) { refine hsub z hz };
    have hbex : π (Bex A (λ x, Bex (B x) (λ y, z = Pair x y)))
      { refine SigmaD z A B hzS };
    refine ∃ₑ hbex _;
    assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _;
    assume y hy;
    have hzeq : π (z = Pair x y) { refine ∧ₑ₂ hy };
    have hxy : π (Pair x y ∈ r) { refine ind_eq (eq_sym hzeq) (λ w, w ∈ r) hz };
    have h1 : π (Pair y x ∈ converse r) { refine converseI x y r hxy };
    have h2 : π (Pair x y ∈ converse (converse r)) { refine converseI y x (converse r) h1 };
    rewrite hzeq;
    refine h2 }
end;

// ---------------------------------------------------------------------------
// Private helpers standing in for facts missing from upstream modules
// ---------------------------------------------------------------------------

// pair.thy: ⟨a,b⟩ ∈ Sigma(A,B) ⟹ a ∈ A
private opaque symbol SigmaD1_pair_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (a ∈ A) ≔
begin
  assume a b A B h;
  refine ind_eq (eq_sym (fst_conv a b)) (λ w, w ∈ A) (fst_type (Pair a b) A B h)
end;

// pair.thy: ⟨a,b⟩ ∈ Sigma(A,B) ⟹ b ∈ B(a)
private opaque symbol SigmaD2_pair_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (b ∈ B a) ≔
begin
  assume a b A B h;
  have h2 : π (snd (Pair a b) ∈ B (fst (Pair a b))) { refine snd_type (Pair a b) A B h };
  have h3 : π (b ∈ B (fst (Pair a b)))
    { refine ind_eq (eq_sym (snd_conv a b)) (λ w, w ∈ B (fst (Pair a b))) h2 };
  refine ind_eq (eq_sym (fst_conv a b)) (λ w, b ∈ B w) h3
end;

// func.thy: the image of {a} under a function containing ⟨a,b⟩ is {b}
private opaque symbol image_singleton_fun_h (f a b : τ ι) :
  π (function f) → π (Pair a b ∈ f) → π (Image f (singleton a) = singleton b) ≔
begin
  assume f a b hf hab;
  refine equality_iffI (Image f (singleton a)) (singleton b) _;
  assume y;
  apply ∧ᵢ
  { assume hy;
    have hay : π (Pair a y ∈ f) { refine ∧ₑ₁ (image_singleton_iff y a f) hy };
    refine ∧ₑ₂ (singleton_iff y b) (functionD f hf a y b hay hab) }
  { assume hy;
    have hyb : π (y = b) { refine ∧ₑ₁ (singleton_iff y b) hy };
    rewrite hyb;
    refine ∧ₑ₂ (image_singleton_iff b a f) hab }
end;

// func.thy lam_funtype: (λx∈A. b(x)) ∈ A -> {b(x). x ∈ A}
private opaque symbol lam_funtype_h (A : τ ι) (b : τ ι → τ ι) :
  π (Lambda A b ∈ Pi A (λ _, RepFun A b)) ≔
begin
  assume A b;
  refine lam_type A b (λ _, RepFun A b) _;
  assume x hx; refine RepFunI x A b hx
end;

// func.thy (restrict_iff, pair form): ⟨a,b⟩ ∈ restrict(f,A) ⟹ a ∈ A
private opaque symbol restrict_pair_dom_h (a b f A : τ ι) :
  π (Pair a b ∈ restrict f A) → π (a ∈ A) ≔
begin
  assume a b f A h;
  refine ∃ₑ (∧ₑ₂ (restrictE (Pair a b) f A h)) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  refine ind_eq (Pair_inject1 a b x y hy) (λ w, w ∈ A) (∧ₑ₁ hx)
end;

// func.thy restrict_type2: ⟦f ∈ Pi(C,B); A<=C⟧ ⟹ restrict(f,A) ∈ Pi(A,B)
private opaque symbol restrict_type2_h (f C : τ ι) (B : τ ι → τ ι) (A : τ ι) :
  π (f ∈ Pi C B) → π (A ⊆ C) → π (restrict f A ∈ Pi A B) ≔
begin
  assume f C B A hf hAC;
  have hfunc : π (function f) { refine Pi_function f C B hf };
  have hdom : π (domain f = C) { refine domain_of_fun f C B hf };
  refine ∧ₑ₂ (Pi_iff (restrict f A) A B) _;
  refine ∧ᵢ (function_restrictI f A hfunc) (∧ᵢ _ _)
  { assume p hp;
    have hpf : π (p ∈ f) { refine restrictD1 p f A hp };
    have hpx : π (Bex A (λ x, `∃ (y : τ ι), p = Pair x y))
      { refine ∧ₑ₂ (restrictE p f A hp) };
    refine ∃ₑ hpx _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hpeq;
    have hxy : π (Pair x y ∈ f) { refine ind_eq (eq_sym hpeq) (λ w, w ∈ f) hpf };
    rewrite hpeq;
    refine SigmaI x y A B (∧ₑ₁ hx) (range_type x y f C B hxy hf) }
  { assume x hx;
    have hxd : π (x ∈ domain f) { refine ind_eq hdom (λ w, x ∈ w) (hAC x hx) };
    refine domainI x (fapply f x) (restrict f A)
      (restrictI x (fapply f x) f A (function_apply_Pair f x hfunc hxd) hx) }
end;

// func.thy fun_extend: ⟦f ∈ A->B; c∉A⟧ ⟹ cons(⟨c,b⟩,f) ∈ cons(c,A) -> cons(b,B)
private opaque symbol fun_extend_h (f A B c b : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (c ∉ A) →
  π (cons (Pair c b) f ∈ Pi (cons c A) (λ _, cons b B)) ≔
begin
  assume f A B c b hf hc;
  have hfunc : π (function f) { refine Pi_function f A (λ _, B) hf };
  refine ∧ₑ₂ (Pi_iff (cons (Pair c b) f) (cons c A) (λ _, cons b B)) _;
  refine ∧ᵢ _ (∧ᵢ _ _)
  { rewrite function_def;
    assume x y h1 y' h2;
    refine ∨ₑ (∧ₑ₁ (cons_iff (Pair x y) (Pair c b) f) h1) _ _
    { assume e1;
      refine ∨ₑ (∧ₑ₁ (cons_iff (Pair x y') (Pair c b) f) h2) _ _
      { assume e2;
        refine eq_trans (Pair_inject2 x y c b e1) (eq_sym (Pair_inject2 x y' c b e2)) }
      { assume h2f;
        have hxc : π (x = c) { refine Pair_inject1 x y c b e1 };
        have hxA : π (x ∈ A) { refine domain_type x y' f A (λ _, B) h2f hf };
        refine ⊥ₑ (hc (ind_eq (eq_sym hxc) (λ w, w ∈ A) hxA)) } }
    { assume h1f;
      refine ∨ₑ (∧ₑ₁ (cons_iff (Pair x y') (Pair c b) f) h2) _ _
      { assume e2;
        have hxc : π (x = c) { refine Pair_inject1 x y' c b e2 };
        have hxA : π (x ∈ A) { refine domain_type x y f A (λ _, B) h1f hf };
        refine ⊥ₑ (hc (ind_eq (eq_sym hxc) (λ w, w ∈ A) hxA)) }
      { assume h2f; refine functionD f hfunc x y y' h1f h2f } } }
  { assume p hp;
    refine ∨ₑ (∧ₑ₁ (cons_iff p (Pair c b) f) hp) _ _
    { assume e; rewrite e;
      refine SigmaI c b (cons c A) (λ _, cons b B) (consI1 c A) (consI1 b B) }
    { assume hpf;
      have hpS : π (p ∈ Sigma A (λ _, B)) { refine Pi_subset_Sigma f A (λ _, B) hf p hpf };
      refine ∃ₑ (SigmaD p A (λ _, B) hpS) _; assume x hx;
      refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
      rewrite (∧ₑ₂ hy);
      refine SigmaI x y (cons c A) (λ _, cons b B)
        (consI2 x c A (∧ₑ₁ hx)) (consI2 y b B (∧ₑ₁ hy)) } }
  { assume x hx;
    refine ∨ₑ (∧ₑ₁ (cons_iff x c A) hx) _ _
    { assume e; rewrite e;
      refine domainI c b (cons (Pair c b) f) (consI1 (Pair c b) f) }
    { assume hxA;
      refine domainI x (fapply f x) (cons (Pair c b) f)
        (consI2 (Pair x (fapply f x)) (Pair c b) f (Pi_apply_Pair f x A (λ _, B) hf hxA)) } }
end;

// ===========================================================================
// Surjective Function Space
// ===========================================================================

opaque symbol surj_is_fun (f A B : τ ι) :
  π (f ∈ surj A B) → π (f ∈ Pi A (λ _, B)) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Collect (Pi A (λ _, B))
                  (λ g, Ball B (λ y, Bex A (λ x, fapply g x = y))))
    { refine ind_eq (eq_sym (surj_def A B)) (λ w, f ∈ w) hf };
  refine CollectD1 f (Pi A (λ _, B))
    (λ g, Ball B (λ y, Bex A (λ x, fapply g x = y))) hf'
end;

// Port helper: the surjectivity half of surj_def
opaque symbol surj_memD (f A B : τ ι) :
  π (f ∈ surj A B) →
  π (Ball B (λ y, Bex A (λ x, fapply f x = y))) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Collect (Pi A (λ _, B))
                  (λ g, Ball B (λ y, Bex A (λ x, fapply g x = y))))
    { refine ind_eq (eq_sym (surj_def A B)) (λ w, f ∈ w) hf };
  refine CollectD2 f (Pi A (λ _, B))
    (λ g, Ball B (λ y, Bex A (λ x, fapply g x = y))) hf'
end;

opaque symbol fun_is_surj (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (f ∈ surj A (range f)) ≔
begin
  assume f A B hf;
  have hfun : π (function f) { refine Pi_function f A B hf };
  have hsub : π (f ⊆ Sigma A B) { refine Pi_subset_Sigma f A B hf };
  have hdomsub : π (A ⊆ domain f)
    { refine ∧ₑ₂ (∧ₑ₂ (∧ₑ₁ (Pi_iff f A B) hf)) };
  rewrite surj_def;
  refine CollectI f (Pi A (λ _, range f))
    (λ g, Ball (range f) (λ y, Bex A (λ x, fapply g x = y))) _ _
  { // f ∈ Pi(A, λ_. range f): every pair of f lands in A × range(f)
    refine ∧ₑ₂ (Pi_iff f A (λ _, range f)) _;
    refine ∧ᵢ hfun (∧ᵢ _ hdomsub);
    assume p hp;
    have hpS : π (p ∈ Sigma A B) { refine hsub p hp };
    have hbex : π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y)))
      { refine SigmaD p A B hpS };
    refine ∃ₑ hbex _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
    have hPxy : π (Pair x y ∈ f) { refine ind_eq (eq_sym hpeq) (λ w, w ∈ f) hp };
    refine ind_eq hpeq (λ w, w ∈ Sigma A (λ _, range f))
      (SigmaI x y A (λ _, range f) (∧ₑ₁ hx) (rangeI x y f hPxy)) }
  { // every y ∈ range f is hit: rangeE_ex gives the preimage
    assume y hyr;
    refine ∃ₑ (rangeE_ex y f hyr) _; assume a ha;
    have haS : π (Pair a y ∈ Sigma A B) { refine hsub (Pair a y) ha };
    have haA : π (a ∈ A)
      { refine ind_eq (eq_sym (fst_conv a y)) (λ w, w ∈ A)
          (fst_type (Pair a y) A B haS) };
    refine ∃ᵢ a (∧ᵢ haA (function_apply_equality a y f ha hfun)) }
end;

opaque symbol surj_range (f A B : τ ι) :
  π (f ∈ surj A B) → π (range f = B) ≔
begin
  assume f A B hf;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine surj_is_fun f A B hf };
  have hmem : π (Ball B (λ y, Bex A (λ x, fapply f x = y))) { refine surj_memD f A B hf };
  have hsub : π (f ⊆ Sigma A (λ _, B))
    { refine Pi_subset_Sigma f A (λ _, B) hfun };
  refine subset_antisym (range f) B _ _
  { // range f ⊆ B
    assume y hy;
    refine ∃ₑ (rangeE_ex y f hy) _; assume a hay;
    have hSig : π (Pair a y ∈ Sigma A (λ _, B))
      { refine subsetD f (Sigma A (λ _, B)) (Pair a y) hsub hay };
    refine ind_eq (eq_sym (snd_conv a y)) (λ w, w ∈ B) (snd_type (Pair a y) A (λ _, B) hSig) }
  { // B ⊆ range f
    assume y hy;
    refine ∃ₑ (hmem y hy) _; assume x hx;
    have hfxy : π (fapply f x = y) { refine ∧ₑ₂ hx };
    have hpair : π (Pair x (fapply f x) ∈ f)
      { refine Pi_apply_Pair f x A (λ _, B) hfun (∧ₑ₁ hx) };
    refine rangeI x y f (ind_eq (eq_sym hfxy) (λ w, Pair x w ∈ f) hpair) }
end;

// A function with a right inverse is a surjection
opaque symbol f_imp_surjective (f A B : τ ι) (d : τ ι → τ ι) :
  π (f ∈ Pi A (λ _, B)) →
  (Π (y : τ ι), π (y ∈ B) → π (d y ∈ A)) →
  (Π (y : τ ι), π (y ∈ B) → π (fapply f (d y) = y)) →
  π (f ∈ surj A B) ≔
begin
  assume f A B d hfun hd hfd;
  rewrite surj_def;
  refine CollectI f (Pi A (λ _, B))
    (λ g, Ball B (λ y, Bex A (λ x, fapply g x = y))) hfun _;
  assume y hyB;
  refine ∃ᵢ (d y) _;
  apply ∧ᵢ
  { refine hd y hyB }
  { refine hfd y hyB }
end;

opaque symbol lam_surjective (A B : τ ι) (c d : τ ι → τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (c x ∈ B)) →
  (Π (y : τ ι), π (y ∈ B) → π (d y ∈ A)) →
  (Π (y : τ ι), π (y ∈ B) → π (c (d y) = y)) →
  π (Lambda A c ∈ surj A B) ≔
begin
  assume A B c d hc hd hcd;
  refine f_imp_surjective (Lambda A c) A B d _ _ _
  { // Lambda(A,c) ∈ A→B
    refine lam_type A c (λ _, B) hc }
  { // ∀y∈B. d(y) ∈ A
    assume y hyB; refine hd y hyB }
  { // ∀y∈B. fapply(Lambda(A,c), d(y)) = y
    assume y hyB;
    have hdA : π (d y ∈ A) { refine hd y hyB };
    have hbeta : π (fapply (Lambda A c) (d y) = c (d y))
      { refine beta A c (d y) hdA };
    rewrite hbeta;
    refine hcd y hyB }
end;

// Cantor's theorem revisited
opaque symbol cantor_surj (f A : τ ι) : π (f ∉ surj A (Pow A)) ≔
begin
  assume f A hf;
  refine ∃ₑ (cantor A (λ x, fapply f x)) _; assume S hS;
  refine ∃ₑ (surj_memD f A (Pow A) hf S (∧ₑ₁ hS)) _; assume x hx;
  refine ∧ₑ₂ hS x (∧ₑ₁ hx) (∧ₑ₂ hx)
end;

// ===========================================================================
// Injective Function Space
// ===========================================================================

opaque symbol inj_is_fun (f A B : τ ι) :
  π (f ∈ inj A B) → π (f ∈ Pi A (λ _, B)) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Collect (Pi A (λ _, B))
                  (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x))))
    { refine ind_eq (eq_sym (inj_def A B)) (λ w, f ∈ w) hf };
  refine CollectD1 f (Pi A (λ _, B))
    (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x))) hf'
end;

// Port helper: the injectivity half of inj_def
opaque symbol inj_memD (f A B : τ ι) :
  π (f ∈ inj A B) →
  π (Ball A (λ w, Ball A (λ x, fapply f w = fapply f x ⇒ w = x))) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Collect (Pi A (λ _, B))
                  (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x))))
    { refine ind_eq (eq_sym (inj_def A B)) (λ w, f ∈ w) hf };
  refine CollectD2 f (Pi A (λ _, B))
    (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x))) hf'
end;

opaque symbol inj_apply_equality (f A B : τ ι) (a b : τ ι) :
  π (f ∈ inj A B) → π (fapply f a = fapply f b) →
  π (a ∈ A) → π (b ∈ A) → π (a = b) ≔
begin
  assume f A B a b hinj heq haA hbA;
  have hcond : π (Ball A (λ w, Ball A (λ x, fapply f w = fapply f x ⇒ w = x)))
    { refine inj_memD f A B hinj };
  refine hcond a haA b hbA heq
end;

// Good for dealing with sets of pairs, but a bit ugly in use [used in AC]
opaque symbol inj_equality (a b f c A B : τ ι) :
  π (Pair a b ∈ f) → π (Pair c b ∈ f) → π (f ∈ inj A B) → π (a = c) ≔
begin
  assume a b f c A B hab hcb hinj;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  refine inj_apply_equality f A B a c hinj _
    (domain_type a b f A (λ _, B) hab hfun) (domain_type c b f A (λ _, B) hcb hfun);
  rewrite (apply_equality a b f A (λ _, B) hab hfun);
  rewrite (apply_equality c b f A (λ _, B) hcb hfun);
  reflexivity
end;

// A function with a left inverse is an injection
opaque symbol f_imp_injective (f A B : τ ι) (d : τ ι → τ ι) :
  π (f ∈ Pi A (λ _, B)) →
  π (Ball A (λ x, d (fapply f x) = x)) →
  π (f ∈ inj A B) ≔
begin
  assume f A B d hfun hd;
  rewrite inj_def;
  refine CollectI f (Pi A (λ _, B))
    (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x))) hfun _;
  assume w hwA x hxA heq;
  // d(f`w) = w and d(f`x) = x
  have hdw : π (d (fapply f w) = w) { refine hd w hwA };
  have hdx : π (d (fapply f x) = x) { refine hd x hxA };
  // f`w = f`x, so d(f`w) = d(f`x), so w = x
  rewrite left hdw;
  rewrite heq;
  apply hdx
end;

opaque symbol lam_injective (A B : τ ι) (c d : τ ι → τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (c x ∈ B)) →
  (Π (x : τ ι), π (x ∈ A) → π (d (c x) = x)) →
  π (Lambda A c ∈ inj A B) ≔
begin
  assume A B c d hc hdc;
  refine f_imp_injective (Lambda A c) A B d _ _
  { refine lam_type A c (λ _, B) hc }
  { assume x hxA;
    have hbeta : π (fapply (Lambda A c) x = c x)
      { refine beta A c x hxA };
    rewrite hbeta;
    refine hdc x hxA }
end;

// ===========================================================================
// Bijections
// ===========================================================================

opaque symbol bij_is_inj (f A B : τ ι) :
  π (f ∈ bij A B) → π (f ∈ inj A B) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Int (inj A B) (surj A B))
    { refine ind_eq (eq_sym (bij_def A B)) (λ w, f ∈ w) hf };
  refine IntD1 f (inj A B) (surj A B) hf'
end;

opaque symbol bij_is_surj (f A B : τ ι) :
  π (f ∈ bij A B) → π (f ∈ surj A B) ≔
begin
  assume f A B hf;
  have hf' : π (f ∈ Int (inj A B) (surj A B))
    { refine ind_eq (eq_sym (bij_def A B)) (λ w, f ∈ w) hf };
  refine IntD2 f (inj A B) (surj A B) hf'
end;

opaque symbol bij_is_fun (f A B : τ ι) :
  π (f ∈ bij A B) → π (f ∈ Pi A (λ _, B)) ≔
begin
  assume f A B hf;
  have hinj : π (f ∈ inj A B) { refine bij_is_inj f A B hf };
  refine inj_is_fun f A B hinj
end;

opaque symbol lam_bijective (A B : τ ι) (c d : τ ι → τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (c x ∈ B)) →
  (Π (y : τ ι), π (y ∈ B) → π (d y ∈ A)) →
  (Π (x : τ ι), π (x ∈ A) → π (d (c x) = x)) →
  (Π (y : τ ι), π (y ∈ B) → π (c (d y) = y)) →
  π (Lambda A c ∈ bij A B) ≔
begin
  assume A B c d hcB hdA hdc hcd;
  rewrite bij_def;
  refine IntI (Lambda A c) (inj A B) (surj A B) _ _
  { refine lam_injective A B c d hcB hdc }
  { refine lam_surjective A B c d hcB hdA hcd }
end;

opaque symbol RepFun_bijective (x : τ ι) (f : τ ι → τ ι) :
  π (Ball x (λ y, Ex1 (λ y', f y' = f y))) →
  π (Lambda (RepFun x f) (λ z, The (λ y, f y = z)) ∈ bij (RepFun x f) x) ≔
begin
  assume x f h;
  // for y0 ∈ x, THE y. f(y) = f(y0) is y0 itself
  have hthe : Π (y0 : τ ι), π (y0 ∈ x) → π (The (λ y, f y = f y0) = y0)
    { assume y0 hy0;
      refine ∃ₑ (h y0 hy0) _; assume u hu;
      refine the_equality (λ y, f y = f y0) y0 (eq_refl (f y0)) _;
      assume w hw;
      refine eq_trans (∧ₑ₂ hu w hw) (eq_sym (∧ₑ₂ hu y0 (eq_refl (f y0)))) };
  refine lam_bijective (RepFun x f) x (λ z, The (λ y, f y = z)) f _ _ _ _
  { assume z hz;
    refine RepFunE z x f (The (λ y, f y = z) ∈ x) hz _;
    assume y0 hy0 hzeq;
    refine ind_eq hzeq (λ w, The (λ y, f y = w) ∈ x)
      (ind_eq (hthe y0 hy0) (λ w, w ∈ x) hy0) }
  { assume y hy; refine RepFunI y x f hy }
  { assume z hz;
    refine RepFunE z x f (f (The (λ y, f y = z)) = z) hz _;
    assume y0 hy0 hzeq;
    refine ind_eq hzeq (λ w, f (The (λ y, f y = w)) = w)
      (ind_eq (hthe y0 hy0) (λ w, f w = f y0) (eq_refl (f y0))) }
  { assume y hy; refine hthe y hy }
end;

// ===========================================================================
// Identity Function
// ===========================================================================

opaque symbol idI (a A : τ ι) : π (a ∈ A) → π (Pair a a ∈ id_fun A) ≔
begin
  assume a A ha;
  rewrite id_fun_def;
  refine LambdaI a A (λ x, x) ha
end;

opaque symbol idE (p A : τ ι) (P : Prop) :
  π (p ∈ id_fun A) → (Π (x : τ ι), π (x ∈ A) → π (p = Pair x x) → π P) → π P ≔
begin
  assume p A P hp hP;
  have h1 : π (p ∈ RepFun A (λ x, Pair x x))
    { refine ind_eq (eq_sym (Lambda_def A (λ x, x))) (λ w, p ∈ w)
        (ind_eq (eq_sym (id_fun_def A)) (λ w, p ∈ w) hp) };
  refine RepFunE p A (λ x, Pair x x) P h1 hP
end;

opaque symbol id_type (A : τ ι) : π (id_fun A ∈ Pi A (λ _, A)) ≔
begin
  assume A;
  rewrite id_fun_def;
  refine lam_type A (λ x, x) (λ _, A) _;
  assume x hx; refine hx
end;

opaque symbol id_conv (A x : τ ι) :
  π (x ∈ A) → π (fapply (id_fun A) x = x) ≔
begin
  assume A x hx;
  rewrite id_fun_def;
  refine beta A (λ z, z) x hx
end;

opaque symbol id_mono (A B : τ ι) : π (A ⊆ B) → π (id_fun A ⊆ id_fun B) ≔
begin
  assume A B hAB p hp;
  refine idE p A (p ∈ id_fun B) hp _;
  assume x hx hpeq;
  rewrite hpeq;
  refine idI x B (hAB x hx)
end;

opaque symbol id_subset_inj (A B : τ ι) : π (A ⊆ B) → π (id_fun A ∈ inj A B) ≔
begin
  assume A B hAB;
  refine f_imp_injective (id_fun A) A B (λ y, y)
    (fun_weaken_type (id_fun A) A A B (id_type A) hAB) _;
  assume x hx; refine id_conv A x hx
end;

// lemmas id_inj = subset_refl [THEN id_subset_inj]
opaque symbol id_inj (A : τ ι) : π (id_fun A ∈ inj A A) ≔
begin
  assume A; refine id_subset_inj A A (subset_refl A)
end;

opaque symbol id_surj (A : τ ι) : π (id_fun A ∈ surj A A) ≔
begin
  assume A;
  refine f_imp_surjective (id_fun A) A A (λ y, y) (id_type A) _ _
  { assume y hy; refine hy }
  { assume y hy; refine id_conv A y hy }
end;

opaque symbol id_bij (A : τ ι) : π (id_fun A ∈ bij A A) ≔
begin
  assume A;
  rewrite bij_def;
  refine IntI (id_fun A) (inj A A) (surj A A) (id_inj A) (id_surj A)
end;

opaque symbol subset_iff_id (A B : τ ι) :
  π (A ⊆ B ⇔ id_fun A ∈ Pi A (λ _, B)) ≔
begin
  assume A B;
  apply ∧ᵢ
  { assume hAB; refine fun_weaken_type (id_fun A) A A B (id_type A) hAB }
  { assume hid x hx;
    refine ind_eq (eq_sym (id_conv A x hx)) (λ w, w ∈ B)
      (fapply_type (id_fun A) x A (λ _, B) hid hx) }
end;

// id as the identity relation
opaque symbol id_iff (x y A : τ ι) :
  π (Pair x y ∈ id_fun A ⇔ (x = y ∧ y ∈ A)) ≔
begin
  assume x y A;
  apply ∧ᵢ
  { assume h;
    refine idE (Pair x y) A (x = y ∧ y ∈ A) h _;
    assume z hz heq;
    have hxz : π (x = z) { refine Pair_inject1 x y z z heq };
    have hyz : π (y = z) { refine Pair_inject2 x y z z heq };
    refine ∧ᵢ (eq_trans hxz (eq_sym hyz)) _;
    rewrite hyz; refine hz }
  { assume h;
    rewrite (∧ₑ₁ h);
    refine idI y A (∧ₑ₂ h) }
end;

// ===========================================================================
// Converse of a Function
// ===========================================================================

// Port helper: the converse of an injection is a function (core of
// inj_converse_fun).
opaque symbol inj_converse_function (f A B : τ ι) :
  π (f ∈ inj A B) → π (function (converse f)) ≔
begin
  assume f A B hinj;
  rewrite function_def;
  assume y w hw wp hwp;
  have hfPi : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hwf : π (Pair w y ∈ f) { refine converseD y w f hw };
  have hwpf : π (Pair wp y ∈ f) { refine converseD y wp f hwp };
  refine inj_equality w y f wp A B hwf hwpf hinj
end;

opaque symbol inj_converse_fun (f A B : τ ι) :
  π (f ∈ inj A B) → π (converse f ∈ Pi (range f) (λ _, A)) ≔
begin
  assume f A B hinj;
  have hfPi : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  rewrite Pi_def;
  refine CollectI (converse f) (Pow (Sigma (range f) (λ _, A)))
    (λ g, range f ⊆ domain g ∧ function g) _ _
  { refine PowI (converse f) (Sigma (range f) (λ _, A)) _;
    assume z hz;
    refine ∃ₑ (converseE_ex z f hz) _; assume x hx;
    refine ∃ₑ hx _; assume y hy;
    have hyx : π (Pair y x ∈ f) { refine ∧ₑ₂ hy };
    have hxr : π (x ∈ range f) { refine rangeI y x f hyx };
    have hyA : π (y ∈ A) { refine domain_type y x f A (λ _, B) hyx hfPi };
    refine ind_eq (∧ₑ₁ hy) (λ w, w ∈ Sigma (range f) (λ _, A))
      (SigmaI x y (range f) (λ _, A) hxr hyA) }
  { apply ∧ᵢ
    { assume b hb;
      refine ∃ₑ (rangeE_ex b f hb) _; assume x hx;
      refine domainI b x (converse f) (converseI x b f hx) }
    { refine inj_converse_function f A B hinj } }
end;

// The premises are equivalent to saying that f is injective...
opaque symbol left_inverse_lemma (f A B C a : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (converse f ∈ Pi C (λ _, A)) → π (a ∈ A) →
  π (fapply (converse f) (fapply f a) = a) ≔
begin
  assume f A B C a hf hc ha;
  refine apply_equality (fapply f a) a (converse f) C (λ _, A)
    (converseI a (fapply f a) f (Pi_apply_Pair f a A (λ _, B) hf ha)) hc
end;

opaque symbol left_inverse (f A B a : τ ι) :
  π (f ∈ inj A B) → π (a ∈ A) → π (fapply (converse f) (fapply f a) = a) ≔
begin
  assume f A B a hinj ha;
  have hfPi : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hPa : π (Pair a (fapply f a) ∈ f)
    { refine Pi_apply_Pair f a A (λ _, B) hfPi ha };
  refine function_apply_equality (fapply f a) a (converse f)
    (converseI a (fapply f a) f hPa) (inj_converse_function f A B hinj)
end;

opaque symbol left_inverse_eq (f A B x y : τ ι) :
  π (f ∈ inj A B) → π (fapply f x = y) → π (x ∈ A) →
  π (fapply (converse f) y = x) ≔
begin
  assume f A B x y hinj hfx hx;
  rewrite left hfx;
  refine left_inverse f A B x hinj hx
end;

// lemmas left_inverse_bij = bij_is_inj [THEN left_inverse]
opaque symbol left_inverse_bij (f A B a : τ ι) :
  π (f ∈ bij A B) → π (a ∈ A) → π (fapply (converse f) (fapply f a) = a) ≔
begin
  assume f A B a hbij ha;
  refine left_inverse f A B a (bij_is_inj f A B hbij) ha
end;

opaque symbol right_inverse_lemma (f A B C b : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (converse f ∈ Pi C (λ _, A)) → π (b ∈ C) →
  π (fapply f (fapply (converse f) b) = b) ≔
begin
  assume f A B C b hf hc hb;
  refine apply_equality (fapply (converse f) b) b f A (λ _, B)
    (converseD b (fapply (converse f) b) f
      (Pi_apply_Pair (converse f) b C (λ _, A) hc hb)) hf
end;

// Should the premises be f ∈ surj(A,B), b ∈ B for symmetry with left_inverse?
// No: they would not imply that converse(f) was a function!
opaque symbol right_inverse (f A B b : τ ι) :
  π (f ∈ inj A B) → π (b ∈ range f) → π (fapply f (fapply (converse f) b) = b) ≔
begin
  assume f A B b hinj hb;
  refine right_inverse_lemma f A B (range f) b (inj_is_fun f A B hinj)
    (inj_converse_fun f A B hinj) hb
end;

opaque symbol right_inverse_bij (f A B b : τ ι) :
  π (f ∈ bij A B) → π (b ∈ B) → π (fapply f (fapply (converse f) b) = b) ≔
begin
  assume f A B b hbij hb;
  have hrange : π (range f = B)
    { refine surj_range f A B (bij_is_surj f A B hbij) };
  refine right_inverse f A B b (bij_is_inj f A B hbij)
    (ind_eq hrange (λ w, b ∈ w) hb)
end;

// ===========================================================================
// Converses of Injections, Surjections, Bijections
// ===========================================================================

opaque symbol inj_converse_inj (f A B : τ ι) :
  π (f ∈ inj A B) → π (converse f ∈ inj (range f) A) ≔
begin
  assume f A B hinj;
  refine f_imp_injective (converse f) (range f) A (λ y, fapply f y)
    (inj_converse_fun f A B hinj) _;
  assume b hb;
  refine right_inverse f A B b hinj hb
end;

opaque symbol inj_converse_surj (f A B : τ ι) :
  π (f ∈ inj A B) → π (converse f ∈ surj (range f) A) ≔
begin
  assume f A B hinj;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  refine f_imp_surjective (converse f) (range f) A (λ a, fapply f a)
    (inj_converse_fun f A B hinj) _ _
  { assume a ha;
    refine rangeI a (fapply f a) f (Pi_apply_Pair f a A (λ _, B) hfun ha) }
  { assume a ha; refine left_inverse f A B a hinj ha }
end;

// Adding this as an intro! rule seems to cause looping
opaque symbol bij_converse_bij (f A B : τ ι) :
  π (f ∈ bij A B) → π (converse f ∈ bij B A) ≔
begin
  assume f A B hbij;
  have hinj : π (f ∈ inj A B) { refine bij_is_inj f A B hbij };
  have hrange : π (range f = B)
    { refine surj_range f A B (bij_is_surj f A B hbij) };
  rewrite bij_def;
  refine IntI (converse f) (inj B A) (surj B A) _ _
  { refine ind_eq (eq_sym hrange) (λ w, converse f ∈ inj w A)
      (inj_converse_inj f A B hinj) }
  { refine ind_eq (eq_sym hrange) (λ w, converse f ∈ surj w A)
      (inj_converse_surj f A B hinj) }
end;

// Port helper: bij_converse_bij + apply_type, packaged for downstream use
opaque symbol converse_bij_apply_type (f A B b : τ ι) :
  π (f ∈ bij A B) → π (b ∈ B) → π (fapply (converse f) b ∈ A) ≔
begin
  assume f A B b hbij hb;
  have hcb : π (converse f ∈ bij B A) { refine bij_converse_bij f A B hbij };
  refine fapply_type (converse f) b B (λ _, A)
    (inj_is_fun (converse f) B A (bij_is_inj (converse f) B A hcb)) hb
end;

// Port helper: f ∈ bij(A,B) → ∃g∈B→A. ∀a∈A. g`(f`a)=a ∧ f`(g`(f`a))=f`a
// Witness: converse(f), via left_inverse.
opaque symbol bij_inverse_exists (f A B : τ ι) :
  π (f ∈ bij A B) →
  π (Bex (Pi B (λ _, A)) (λ g,
    Ball A (λ a, fapply g (fapply f a) = a ∧ fapply f (fapply g (fapply f a)) = fapply f a))) ≔
begin
  assume f A B hf;
  have hinj : π (f ∈ inj A B) { refine bij_is_inj f A B hf };
  have hconvPi : π (converse f ∈ Pi B (λ _, A))
    { refine bij_is_fun (converse f) B A (bij_converse_bij f A B hf) };
  refine ∃ᵢ (converse f) (∧ᵢ hconvPi _);
  assume a ha;
  have hli : π (fapply (converse f) (fapply f a) = a)
    { refine left_inverse f A B a hinj ha };
  apply ∧ᵢ hli _;
  rewrite hli;
  reflexivity
end;

// ===========================================================================
// Composition of Two Relations
// ===========================================================================

// The inductive definition package could derive these theorems for r O s

opaque symbol compI (a b s c r : τ ι) :
  π (Pair a b ∈ s) → π (Pair b c ∈ r) → π (Pair a c ∈ rcomp r s) ≔
begin
  assume a b s c r hs hr;
  rewrite rcomp_def;
  refine CollectI (Pair a c) (cart_prod (domain s) (range r))
    (λ xz, `∃ (x : τ ι), `∃ (y : τ ι), `∃ (z : τ ι),
       xz = Pair x z ∧ Pair x y ∈ s ∧ Pair y z ∈ r) _ _
  { refine SigmaI a c (domain s) (λ _, range r) (domainI a b s hs) (rangeI b c r hr) }
  { refine ∃ᵢ a (∃ᵢ b (∃ᵢ c (∧ᵢ (eq_refl (Pair a c)) (∧ᵢ hs hr)))) }
end;

opaque symbol compE (xz r s : τ ι) (P : Prop) :
  π (xz ∈ rcomp r s) →
  (Π (x y z : τ ι), π (xz = Pair x z) → π (Pair x y ∈ s) → π (Pair y z ∈ r) → π P) →
  π P ≔
begin
  assume xz r s P h hP;
  have h' : π (xz ∈ Collect (cart_prod (domain s) (range r))
      (λ w, `∃ (x : τ ι), `∃ (y : τ ι), `∃ (z : τ ι),
         w = Pair x z ∧ Pair x y ∈ s ∧ Pair y z ∈ r))
    { refine ind_eq (eq_sym (rcomp_def r s)) (λ w, xz ∈ w) h };
  have hex : π (`∃ (x : τ ι), `∃ (y : τ ι), `∃ (z : τ ι),
         xz = Pair x z ∧ Pair x y ∈ s ∧ Pair y z ∈ r)
    { refine CollectD2 xz (cart_prod (domain s) (range r))
        (λ w, `∃ (x : τ ι), `∃ (y : τ ι), `∃ (z : τ ι),
           w = Pair x z ∧ Pair x y ∈ s ∧ Pair y z ∈ r) h' };
  refine ∃ₑ hex _; assume x hx;
  refine ∃ₑ hx _; assume y hy;
  refine ∃ₑ hy _; assume z hz;
  refine hP x y z (∧ₑ₁ hz) (∧ₑ₁ (∧ₑ₂ hz)) (∧ₑ₂ (∧ₑ₂ hz))
end;

opaque symbol compEpair (a c r s : τ ι) (P : Prop) :
  π (Pair a c ∈ rcomp r s) →
  (Π (y : τ ι), π (Pair a y ∈ s) → π (Pair y c ∈ r) → π P) → π P ≔
begin
  assume a c r s P h hP;
  refine compE (Pair a c) r s P h _;
  assume x y z heq hxy hyz;
  have hax : π (a = x) { refine Pair_inject1 a c x z heq };
  have hcz : π (c = z) { refine Pair_inject2 a c x z heq };
  refine hP y _ _
  { rewrite hax; refine hxy }
  { rewrite hcz; refine hyz }
end;

opaque symbol converse_comp (R S : τ ι) :
  π (converse (rcomp R S) = rcomp (converse S) (converse R)) ≔
begin
  assume R S;
  refine equality_iffI (converse (rcomp R S)) (rcomp (converse S) (converse R)) _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine ∃ₑ (converseE_ex p (rcomp R S) hp) _; assume x hx;
    refine ∃ₑ hx _; assume y hy;
    refine compEpair y x R S (p ∈ rcomp (converse S) (converse R)) (∧ₑ₂ hy) _;
    assume w hyw hwx;
    rewrite (∧ₑ₁ hy);
    refine compI x w (converse R) y (converse S)
      (converseI w x R hwx) (converseI y w S hyw) }
  { assume hp;
    refine compE p (converse S) (converse R) (p ∈ converse (rcomp R S)) hp _;
    assume x y z hpeq hxy hyz;
    rewrite hpeq;
    refine converseI z x (rcomp R S)
      (compI z y S x R (converseD y z S hyz) (converseD x y R hxy)) }
end;

// ===========================================================================
// Domain and Range -- see Suppes, Section 3.1
// ===========================================================================

// Boyer et al., Set Theory in First-Order Logic, JAR 2 (1986), 287-327
opaque symbol range_comp (r s : τ ι) : π (range (rcomp r s) ⊆ range r) ≔
begin
  assume r s b hb;
  refine ∃ₑ (rangeE_ex b (rcomp r s) hb) _; assume a ha;
  refine compEpair a b r s (b ∈ range r) ha _;
  assume y hay hyb;
  refine rangeI y b r hyb
end;

opaque symbol range_comp_eq (r s : τ ι) :
  π (domain r ⊆ range s) → π (range (rcomp r s) = range r) ≔
begin
  assume r s hsub;
  refine equalityI (range (rcomp r s)) (range r) (range_comp r s) _;
  assume b hb;
  refine ∃ₑ (rangeE_ex b r hb) _; assume a hab;
  refine ∃ₑ (rangeE_ex a s (hsub a (domainI a b r hab))) _; assume x hxa;
  refine rangeI x b (rcomp r s) (compI x a s b r hxa hab)
end;

opaque symbol domain_comp (r s : τ ι) : π (domain (rcomp r s) ⊆ domain s) ≔
begin
  assume r s a ha;
  refine ∃ₑ (domainE_ex a (rcomp r s) ha) _; assume c hc;
  refine compEpair a c r s (a ∈ domain s) hc _;
  assume y hay hyc;
  refine domainI a y s hay
end;

opaque symbol domain_comp_eq (s r : τ ι) :
  π (range s ⊆ domain r) → π (domain (rcomp r s) = domain s) ≔
begin
  assume s r hsub;
  refine equalityI (domain (rcomp r s)) (domain s) (domain_comp r s) _;
  assume a ha;
  refine ∃ₑ (domainE_ex a s ha) _; assume b hab;
  refine ∃ₑ (domainE_ex b r (hsub b (rangeI a b s hab))) _; assume c hbc;
  refine domainI a c (rcomp r s) (compI a b s c r hab hbc)
end;

opaque symbol image_comp (r s A : τ ι) :
  π (Image (rcomp r s) A = Image r (Image s A)) ≔
begin
  assume r s A;
  refine equality_iffI (Image (rcomp r s) A) (Image r (Image s A)) _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine imageE z (rcomp r s) A (z ∈ Image r (Image s A)) hz _;
    assume x hxz hxA;
    refine compEpair x z r s (z ∈ Image r (Image s A)) hxz _;
    assume y hxy hyz;
    refine imageI y z r (Image s A) hyz (imageI x y s A hxy hxA) }
  { assume hz;
    refine imageE z r (Image s A) (z ∈ Image (rcomp r s) A) hz _;
    assume y hyz hy;
    refine imageE y s A (z ∈ Image (rcomp r s) A) hy _;
    assume x hxy hxA;
    refine imageI x z (rcomp r s) A (compI x y s z r hxy hyz) hxA }
end;

opaque symbol inj_inj_range (f A B : τ ι) :
  π (f ∈ inj A B) → π (f ∈ inj A (range f)) ≔
begin
  assume f A B hinj;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hfr : π (f ∈ Pi A (λ _, range f))
    { refine surj_is_fun f A (range f) (fun_is_surj f A (λ _, B) hfun) };
  rewrite inj_def;
  refine CollectI f (Pi A (λ _, range f))
    (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x)))
    hfr (inj_memD f A B hinj)
end;

opaque symbol inj_bij_range (f A B : τ ι) :
  π (f ∈ inj A B) → π (f ∈ bij A (range f)) ≔
begin
  assume f A B hinj;
  rewrite bij_def;
  refine IntI f (inj A (range f)) (surj A (range f)) (inj_inj_range f A B hinj)
    (fun_is_surj f A (λ _, B) (inj_is_fun f A B hinj))
end;

// ===========================================================================
// Other Results
// ===========================================================================

opaque symbol comp_mono (r r' s s' : τ ι) :
  π (r ⊆ r') → π (s ⊆ s') → π (rcomp r s ⊆ rcomp r' s') ≔
begin
  assume r r' s s' hr hs p hp;
  refine compE p r s (p ∈ rcomp r' s') hp _;
  assume x y z hpeq hxy hyz;
  rewrite hpeq;
  refine compI x y s' z r' (hs (Pair x y) hxy) (hr (Pair y z) hyz)
end;

// Port helper: rcomp(r∩r', s∩s') ⊆ rcomp(r,s) ∩ rcomp(r',s')
opaque symbol rcomp_Int_subset (r r' s s' : τ ι) :
  π (rcomp (Int r r') (Int s s') ⊆ Int (rcomp r s) (rcomp r' s')) ≔
begin
  assume r r' s s' p hp;
  refine compE p (Int r r') (Int s s') (p ∈ Int (rcomp r s) (rcomp r' s')) hp _;
  assume x y z hpeq hxy hyz;
  rewrite hpeq;
  refine IntI (Pair x z) (rcomp r s) (rcomp r' s')
    (compI x y s z r (IntD1 (Pair x y) s s' hxy) (IntD1 (Pair y z) r r' hyz))
    (compI x y s' z r' (IntD2 (Pair x y) s s' hxy) (IntD2 (Pair y z) r r' hyz))
end;

// composition preserves relations
opaque symbol comp_rel (s A B r C : τ ι) :
  π (s ⊆ Sigma A (λ _, B)) → π (r ⊆ Sigma B (λ _, C)) →
  π (rcomp r s ⊆ Sigma A (λ _, C)) ≔
begin
  assume s A B r C hs hr p hp;
  refine compE p r s (p ∈ Sigma A (λ _, C)) hp _;
  assume x y z hpeq hxy hyz;
  rewrite hpeq;
  refine SigmaI x z A (λ _, C)
    (SigmaD1_pair_h x y A (λ _, B) (hs (Pair x y) hxy))
    (SigmaD2_pair_h y z B (λ _, C) (hr (Pair y z) hyz))
end;

// associative law for composition
opaque symbol comp_assoc (r s t : τ ι) :
  π (rcomp (rcomp r s) t = rcomp r (rcomp s t)) ≔
begin
  assume r s t;
  refine equality_iffI (rcomp (rcomp r s) t) (rcomp r (rcomp s t)) _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine compE p (rcomp r s) t (p ∈ rcomp r (rcomp s t)) hp _;
    assume x y z hpeq hxy hyz;
    refine compEpair y z r s (p ∈ rcomp r (rcomp s t)) hyz _;
    assume w hyw hwz;
    rewrite hpeq;
    refine compI x w (rcomp s t) z r (compI x y t w s hxy hyw) hwz }
  { assume hp;
    refine compE p r (rcomp s t) (p ∈ rcomp (rcomp r s) t) hp _;
    assume x y z hpeq hxy hyz;
    refine compEpair x y s t (p ∈ rcomp (rcomp r s) t) hxy _;
    assume w hxw hwy;
    rewrite hpeq;
    refine compI x w t z (rcomp r s) hxw (compI w y s z r hwy hyz) }
end;

// left identity of composition; provable inclusions are
//         id(A) O r ⊆ r
//   and   ⟦r<=A*B; B<=C⟧ ⟹ r ⊆ id(C) O r
opaque symbol left_comp_id (r A B : τ ι) :
  π (r ⊆ Sigma A (λ _, B)) → π (rcomp (id_fun B) r = r) ≔
begin
  assume r A B hr;
  refine equality_iffI (rcomp (id_fun B) r) r _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine compE p (id_fun B) r (p ∈ r) hp _;
    assume x y z hpeq hxy hyz;
    have hyz' : π (y = z ∧ z ∈ B) { refine ∧ₑ₁ (id_iff y z B) hyz };
    rewrite hpeq; rewrite left (∧ₑ₁ hyz'); refine hxy }
  { assume hp;
    have hpS : π (p ∈ Sigma A (λ _, B)) { refine hr p hp };
    refine ∃ₑ (SigmaD p A (λ _, B) hpS) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
    have hxy : π (Pair x y ∈ r) { refine ind_eq (eq_sym hpeq) (λ w, w ∈ r) hp };
    rewrite hpeq;
    refine compI x y r y (id_fun B) hxy (idI y B (∧ₑ₁ hy)) }
end;

// right identity of composition; provable inclusions are
//         r O id(A) ⊆ r
//   and   ⟦r<=A*B; A<=C⟧ ⟹ r ⊆ r O id(C)
opaque symbol right_comp_id (r A B : τ ι) :
  π (r ⊆ Sigma A (λ _, B)) → π (rcomp r (id_fun A) = r) ≔
begin
  assume r A B hr;
  refine equality_iffI (rcomp r (id_fun A)) r _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine compE p r (id_fun A) (p ∈ r) hp _;
    assume x y z hpeq hxy hyz;
    have hxy' : π (x = y ∧ y ∈ A) { refine ∧ₑ₁ (id_iff x y A) hxy };
    rewrite hpeq; rewrite (∧ₑ₁ hxy'); refine hyz }
  { assume hp;
    have hpS : π (p ∈ Sigma A (λ _, B)) { refine hr p hp };
    refine ∃ₑ (SigmaD p A (λ _, B) hpS) _; assume x hx;
    refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
    have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
    have hxy : π (Pair x y ∈ r) { refine ind_eq (eq_sym hpeq) (λ w, w ∈ r) hp };
    rewrite hpeq;
    refine compI x x (id_fun A) y r (idI x A (∧ₑ₁ hx)) hxy }
end;

// ===========================================================================
// Composition Preserves Functions, Injections, and Surjections
// ===========================================================================

opaque symbol comp_function (g f : τ ι) :
  π (function g) → π (function f) → π (function (rcomp f g)) ≔
begin
  assume g f hg hf;
  rewrite function_def;
  assume x y h1 y' h2;
  refine compEpair x y f g (y = y') h1 _;
  assume z1 hxz1 hz1y;
  refine compEpair x y' f g (y = y') h2 _;
  assume z2 hxz2 hz2y;
  have hz : π (z1 = z2) { refine functionD g hg x z1 z2 hxz1 hxz2 };
  refine functionD f hf z1 y y' hz1y _;
  rewrite hz; refine hz2y
end;

// Don't think the premises can be weakened much
opaque symbol comp_fun (f g A B C : τ ι) :
  π (g ∈ Pi A (λ _, B)) → π (f ∈ Pi B (λ _, C)) → π (rcomp f g ∈ Pi A (λ _, C)) ≔
begin
  assume f g A B C hg hf;
  refine ∧ₑ₂ (Pi_iff (rcomp f g) A (λ _, C)) _;
  refine ∧ᵢ (comp_function g f (Pi_function g A (λ _, B) hg) (Pi_function f B (λ _, C) hf))
    (∧ᵢ _ _)
  { assume p hp;
    refine compE p f g (p ∈ Sigma A (λ _, C)) hp _;
    assume x y z hpeq hxy hyz;
    rewrite hpeq;
    refine SigmaI x z A (λ _, C) (domain_type x y g A (λ _, B) hxy hg)
      (range_type y z f B (λ _, C) hyz hf) }
  { assume a ha;
    have hga : π (fapply g a ∈ B) { refine fapply_type g a A (λ _, B) hg ha };
    refine domainI a (fapply f (fapply g a)) (rcomp f g)
      (compI a (fapply g a) g (fapply f (fapply g a)) f
        (Pi_apply_Pair g a A (λ _, B) hg ha)
        (Pi_apply_Pair f (fapply g a) B (λ _, C) hf hga)) }
end;

// Thanks to the new definition of "apply", the premise f ∈ B->C is gone!
opaque symbol comp_fun_apply (g A B a f : τ ι) :
  π (g ∈ Pi A (λ _, B)) → π (a ∈ A) →
  π (fapply (rcomp f g) a = fapply f (fapply g a)) ≔
begin
  assume g A B a f hg ha;
  have himg : π (Image g (singleton a) = singleton (fapply g a))
    { refine image_singleton_fun_h g a (fapply g a) (Pi_function g A (λ _, B) hg)
        (Pi_apply_Pair g a A (λ _, B) hg ha) };
  rewrite (fapply_def (rcomp f g) a);
  rewrite (fapply_def f (fapply g a));
  rewrite image_comp;
  rewrite himg;
  reflexivity
end;

// Port-shaped variant of comp_fun_apply (with the superfluous premise
// f ∈ B->C), kept for existing callers.
opaque symbol comp_fun_apply_Pi (f g A B C a : τ ι) :
  π (g ∈ Pi A (λ _, B)) → π (f ∈ Pi B (λ _, C)) → π (a ∈ A) →
  π (fapply (rcomp f g) a = fapply f (fapply g a)) ≔
begin
  assume f g A B C a hg hf ha;
  refine comp_fun_apply g A B a f hg ha
end;

// Simplifies compositions of lambda-abstractions
opaque symbol comp_lam (A : τ ι) (b : τ ι → τ ι) (B : τ ι) (c : τ ι → τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (b x ∈ B)) →
  π (rcomp (Lambda B c) (Lambda A b) = Lambda A (λ x, c (b x))) ≔
begin
  assume A b B c hb;
  have hbfun : π (Lambda A b ∈ Pi A (λ _, B)) { refine lam_type A b (λ _, B) hb };
  have hcfun : π (Lambda B c ∈ Pi B (λ _, RepFun B c)) { refine lam_funtype_h B c };
  refine fun_extension (rcomp (Lambda B c) (Lambda A b)) (Lambda A (λ x, c (b x))) A
    (λ _, RepFun B c) (λ _, RepFun A (λ x, c (b x)))
    (comp_fun (Lambda B c) (Lambda A b) A B (RepFun B c) hbfun hcfun)
    (lam_funtype_h A (λ x, c (b x))) _;
  assume x hx;
  rewrite (comp_fun_apply (Lambda A b) A B x (Lambda B c) hbfun hx);
  rewrite (beta A b x hx);
  rewrite (beta B c (b x) (hb x hx));
  rewrite (beta A (λ x, c (b x)) x hx);
  reflexivity
end;

opaque symbol comp_inj (f g A B C : τ ι) :
  π (g ∈ inj A B) → π (f ∈ inj B C) → π (rcomp f g ∈ inj A C) ≔
begin
  assume f g A B C hg hf;
  have hgfun : π (g ∈ Pi A (λ _, B)) { refine inj_is_fun g A B hg };
  have hffun : π (f ∈ Pi B (λ _, C)) { refine inj_is_fun f B C hf };
  rewrite inj_def;
  refine CollectI (rcomp f g) (Pi A (λ _, C))
    (λ h, Ball A (λ w, Ball A (λ x, fapply h w = fapply h x ⇒ w = x)))
    (comp_fun f g A B C hgfun hffun) _;
  assume w hwA x hxA heq;
  have cw : π (fapply (rcomp f g) w = fapply f (fapply g w))
    { refine comp_fun_apply g A B w f hgfun hwA };
  have cx : π (fapply (rcomp f g) x = fapply f (fapply g x))
    { refine comp_fun_apply g A B x f hgfun hxA };
  have hfeq : π (fapply f (fapply g w) = fapply f (fapply g x))
    { refine eq_trans (eq_sym cw) (eq_trans heq cx) };
  have hgeq : π (fapply g w = fapply g x)
    { refine inj_apply_equality f B C (fapply g w) (fapply g x) hf hfeq
        (fapply_type g w A (λ _, B) hgfun hwA) (fapply_type g x A (λ _, B) hgfun hxA) };
  refine inj_apply_equality g A B w x hg hgeq hwA hxA
end;

opaque symbol comp_surj (g A B f C : τ ι) :
  π (g ∈ surj A B) → π (f ∈ surj B C) → π (rcomp f g ∈ surj A C) ≔
begin
  assume g A B f C hg hf;
  have hgfun : π (g ∈ Pi A (λ _, B)) { refine surj_is_fun g A B hg };
  have hffun : π (f ∈ Pi B (λ _, C)) { refine surj_is_fun f B C hf };
  rewrite surj_def;
  refine CollectI (rcomp f g) (Pi A (λ _, C))
    (λ h, Ball C (λ y, Bex A (λ x, fapply h x = y))) (comp_fun f g A B C hgfun hffun) _;
  assume c hc;
  refine ∃ₑ (surj_memD f B C hf c hc) _; assume b hb;
  refine ∃ₑ (surj_memD g A B hg b (∧ₑ₁ hb)) _; assume a ha;
  refine ∃ᵢ a (∧ᵢ (∧ₑ₁ ha) _);
  rewrite (comp_fun_apply g A B a f hgfun (∧ₑ₁ ha));
  rewrite (∧ₑ₂ ha);
  refine ∧ₑ₂ hb
end;

opaque symbol comp_bij (f g A B C : τ ι) :
  π (g ∈ bij A B) → π (f ∈ bij B C) → π (rcomp f g ∈ bij A C) ≔
begin
  assume f g A B C hg hf;
  rewrite bij_def;
  refine IntI (rcomp f g) (inj A C) (surj A C)
    (comp_inj f g A B C (bij_is_inj g A B hg) (bij_is_inj f B C hf))
    (comp_surj g A B f C (bij_is_surj g A B hg) (bij_is_surj f B C hf))
end;

// ===========================================================================
// Dual Properties of inj and surj
// ===========================================================================

// Useful for proofs from
//     D Pastre.  Automatic theorem proving in set theory.
//     Artificial Intelligence, 10:1--27, 1978.

opaque symbol comp_mem_injD1 (f g A C B : τ ι) :
  π (rcomp f g ∈ inj A C) → π (g ∈ Pi A (λ _, B)) → π (f ∈ Pi B (λ _, C)) →
  π (g ∈ inj A B) ≔
begin
  assume f g A C B hfg hg hf;
  rewrite inj_def;
  refine CollectI g (Pi A (λ _, B))
    (λ h, Ball A (λ w, Ball A (λ x, fapply h w = fapply h x ⇒ w = x))) hg _;
  assume w hw x hx heq;
  refine inj_apply_equality (rcomp f g) A C w x hfg _ hw hx;
  rewrite (comp_fun_apply g A B w f hg hw);
  rewrite (comp_fun_apply g A B x f hg hx);
  rewrite heq;
  reflexivity
end;

opaque symbol comp_mem_injD2 (f g A C B : τ ι) :
  π (rcomp f g ∈ inj A C) → π (g ∈ surj A B) → π (f ∈ Pi B (λ _, C)) →
  π (f ∈ inj B C) ≔
begin
  assume f g A C B hfg hg hf;
  have hgfun : π (g ∈ Pi A (λ _, B)) { refine surj_is_fun g A B hg };
  rewrite inj_def;
  refine CollectI f (Pi B (λ _, C))
    (λ h, Ball B (λ w, Ball B (λ x, fapply h w = fapply h x ⇒ w = x))) hf _;
  assume w hw x hx heq;
  refine ∃ₑ (surj_memD g A B hg w hw) _; assume a ha;
  refine ∃ₑ (surj_memD g A B hg x hx) _; assume b hb;
  have hab : π (a = b)
    { refine inj_apply_equality (rcomp f g) A C a b hfg _ (∧ₑ₁ ha) (∧ₑ₁ hb);
      rewrite (comp_fun_apply g A B a f hgfun (∧ₑ₁ ha));
      rewrite (comp_fun_apply g A B b f hgfun (∧ₑ₁ hb));
      rewrite (∧ₑ₂ ha); rewrite (∧ₑ₂ hb);
      refine heq };
  rewrite left (∧ₑ₂ ha); rewrite left (∧ₑ₂ hb);
  rewrite hab; reflexivity
end;

opaque symbol comp_mem_surjD1 (f g A C B : τ ι) :
  π (rcomp f g ∈ surj A C) → π (g ∈ Pi A (λ _, B)) → π (f ∈ Pi B (λ _, C)) →
  π (f ∈ surj B C) ≔
begin
  assume f g A C B hfg hg hf;
  rewrite surj_def;
  refine CollectI f (Pi B (λ _, C))
    (λ h, Ball C (λ y, Bex B (λ x, fapply h x = y))) hf _;
  assume c hc;
  refine ∃ₑ (surj_memD (rcomp f g) A C hfg c hc) _; assume a ha;
  refine ∃ᵢ (fapply g a) (∧ᵢ (fapply_type g a A (λ _, B) hg (∧ₑ₁ ha)) _);
  rewrite left (comp_fun_apply g A B a f hg (∧ₑ₁ ha));
  refine ∧ₑ₂ ha
end;

opaque symbol comp_mem_surjD2 (f g A C B : τ ι) :
  π (rcomp f g ∈ surj A C) → π (g ∈ Pi A (λ _, B)) → π (f ∈ inj B C) →
  π (g ∈ surj A B) ≔
begin
  assume f g A C B hfg hg hf;
  have hffun : π (f ∈ Pi B (λ _, C)) { refine inj_is_fun f B C hf };
  rewrite surj_def;
  refine CollectI g (Pi A (λ _, B))
    (λ h, Ball B (λ y, Bex A (λ x, fapply h x = y))) hg _;
  assume y hy;
  refine ∃ₑ (surj_memD (rcomp f g) A C hfg (fapply f y)
    (fapply_type f y B (λ _, C) hffun hy)) _;
  assume a ha;
  refine ∃ᵢ a (∧ᵢ (∧ₑ₁ ha) _);
  refine inj_apply_equality f B C (fapply g a) y hf _
    (fapply_type g a A (λ _, B) hg (∧ₑ₁ ha)) hy;
  rewrite left (comp_fun_apply g A B a f hg (∧ₑ₁ ha));
  refine ∧ₑ₂ ha
end;

// ---------------------------------------------------------------------------
// Inverses of Composition
// ---------------------------------------------------------------------------

// left inverse of composition; one inclusion is
//         f ∈ A->B ⟹ id(A) ⊆ converse(f) O f
opaque symbol left_comp_inverse (f A B : τ ι) :
  π (f ∈ inj A B) → π (rcomp (converse f) f = id_fun A) ≔
begin
  assume f A B hinj;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  refine equality_iffI (rcomp (converse f) f) (id_fun A) _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine compE p (converse f) f (p ∈ id_fun A) hp _;
    assume x y z hpeq hxy hyz;
    have hzy : π (Pair z y ∈ f) { refine converseD y z f hyz };
    have hxz : π (x = z) { refine inj_equality x y f z A B hxy hzy hinj };
    rewrite hpeq; rewrite hxz;
    refine idI z A (domain_type z y f A (λ _, B) hzy hfun) }
  { assume hp;
    refine idE p A (p ∈ rcomp (converse f) f) hp _;
    assume x hx hpeq;
    have hpair : π (Pair x (fapply f x) ∈ f) { refine Pi_apply_Pair f x A (λ _, B) hfun hx };
    rewrite hpeq;
    refine compI x (fapply f x) f x (converse f) hpair (converseI x (fapply f x) f hpair) }
end;

// right inverse of composition; one inclusion is
//         f ∈ A->B ⟹ f O converse(f) ⊆ id(B)
opaque symbol right_comp_inverse (f A B : τ ι) :
  π (f ∈ surj A B) → π (rcomp f (converse f) = id_fun B) ≔
begin
  assume f A B hf;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine surj_is_fun f A B hf };
  refine equality_iffI (rcomp f (converse f)) (id_fun B) _;
  assume p;
  apply ∧ᵢ
  { assume hp;
    refine compE p f (converse f) (p ∈ id_fun B) hp _;
    assume x y z hpeq hxy hyz;
    have hyx : π (Pair y x ∈ f) { refine converseD x y f hxy };
    have hxz : π (x = z)
      { refine functionD f (Pi_function f A (λ _, B) hfun) y x z hyx hyz };
    rewrite hpeq; rewrite hxz;
    refine idI z B (range_type y z f A (λ _, B) hyz hfun) }
  { assume hp;
    refine idE p B (p ∈ rcomp f (converse f)) hp _;
    assume y hy hpeq;
    refine ∃ₑ (surj_memD f A B hf y hy) _; assume a ha;
    have hay : π (Pair a y ∈ f)
      { refine ind_eq (eq_sym (∧ₑ₂ ha)) (λ w, Pair a w ∈ f)
          (Pi_apply_Pair f a A (λ _, B) hfun (∧ₑ₁ ha)) };
    rewrite hpeq;
    refine compI y a (converse f) y f (converseI a y f hay) hay }
end;

// ---------------------------------------------------------------------------
// Proving that a Function is a Bijection
// ---------------------------------------------------------------------------

opaque symbol comp_eq_id_iff (f A B g : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (g ∈ Pi B (λ _, A)) →
  π ((rcomp f g = id_fun B) ⇔ Ball B (λ y, fapply f (fapply g y) = y)) ≔
begin
  assume f A B g hf hg;
  apply ∧ᵢ
  { assume heq y hy;
    rewrite left (comp_fun_apply g B A y f hg hy);
    rewrite heq;
    refine id_conv B y hy }
  { assume h;
    refine fun_extension (rcomp f g) (id_fun B) B (λ _, B) (λ _, B)
      (comp_fun f g B A B hg hf) (id_type B) _;
    assume y hy;
    rewrite (comp_fun_apply g B A y f hg hy);
    rewrite (id_conv B y hy);
    refine h y hy }
end;

opaque symbol fg_imp_bijective (f A B g : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (g ∈ Pi B (λ _, A)) →
  π (rcomp f g = id_fun B) → π (rcomp g f = id_fun A) → π (f ∈ bij A B) ≔
begin
  assume f A B g hf hg hfg hgf;
  have h1 : π (Ball B (λ y, fapply f (fapply g y) = y))
    { refine ∧ₑ₁ (comp_eq_id_iff f A B g hf hg) hfg };
  have h2 : π (Ball A (λ x, fapply g (fapply f x) = x))
    { refine ∧ₑ₁ (comp_eq_id_iff g B A f hg hf) hgf };
  rewrite bij_def;
  refine IntI f (inj A B) (surj A B) _ _
  { refine f_imp_injective f A B (λ y, fapply g y) hf h2 }
  { refine f_imp_surjective f A B (λ y, fapply g y) hf _ _
    { assume y hy; refine fapply_type g y B (λ _, A) hg hy }
    { assume y hy; refine h1 y hy } }
end;

opaque symbol nilpotent_imp_bijective (f A : τ ι) :
  π (f ∈ Pi A (λ _, A)) → π (rcomp f f = id_fun A) → π (f ∈ bij A A) ≔
begin
  assume f A hf h;
  refine fg_imp_bijective f A A f hf hf h h
end;

opaque symbol invertible_imp_bijective (f B A : τ ι) :
  π (converse f ∈ Pi B (λ _, A)) → π (f ∈ Pi A (λ _, B)) → π (f ∈ bij A B) ≔
begin
  assume f B A hc hf;
  refine fg_imp_bijective f A B (converse f) hf hc _ _
  { refine ∧ₑ₂ (comp_eq_id_iff f A B (converse f) hf hc) _;
    assume y hy; refine right_inverse_lemma f A B B y hf hc hy }
  { refine ∧ₑ₂ (comp_eq_id_iff (converse f) B A f hc hf) _;
    assume x hx; refine left_inverse_lemma f A B B x hf hc hx }
end;

// ---------------------------------------------------------------------------
// Unions of Functions
// ---------------------------------------------------------------------------

// See similar theorems in func.thy

// Port helper: function(f ∪ g) when the domains are disjoint.
opaque symbol function_Un_disjoint (f g A B C D : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (g ∈ Pi C (λ _, D)) → π (Int A C = empty) →
  π (function (Un f g)) ≔
begin
  assume f g A B C D hf hg hAC;
  have hffunc : π (function f) { refine Pi_function f A (λ _, B) hf };
  have hgfunc : π (function g) { refine Pi_function g C (λ _, D) hg };
  have hdf : π (domain f = A) { refine domain_of_fun f A (λ _, B) hf };
  have hdg : π (domain g = C) { refine domain_of_fun g C (λ _, D) hg };
  rewrite function_def;
  assume x y hxy yp hxyp;
  refine ∨ₑ (UnD (Pair x y) f g hxy) _ _
  { assume h1;
    refine ∨ₑ (UnD (Pair x yp) f g hxyp) _ _
    { assume h2; refine functionD f hffunc x y yp h1 h2 }
    { assume h2;
      have hxA : π (x ∈ A) { refine ind_eq (eq_sym hdf) (λ w, x ∈ w) (domainI x y f h1) };
      have hxC : π (x ∈ C) { refine ind_eq (eq_sym hdg) (λ w, x ∈ w) (domainI x yp g h2) };
      refine ⊥ₑ (equals0D (Int A C) x hAC (IntI x A C hxA hxC)) } }
  { assume h1;
    refine ∨ₑ (UnD (Pair x yp) f g hxyp) _ _
    { assume h2;
      have hxA : π (x ∈ A) { refine ind_eq (eq_sym hdf) (λ w, x ∈ w) (domainI x yp f h2) };
      have hxC : π (x ∈ C) { refine ind_eq (eq_sym hdg) (λ w, x ∈ w) (domainI x y g h1) };
      refine ⊥ₑ (equals0D (Int A C) x hAC (IntI x A C hxA hxC)) }
    { assume h2; refine functionD g hgfunc x y yp h1 h2 } }
end;

// Port helper: (f ∪ g)`a = f`a for a in f's side, given the union is a
// function (cf. func.thy's fun_disjoint_apply1, stated with a ∉ domain(g)).
opaque symbol fun_disjoint_apply1_dom (a f g : τ ι) :
  π (function (Un f g)) → π (function f) → π (a ∈ domain f) →
  π (fapply (Un f g) a = fapply f a) ≔
begin
  assume a f g hUfunc hffunc hadom;
  refine ∃ₑ (domainE_ex a f hadom) _;
  assume b hb;
  have h1 : π (fapply (Un f g) a = b)
    { refine function_apply_equality a b (Un f g) (UnI1 (Pair a b) f g hb) hUfunc };
  have h2 : π (fapply f a = b)
    { refine function_apply_equality a b f hb hffunc };
  rewrite h1;
  refine eq_sym h2
end;

// Port helper: (f ∪ g)`a = g`a for a in g's side (cf. func.thy's
// fun_disjoint_apply2, stated with a ∉ domain(f)).
opaque symbol fun_disjoint_apply2_dom (a f g : τ ι) :
  π (function (Un f g)) → π (function g) → π (a ∈ domain g) →
  π (fapply (Un f g) a = fapply g a) ≔
begin
  assume a f g hUfunc hgfunc hadom;
  refine ∃ₑ (domainE_ex a g hadom) _;
  assume b hb;
  have h1 : π (fapply (Un f g) a = b)
    { refine function_apply_equality a b (Un f g) (UnI2 (Pair a b) f g hb) hUfunc };
  have h2 : π (fapply g a = b)
    { refine function_apply_equality a b g hb hgfunc };
  rewrite h1;
  refine eq_sym h2
end;

// fun_disjoint_apply1 (func.thy): a ∉ domain(g) ⟹ (f ∪ g)`a = f`a
opaque symbol fun_disjoint_apply1 (a g f : τ ι) :
  π (a ∉ domain g) → π (fapply (Un f g) a = fapply f a) ≔
begin
  assume a g f ha;
  have himg : π (Image (Un f g) (singleton a) = Image f (singleton a))
    { refine equality_iffI (Image (Un f g) (singleton a)) (Image f (singleton a)) _;
      assume y;
      apply ∧ᵢ
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y a f) _;
        refine ∨ₑ (UnD (Pair a y) f g (∧ₑ₁ (image_singleton_iff y a (Un f g)) hy)) _ _
        { assume h; refine h }
        { assume h; refine ⊥ₑ (ha (domainI a y g h)) } }
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y a (Un f g)) _;
        refine UnI1 (Pair a y) f g (∧ₑ₁ (image_singleton_iff y a f) hy) } };
  rewrite (fapply_def (Un f g) a);
  rewrite (fapply_def f a);
  rewrite himg;
  reflexivity
end;

// fun_disjoint_apply2 (func.thy): c ∉ domain(f) ⟹ (f ∪ g)`c = g`c
opaque symbol fun_disjoint_apply2 (c f g : τ ι) :
  π (c ∉ domain f) → π (fapply (Un f g) c = fapply g c) ≔
begin
  assume c f g hc;
  have himg : π (Image (Un f g) (singleton c) = Image g (singleton c))
    { refine equality_iffI (Image (Un f g) (singleton c)) (Image g (singleton c)) _;
      assume y;
      apply ∧ᵢ
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y c g) _;
        refine ∨ₑ (UnD (Pair c y) f g (∧ₑ₁ (image_singleton_iff y c (Un f g)) hy)) _ _
        { assume h; refine ⊥ₑ (hc (domainI c y f h)) }
        { assume h; refine h } }
      { assume hy;
        refine ∧ₑ₂ (image_singleton_iff y c (Un f g)) _;
        refine UnI2 (Pair c y) f g (∧ₑ₁ (image_singleton_iff y c g) hy) } };
  rewrite (fapply_def (Un f g) c);
  rewrite (fapply_def g c);
  rewrite himg;
  reflexivity
end;

// fun_disjoint_Un (func.thy): ⟦f ∈ A->B; g ∈ C->D; A ∩ C = 0⟧
//   ⟹ (f ∪ g) ∈ (A ∪ C) -> (B ∪ D)
opaque symbol fun_disjoint_Un (f g A B C D : τ ι) :
  π (f ∈ Pi A (λ _, B)) → π (g ∈ Pi C (λ _, D)) → π (Int A C = empty) →
  π (Un f g ∈ Pi (Un A C) (λ _, Un B D)) ≔
begin
  assume f g A B C D hf hg hAC;
  have hfparts : π (function f ∧ (f ⊆ Sigma A (λ _, B) ∧ A ⊆ domain f))
    { refine ∧ₑ₁ (Pi_iff f A (λ _, B)) hf };
  have hgparts : π (function g ∧ (g ⊆ Sigma C (λ _, D) ∧ C ⊆ domain g))
    { refine ∧ₑ₁ (Pi_iff g C (λ _, D)) hg };
  refine ∧ₑ₂ (Pi_iff (Un f g) (Un A C) (λ _, Un B D)) _;
  refine ∧ᵢ (function_Un_disjoint f g A B C D hf hg hAC) (∧ᵢ _ _)
  { assume p hp;
    refine ∨ₑ (UnD p f g hp) _ _
    { assume h1;
      have hpS : π (p ∈ Sigma A (λ _, B)) { refine ∧ₑ₁ (∧ₑ₂ hfparts) p h1 };
      refine ∃ₑ (SigmaD p A (λ _, B) hpS) _;
      assume x hx;
      refine ∃ₑ (∧ₑ₂ hx) _;
      assume y hy;
      have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
      rewrite hpeq;
      refine SigmaI x y (Un A C) (λ _, Un B D)
        (UnI1 x A C (∧ₑ₁ hx)) (UnI1 y B D (∧ₑ₁ hy)) }
    { assume h1;
      have hpS : π (p ∈ Sigma C (λ _, D)) { refine ∧ₑ₁ (∧ₑ₂ hgparts) p h1 };
      refine ∃ₑ (SigmaD p C (λ _, D) hpS) _;
      assume x hx;
      refine ∃ₑ (∧ₑ₂ hx) _;
      assume y hy;
      have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
      rewrite hpeq;
      refine SigmaI x y (Un A C) (λ _, Un B D)
        (UnI2 x A C (∧ₑ₁ hx)) (UnI2 y B D (∧ₑ₁ hy)) } }
  { assume x hx;
    refine ∨ₑ (UnD x A C hx) _ _
    { assume hxA;
      refine ∃ₑ (domainE_ex x f (∧ₑ₂ (∧ₑ₂ hfparts) x hxA)) _;
      assume b hb;
      refine domainI x b (Un f g) (UnI1 (Pair x b) f g hb) }
    { assume hxC;
      refine ∃ₑ (domainE_ex x g (∧ₑ₂ (∧ₑ₂ hgparts) x hxC)) _;
      assume b hb;
      refine domainI x b (Un f g) (UnI2 (Pair x b) f g hb) } }
end;

// Theorem by KG, proof by LCP
opaque symbol inj_disjoint_Un (f A B g C D : τ ι) :
  π (f ∈ inj A B) → π (g ∈ inj C D) → π (Int B D = empty) →
  π (Lambda (Un A C) (λ a, If (a ∈ A) (fapply f a) (fapply g a))
       ∈ inj (Un A C) (Un B D)) ≔
begin
  assume f A B g C D hf hg hBD;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hf };
  have hgfun : π (g ∈ Pi C (λ _, D)) { refine inj_is_fun g C D hg };
  have hC : Π (x : τ ι), π (x ∈ Un A C) → π (x ∉ A) → π (x ∈ C)
    { assume x hx hxA;
      refine ∨ₑ (UnD x A C hx) _ _
      { assume h; refine ⊥ₑ (hxA h) }
      { assume h; refine h } };
  refine lam_injective (Un A C) (Un B D) (λ a, If (a ∈ A) (fapply f a) (fapply g a))
    (λ z, If (z ∈ B) (fapply (converse f) z) (fapply (converse g) z)) _ _
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      refine ind_eq (if_P (x ∈ A) (fapply f x) (fapply g x) hxA) (λ w, w ∈ Un B D)
        (UnI1 (fapply f x) B D (fapply_type f x A (λ _, B) hffun hxA)) }
    { assume hxA;
      refine ind_eq (if_not_P (x ∈ A) (fapply f x) (fapply g x) hxA) (λ w, w ∈ Un B D)
        (UnI2 (fapply g x) B D (fapply_type g x C (λ _, D) hgfun (hC x hx hxA))) } }
  { assume x hx;
    refine ∨ₑ (em (x ∈ A)) _ _
    { assume hxA;
      have hfxB : π (fapply f x ∈ B) { refine fapply_type f x A (λ _, B) hffun hxA };
      refine ind_eq (if_P (x ∈ A) (fapply f x) (fapply g x) hxA)
        (λ w, If (w ∈ B) (fapply (converse f) w) (fapply (converse g) w) = x) _;
      refine ind_eq (if_P (fapply f x ∈ B) (fapply (converse f) (fapply f x))
          (fapply (converse g) (fapply f x)) hfxB)
        (λ w, w = x) (left_inverse f A B x hf hxA) }
    { assume hxA;
      have hxC : π (x ∈ C) { refine hC x hx hxA };
      have hgxD : π (fapply g x ∈ D) { refine fapply_type g x C (λ _, D) hgfun hxC };
      have hgxB : π (fapply g x ∉ B)
        { assume hgxB;
          refine equals0D (Int B D) (fapply g x) hBD (IntI (fapply g x) B D hgxB hgxD) };
      refine ind_eq (if_not_P (x ∈ A) (fapply f x) (fapply g x) hxA)
        (λ w, If (w ∈ B) (fapply (converse f) w) (fapply (converse g) w) = x) _;
      refine ind_eq (if_not_P (fapply g x ∈ B) (fapply (converse f) (fapply g x))
          (fapply (converse g) (fapply g x)) hgxB)
        (λ w, w = x) (left_inverse g C D x hg hxC) } }
end;

opaque symbol surj_disjoint_Un (f A B g C D : τ ι) :
  π (f ∈ surj A B) → π (g ∈ surj C D) → π (Int A C = empty) →
  π (Un f g ∈ surj (Un A C) (Un B D)) ≔
begin
  assume f A B g C D hf hg hAC;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine surj_is_fun f A B hf };
  have hgfun : π (g ∈ Pi C (λ _, D)) { refine surj_is_fun g C D hg };
  have hffunc : π (function f) { refine Pi_function f A (λ _, B) hffun };
  have hgfunc : π (function g) { refine Pi_function g C (λ _, D) hgfun };
  have hdf : π (domain f = A) { refine domain_of_fun f A (λ _, B) hffun };
  have hdg : π (domain g = C) { refine domain_of_fun g C (λ _, D) hgfun };
  have hUfunc : π (function (Un f g))
    { refine function_Un_disjoint f g A B C D hffun hgfun hAC };
  rewrite surj_def;
  refine CollectI (Un f g) (Pi (Un A C) (λ _, Un B D))
    (λ h, Ball (Un B D) (λ y, Bex (Un A C) (λ x, fapply h x = y)))
    (fun_disjoint_Un f g A B C D hffun hgfun hAC) _;
  assume y hy;
  refine ∨ₑ (UnD y B D hy) _ _
  { assume hyB;
    refine ∃ₑ (surj_memD f A B hf y hyB) _;
    assume x hx;
    refine ∃ᵢ x (∧ᵢ (UnI1 x A C (∧ₑ₁ hx)) _);
    rewrite (fun_disjoint_apply1_dom x f g hUfunc hffunc (ind_eq hdf (λ w, x ∈ w) (∧ₑ₁ hx)));
    refine ∧ₑ₂ hx }
  { assume hyD;
    refine ∃ₑ (surj_memD g C D hg y hyD) _;
    assume x hx;
    refine ∃ᵢ x (∧ᵢ (UnI2 x A C (∧ₑ₁ hx)) _);
    rewrite (fun_disjoint_apply2_dom x f g hUfunc hgfunc (ind_eq hdg (λ w, x ∈ w) (∧ₑ₁ hx)));
    refine ∧ₑ₂ hx }
end;

// A simple, high-level proof; the version for injections follows from it,
// using  f ∈ inj(A,B) ⟷ f ∈ bij(A,range(f))
opaque symbol bij_disjoint_Un (f g A B C D : τ ι) :
  π (f ∈ bij A B) → π (g ∈ bij C D) →
  π (Int A C = empty) → π (Int B D = empty) →
  π (Un f g ∈ bij (Un A C) (Un B D)) ≔
begin
  assume f g A B C D hf hg hAC hBD;
  have hffun : π (f ∈ Pi A (λ _, B)) { refine bij_is_fun f A B hf };
  have hgfun : π (g ∈ Pi C (λ _, D)) { refine bij_is_fun g C D hg };
  have hffunc : π (function f) { refine Pi_function f A (λ _, B) hffun };
  have hgfunc : π (function g) { refine Pi_function g C (λ _, D) hgfun };
  have hdf : π (domain f = A) { refine domain_of_fun f A (λ _, B) hffun };
  have hdg : π (domain g = C) { refine domain_of_fun g C (λ _, D) hgfun };
  have hUfunc : π (function (Un f g))
    { refine function_Un_disjoint f g A B C D hffun hgfun hAC };
  have hUfun : π (Un f g ∈ Pi (Un A C) (λ _, Un B D))
    { refine fun_disjoint_Un f g A B C D hffun hgfun hAC };
  have happ1 : Π w : τ ι, π (w ∈ A) → π (fapply (Un f g) w = fapply f w)
    { assume w hw;
      refine fun_disjoint_apply1_dom w f g hUfunc hffunc (ind_eq hdf (λ z, w ∈ z) hw) };
  have happ2 : Π w : τ ι, π (w ∈ C) → π (fapply (Un f g) w = fapply g w)
    { assume w hw;
      refine fun_disjoint_apply2_dom w f g hUfunc hgfunc (ind_eq hdg (λ z, w ∈ z) hw) };
  rewrite bij_def;
  refine IntI (Un f g) (inj (Un A C) (Un B D)) (surj (Un A C) (Un B D)) _
    (surj_disjoint_Un f A B g C D (bij_is_surj f A B hf) (bij_is_surj g C D hg) hAC);
  rewrite inj_def;
  refine CollectI (Un f g) (Pi (Un A C) (λ _, Un B D))
    (λ h, Ball (Un A C) (λ w, Ball (Un A C) (λ x, fapply h w = fapply h x ⇒ w = x))) hUfun _;
  assume w hw x hx heq;
  refine ∨ₑ (UnD w A C hw) _ _
  { assume hwA;
    refine ∨ₑ (UnD x A C hx) _ _
    { assume hxA;
      have hfeq : π (fapply f w = fapply f x)
        { rewrite left (happ1 w hwA); rewrite left (happ1 x hxA); apply heq };
      refine inj_apply_equality f A B w x (bij_is_inj f A B hf) hfeq hwA hxA }
    { assume hxC;
      have hfwB : π (fapply f w ∈ B) { refine fapply_type f w A (λ _, B) hffun hwA };
      have hgxD : π (fapply g x ∈ D) { refine fapply_type g x C (λ _, D) hgfun hxC };
      have heq2 : π (fapply f w = fapply g x)
        { rewrite left (happ1 w hwA); rewrite left (happ2 x hxC); apply heq };
      have hfwD : π (fapply f w ∈ D) { refine ind_eq heq2 (λ z, z ∈ D) hgxD };
      refine ⊥ₑ (equals0D (Int B D) (fapply f w) hBD
        (IntI (fapply f w) B D hfwB hfwD)) } }
  { assume hwC;
    refine ∨ₑ (UnD x A C hx) _ _
    { assume hxA;
      have hgwD : π (fapply g w ∈ D) { refine fapply_type g w C (λ _, D) hgfun hwC };
      have hfxB : π (fapply f x ∈ B) { refine fapply_type f x A (λ _, B) hffun hxA };
      have heq2 : π (fapply g w = fapply f x)
        { rewrite left (happ2 w hwC); rewrite left (happ1 x hxA); apply heq };
      have hfxD : π (fapply f x ∈ D) { refine ind_eq (eq_sym heq2) (λ z, z ∈ D) hgwD };
      refine ⊥ₑ (equals0D (Int B D) (fapply f x) hBD
        (IntI (fapply f x) B D hfxB hfxD)) }
    { assume hxC;
      have hgeq : π (fapply g w = fapply g x)
        { rewrite left (happ2 w hwC); rewrite left (happ2 x hxC); apply heq };
      refine inj_apply_equality g C D w x (bij_is_inj g C D hg) hgeq hwC hxC } }
end;

// ---------------------------------------------------------------------------
// Restrictions as Surjections and Bijections
// ---------------------------------------------------------------------------

opaque symbol surj_image (f A : τ ι) (B : τ ι → τ ι) :
  π (f ∈ Pi A B) → π (f ∈ surj A (Image f A)) ≔
begin
  assume f A B hf;
  have hparts : π (function f ∧ (f ⊆ Sigma A B ∧ A ⊆ domain f))
    { refine ∧ₑ₁ (Pi_iff f A B) hf };
  have hfI : π (f ∈ Pi A (λ _, Image f A))
    { refine ∧ₑ₂ (Pi_iff f A (λ _, Image f A)) _;
      refine ∧ᵢ (∧ₑ₁ hparts) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ hparts)));
      assume p hp;
      have hpS : π (p ∈ Sigma A B) { refine ∧ₑ₁ (∧ₑ₂ hparts) p hp };
      refine ∃ₑ (SigmaD p A B hpS) _; assume x hx;
      refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
      have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
      have hxy : π (Pair x y ∈ f) { refine ind_eq (eq_sym hpeq) (λ w, w ∈ f) hp };
      rewrite hpeq;
      refine SigmaI x y A (λ _, Image f A) (∧ₑ₁ hx) (imageI x y f A hxy (∧ₑ₁ hx)) };
  rewrite surj_def;
  refine CollectI f (Pi A (λ _, Image f A))
    (λ h, Ball (Image f A) (λ y, Bex A (λ x, fapply h x = y))) hfI _;
  assume y hy;
  refine imageE y f A (Bex A (λ x, fapply f x = y)) hy _;
  assume x hxy hxA;
  refine ∃ᵢ x (∧ᵢ hxA (apply_equality x y f A B hxy hf))
end;

opaque symbol surj_image_eq (f A B : τ ι) :
  π (f ∈ surj A B) → π (Image f A = B) ≔
begin
  assume f A B hf;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine surj_is_fun f A B hf };
  refine equalityI (Image f A) B _ _
  { assume y hy;
    refine imageE y f A (y ∈ B) hy _;
    assume x hxy hxA;
    refine range_type x y f A (λ _, B) hxy hfun }
  { assume y hy;
    refine ∃ₑ (surj_memD f A B hf y hy) _; assume x hx;
    refine imageI x y f A _ (∧ₑ₁ hx);
    refine ind_eq (eq_sym (∧ₑ₂ hx)) (λ w, Pair x w ∈ f)
      (Pi_apply_Pair f x A (λ _, B) hfun (∧ₑ₁ hx)) }
end;

opaque symbol restrict_image (f A B : τ ι) :
  π (Image (restrict f A) B = Image f (Int A B)) ≔
begin
  assume f A B;
  refine equality_iffI (Image (restrict f A) B) (Image f (Int A B)) _;
  assume y;
  apply ∧ᵢ
  { assume hy;
    refine imageE y (restrict f A) B (y ∈ Image f (Int A B)) hy _;
    assume x hxy hxB;
    refine imageI x y f (Int A B) (restrictD1 (Pair x y) f A hxy)
      (IntI x A B (restrict_pair_dom_h x y f A hxy) hxB) }
  { assume hy;
    refine imageE y f (Int A B) (y ∈ Image (restrict f A) B) hy _;
    assume x hxy hxAB;
    refine imageI x y (restrict f A) B (restrictI x y f A hxy (IntD1 x A B hxAB))
      (IntD2 x A B hxAB) }
end;

opaque symbol restrict_inj (f A B C : τ ι) :
  π (f ∈ inj A B) → π (C ⊆ A) → π (restrict f C ∈ inj C B) ≔
begin
  assume f A B C hinj hCA;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hfunc : π (function f) { refine Pi_function f A (λ _, B) hfun };
  have hdom : π (domain f = A) { refine domain_of_fun f A (λ _, B) hfun };
  rewrite inj_def;
  refine CollectI (restrict f C) (Pi C (λ _, B))
    (λ h, Ball C (λ w, Ball C (λ x, fapply h w = fapply h x ⇒ w = x)))
    (restrict_type2_h f A (λ _, B) C hfun hCA) _;
  assume w hw x hx heq;
  have hwA : π (w ∈ A) { refine hCA w hw };
  have hxA : π (x ∈ A) { refine hCA x hx };
  refine inj_apply_equality f A B w x hinj _ hwA hxA;
  rewrite left (restrict_apply f C w hfunc hw (ind_eq hdom (λ z, w ∈ z) hwA));
  rewrite left (restrict_apply f C x hfunc hx (ind_eq hdom (λ z, x ∈ z) hxA));
  refine heq
end;

opaque symbol restrict_surj (f A : τ ι) (B : τ ι → τ ι) (C : τ ι) :
  π (f ∈ Pi A B) → π (C ⊆ A) → π (restrict f C ∈ surj C (Image f C)) ≔
begin
  assume f A B C hf hCA;
  have h1 : π (restrict f C ∈ surj C (Image (restrict f C) C))
    { refine surj_image (restrict f C) C B (restrict_type2_h f A B C hf hCA) };
  have h2 : π (Image (restrict f C) C = Image f C)
    { rewrite restrict_image; rewrite Int_absorb; reflexivity };
  refine ind_eq (eq_sym h2) (λ w, restrict f C ∈ surj C w) h1
end;

opaque symbol restrict_bij (f A B C : τ ι) :
  π (f ∈ inj A B) → π (C ⊆ A) →
  π (restrict f C ∈ bij C (Image f C)) ≔
begin
  assume f A B C hinj hCA;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hsurj : π (restrict f C ∈ surj C (Image f C))
    { refine restrict_surj f A (λ _, B) C hfun hCA };
  rewrite bij_def;
  refine IntI (restrict f C) (inj C (Image f C)) (surj C (Image f C)) _ hsurj;
  rewrite inj_def;
  refine CollectI (restrict f C) (Pi C (λ _, Image f C))
    (λ h, Ball C (λ w, Ball C (λ x, fapply h w = fapply h x ⇒ w = x)))
    (surj_is_fun (restrict f C) C (Image f C) hsurj)
    (inj_memD (restrict f C) C B (restrict_inj f A B C hinj hCA))
end;

// ---------------------------------------------------------------------------
// Lemmas for Ramsey's Theorem
// ---------------------------------------------------------------------------

opaque symbol inj_weaken_type (f A B D : τ ι) :
  π (f ∈ inj A B) → π (B ⊆ D) → π (f ∈ inj A D) ≔
begin
  assume f A B D hf hBD;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hf };
  rewrite inj_def;
  refine CollectI f (Pi A (λ _, D))
    (λ g, Ball A (λ w, Ball A (λ x, fapply g w = fapply g x ⇒ w = x)))
    (fun_weaken_type f A B D hfun hBD) _;
  assume w hw x hx heq;
  refine inj_apply_equality f A B w x hf heq hw hx
end;

opaque symbol inj_succ_restrict (f m A : τ ι) :
  π (f ∈ inj (succ m) A) →
  π (restrict f m ∈ inj m (Diff A (singleton (fapply f m)))) ≔
begin
  assume f m A hinj;
  have hfun : π (f ∈ Pi (succ m) (λ _, A)) { refine inj_is_fun f (succ m) A hinj };
  have hmsub : π (m ⊆ succ m) { assume x hx; refine succI2 x m hx };
  have hbij : π (restrict f m ∈ bij m (Image f m))
    { refine restrict_bij f (succ m) A m hinj hmsub };
  refine inj_weaken_type (restrict f m) m (Image f m) (Diff A (singleton (fapply f m)))
    (bij_is_inj (restrict f m) m (Image f m) hbij) _;
  assume y hy;
  refine imageE y f m (y ∈ Diff A (singleton (fapply f m))) hy _;
  assume x hxy hxm;
  have hxs : π (x ∈ succ m) { refine succI2 x m hxm };
  refine DiffI y A (singleton (fapply f m)) (range_type x y f (succ m) (λ _, A) hxy hfun) _;
  assume hys;
  have hyfm : π (y = fapply f m) { refine ∧ₑ₁ (singleton_iff y (fapply f m)) hys };
  have hfx : π (fapply f x = y) { refine apply_equality x y f (succ m) (λ _, A) hxy hfun };
  have hxm_eq : π (x = m)
    { refine inj_apply_equality f (succ m) A x m hinj (eq_trans hfx hyfm) hxs (succI1 m) };
  refine mem_not_refl m (ind_eq (eq_sym hxm_eq) (λ w, w ∈ m) hxm)
end;

opaque symbol inj_extend (f A B a b : τ ι) :
  π (f ∈ inj A B) → π (a ∉ A) → π (b ∉ B) →
  π (cons (Pair a b) f ∈ inj (cons a A) (cons b B)) ≔
begin
  assume f A B a b hinj ha hb;
  have hfun : π (f ∈ Pi A (λ _, B)) { refine inj_is_fun f A B hinj };
  have hF : π (cons (Pair a b) f ∈ Pi (cons a A) (λ _, cons b B))
    { refine fun_extend_h f A B a b hfun ha };
  have hFfunc : π (function (cons (Pair a b) f))
    { refine Pi_function (cons (Pair a b) f) (cons a A) (λ _, cons b B) hF };
  have hFa : π (fapply (cons (Pair a b) f) a = b)
    { refine function_apply_equality a b (cons (Pair a b) f) (consI1 (Pair a b) f) hFfunc };
  have hFx : Π (x : τ ι), π (x ∈ A) → π (fapply (cons (Pair a b) f) x = fapply f x)
    { assume x hx;
      refine function_apply_equality x (fapply f x) (cons (Pair a b) f)
        (consI2 (Pair x (fapply f x)) (Pair a b) f (Pi_apply_Pair f x A (λ _, B) hfun hx))
        hFfunc };
  rewrite inj_def;
  refine CollectI (cons (Pair a b) f) (Pi (cons a A) (λ _, cons b B))
    (λ h, Ball (cons a A) (λ w, Ball (cons a A) (λ x, fapply h w = fapply h x ⇒ w = x)))
    hF _;
  assume w hw x hx heq;
  refine ∨ₑ (∧ₑ₁ (cons_iff w a A) hw) _ _
  { assume hwa;
    refine ∨ₑ (∧ₑ₁ (cons_iff x a A) hx) _ _
    { assume hxa; refine eq_trans hwa (eq_sym hxa) }
    { assume hxA;
      have e1 : π (fapply (cons (Pair a b) f) w = b) { rewrite hwa; refine hFa };
      have hbB : π (b ∈ B)
        { refine ind_eq (eq_trans (eq_sym e1) (eq_trans heq (hFx x hxA))) (λ z, z ∈ B)
            (fapply_type f x A (λ _, B) hfun hxA) };
      refine ⊥ₑ (hb hbB) } }
  { assume hwA;
    refine ∨ₑ (∧ₑ₁ (cons_iff x a A) hx) _ _
    { assume hxa;
      have e1 : π (fapply (cons (Pair a b) f) x = b) { rewrite hxa; refine hFa };
      have hbB : π (b ∈ B)
        { refine ind_eq (eq_trans (eq_sym e1) (eq_trans (eq_sym heq) (hFx w hwA))) (λ z, z ∈ B)
            (fapply_type f w A (λ _, B) hfun hwA) };
      refine ⊥ₑ (hb hbB) }
    { assume hxA;
      refine inj_apply_equality f A B w x hinj _ hwA hxA;
      refine eq_trans (eq_sym (hFx w hwA)) (eq_trans heq (hFx x hxA)) } }
end;
