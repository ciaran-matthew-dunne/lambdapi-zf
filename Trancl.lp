// Trancl: Transitive closure of relations
//
// Isabelle source: Trancl.thy   (theory Trancl imports Fixedpt Perm)
// Defines: refl, irrefl, sym, asym, antisym, trans, trans_on,
//          rtrancl (r^*), trancl (r^+), equiv
// Uses lfp from Fixedpt; converse/composition lemmas from Perm

require open ZF.ZF_Base ZF.upair ZF.pair ZF.Fixedpt ZF.equalities ZF.func
             ZF.Perm;

// ---------------------------------------------------------------------------
// Private helpers standing in for pair.thy facts on ⟨a,b⟩ ∈ Sigma(A,B)
// (Isabelle's SigmaD1/SigmaD2/SigmaE2 in pair-form; the port's SigmaD1/D2
// are stated on fst/snd of an arbitrary p).
// ---------------------------------------------------------------------------

private opaque symbol SigmaD1_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (a ∈ A) ≔
begin
  assume a b A B h;
  have h1 : π (fst (Pair a b) ∈ A) { refine SigmaD1 (Pair a b) A B h };
  refine ind_eq (eq_sym (fst_conv a b)) (λ z, z ∈ A) h1
end;

private opaque symbol SigmaD2_h (a b A : τ ι) (B : τ ι → τ ι) :
  π (Pair a b ∈ Sigma A B) → π (b ∈ B a) ≔
begin
  assume a b A B h;
  have h2 : π (snd (Pair a b) ∈ B (fst (Pair a b))) { refine SigmaD2 (Pair a b) A B h };
  have h3 : π (snd (Pair a b) ∈ B a)
    { refine ind_eq (eq_sym (fst_conv a b)) (λ z, snd (Pair a b) ∈ B z) h2 };
  refine ind_eq (eq_sym (snd_conv a b)) (λ z, z ∈ B a) h3
end;

// Case analysis on a member of Sigma(A,B): it is some ⟨x,y⟩ with x∈A, y∈B(x).
private opaque symbol Sigma_pairE_h (p A : τ ι) (B : τ ι → τ ι) (Q : τ ι → Prop) :
  π (p ∈ Sigma A B) →
  (Π (x y : τ ι), π (x ∈ A) → π (y ∈ B x) → π (Q (Pair x y))) → π (Q p) ≔
begin
  assume p A B Q hp h;
  refine ∃ₑ (SigmaE p A B hp) _;
  assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  rewrite (∧ₑ₂ hy);
  refine h x y (∧ₑ₁ hx) (∧ₑ₁ hy)
end;

// ===========================================================================
// Relation properties
// ===========================================================================

// refl(A,r) ≡ (∀x∈A. ⟨x,x⟩ ∈ r)
constant symbol refl (A r : τ ι) : Prop;
constant symbol refl_def (A r : τ ι) :
  π (refl A r = Ball A (λ x, Pair x x ∈ r));

// trans(r): r is transitive
constant symbol trans (r : τ ι) : Prop;
constant symbol trans_def (r : τ ι) :
  π (trans r = (`∀ (x : τ ι), `∀ (y : τ ι), `∀ (z : τ ι),
    Pair x y ∈ r ⇒ Pair y z ∈ r ⇒ Pair x z ∈ r));

// transD: elimination for trans — unfold the trans predicate
opaque symbol transD (r a b c : τ ι) :
  π (trans r) → π (Pair a b ∈ r) → π (Pair b c ∈ r) → π (Pair a c ∈ r) ≔
begin
  assume r a b c htr hab hbc;
  have htr' : π (`∀ (x : τ ι), `∀ (y : τ ι), `∀ (z : τ ι),
      Pair x y ∈ r ⇒ Pair y z ∈ r ⇒ Pair x z ∈ r)
    { refine ind_eq (eq_sym (trans_def r)) (λ p, p) htr };
  refine htr' a b c hab hbc
end;

// transI: introduction for trans
opaque symbol transI (r : τ ι) :
  (Π (x y z : τ ι), π (Pair x y ∈ r) → π (Pair y z ∈ r) → π (Pair x z ∈ r)) →
  π (trans r) ≔
begin
  assume r h;
  rewrite trans_def;
  assume x y z hxy hyz;
  refine h x y z hxy hyz
end;

// sym(r): r is symmetric
constant symbol sym (r : τ ι) : Prop;
constant symbol sym_def (r : τ ι) :
  π (sym r = (`∀ (x : τ ι), `∀ (y : τ ι),
    Pair x y ∈ r ⇒ Pair y x ∈ r));

// symD: elimination for sym
opaque symbol symD (r a b : τ ι) :
  π (sym r) → π (Pair a b ∈ r) → π (Pair b a ∈ r) ≔
begin
  assume r a b hs hab;
  have hs' : π (`∀ (x : τ ι), `∀ (y : τ ι), Pair x y ∈ r ⇒ Pair y x ∈ r)
    { refine ind_eq (eq_sym (sym_def r)) (λ p, p) hs };
  refine hs' a b hab
end;

// symI: introduction for sym
opaque symbol symI (r : τ ι) :
  (Π (x y : τ ι), π (Pair x y ∈ r) → π (Pair y x ∈ r)) → π (sym r) ≔
begin
  assume r h;
  rewrite sym_def;
  assume x y hxy;
  refine h x y hxy
end;

// symE: ⟦sym(r); ⟨x,y⟩: r⟧ ⟹ ⟨y,x⟩: r
opaque symbol symE (r x y : τ ι) :
  π (sym r) → π (Pair x y ∈ r) → π (Pair y x ∈ r) ≔
begin
  assume r x y hs hxy;
  refine symD r x y hs hxy
end;

// asym(r) ≡ ∀x y. ⟨x,y⟩:r ⟶ ¬ ⟨y,x⟩:r
constant symbol asym (r : τ ι) : Prop;
constant symbol asym_def (r : τ ι) :
  π (asym r = (`∀ (x : τ ι), `∀ (y : τ ι),
    Pair x y ∈ r ⇒ ¬ (Pair y x ∈ r)));

// antisym(r): r is antisymmetric
constant symbol antisym (r : τ ι) : Prop;
constant symbol antisym_def (r : τ ι) :
  π (antisym r = (`∀ (x : τ ι), `∀ (y : τ ι),
    Pair x y ∈ r ⇒ Pair y x ∈ r ⇒ x = y));

// antisymD: elimination for antisym
opaque symbol antisymD (r a b : τ ι) :
  π (antisym r) → π (Pair a b ∈ r) → π (Pair b a ∈ r) → π (a = b) ≔
begin
  assume r a b ha hab hba;
  have ha' : π (`∀ (x : τ ι), `∀ (y : τ ι), Pair x y ∈ r ⇒ Pair y x ∈ r ⇒ x = y)
    { refine ind_eq (eq_sym (antisym_def r)) (λ p, p) ha };
  refine ha' a b hab hba
end;

// antisymI: ⟦⋀x y.⟦⟨x,y⟩: r; ⟨y,x⟩: r⟧ ⟹ x=y⟧ ⟹ antisym(r)
opaque symbol antisymI (r : τ ι) :
  (Π (x y : τ ι), π (Pair x y ∈ r) → π (Pair y x ∈ r) → π (x = y)) →
  π (antisym r) ≔
begin
  assume r h;
  rewrite antisym_def;
  assume x y hxy hyx;
  refine h x y hxy hyx
end;

// antisymE: ⟦antisym(r); ⟨x,y⟩: r; ⟨y,x⟩: r⟧ ⟹ x=y
opaque symbol antisymE (r x y : τ ι) :
  π (antisym r) → π (Pair x y ∈ r) → π (Pair y x ∈ r) → π (x = y) ≔
begin
  assume r x y ha hxy hyx;
  refine antisymD r x y ha hxy hyx
end;

// irrefl(A,r): r is irreflexive on A   (faithful to Isabelle irrefl(A,r) ≡ ∀x∈A. ⟨x,x⟩∉r)
constant symbol irrefl (A r : τ ι) : Prop;
constant symbol irrefl_def (A r : τ ι) :
  π (irrefl A r = Ball A (λ x, Pair x x ∉ r));

// irreflE: elimination for irrefl
opaque symbol irreflE (A r x : τ ι) :
  π (irrefl A r) → π (x ∈ A) → π (Pair x x ∉ r) ≔
begin
  assume A r x hi hx;
  have hi' : π (Ball A (λ y, Pair y y ∉ r))
    { refine ind_eq (eq_sym (irrefl_def A r)) (λ p, p) hi };
  refine hi' x hx
end;

// irreflI: introduction for irrefl
opaque symbol irreflI (A r : τ ι) :
  (Π (x : τ ι), π (x ∈ A) → π (Pair x x ∉ r)) → π (irrefl A r) ≔
begin
  assume A r h;
  rewrite irrefl_def;
  assume x hx;
  refine h x hx
end;

// trans[A](r) ≡ ∀x∈A. ∀y∈A. ∀z∈A. ⟨x,y⟩: r ⟶ ⟨y,z⟩: r ⟶ ⟨x,z⟩: r
constant symbol trans_on (A r : τ ι) : Prop;
constant symbol trans_on_def (A r : τ ι) :
  π (trans_on A r = Ball A (λ x, Ball A (λ y, Ball A (λ z,
    Pair x y ∈ r ⇒ Pair y z ∈ r ⇒ Pair x z ∈ r))));

// trans_onD: ⟦trans[A](r); ⟨a,b⟩:r; ⟨b,c⟩:r; a ∈ A; b ∈ A; c ∈ A⟧ ⟹ ⟨a,c⟩:r
opaque symbol trans_onD (A r a b c : τ ι) :
  π (trans_on A r) → π (Pair a b ∈ r) → π (Pair b c ∈ r) →
  π (a ∈ A) → π (b ∈ A) → π (c ∈ A) → π (Pair a c ∈ r) ≔
begin
  assume A r a b c h hab hbc ha hb hc;
  have h' : π (Ball A (λ x, Ball A (λ y, Ball A (λ z,
      Pair x y ∈ r ⇒ Pair y z ∈ r ⇒ Pair x z ∈ r))))
    { refine ind_eq (eq_sym (trans_on_def A r)) (λ p, p) h };
  refine h' a ha b hb c hc hab hbc
end;

// trans_imp_trans_on: trans(r) ⟹ trans[A](r)
opaque symbol trans_imp_trans_on (r A : τ ι) :
  π (trans r) → π (trans_on A r) ≔
begin
  assume r A h;
  rewrite trans_on_def;
  assume x hx y hy z hz hxy hyz;
  refine transD r x y z h hxy hyz
end;

// trans_on_imp_trans: ⟦trans[A](r); r ⊆ A*A⟧ ⟹ trans(r)
opaque symbol trans_on_imp_trans (A r : τ ι) :
  π (trans_on A r) → π (r ⊆ Sigma A (λ _, A)) → π (trans r) ≔
begin
  assume A r h hsub;
  refine transI r _;
  assume x y z hxy hyz;
  have hxyS : π (Pair x y ∈ Sigma A (λ _, A)) { refine hsub (Pair x y) hxy };
  have hyzS : π (Pair y z ∈ Sigma A (λ _, A)) { refine hsub (Pair y z) hyz };
  refine trans_onD A r x y z h hxy hyz
    (SigmaD1_h x y A (λ _, A) hxyS) (SigmaD1_h y z A (λ _, A) hyzS)
    (SigmaD2_h y z A (λ _, A) hyzS)
end;

// ===========================================================================
// Reflexive-transitive closure: r^* = lfp(field(r) × field(r), λs. id(field(r)) ∪ (r O s))
// ===========================================================================

constant symbol rtrancl (r : τ ι) : τ ι;
constant symbol rtrancl_def (r : τ ι) :
  π (rtrancl r = lfp (Sigma (field r) (λ _, field r))
      (λ s, Un (id_rel (field r)) (rcomp r s)));

// ===========================================================================
// Transitive closure: r^+ = r O r^*
// ===========================================================================

constant symbol trancl (r : τ ι) : τ ι;
constant symbol trancl_def (r : τ ι) : π (trancl r = rcomp r (rtrancl r));

// ===========================================================================
// equiv(A,r) ≡ r ⊆ A*A ∧ refl(A,r) ∧ sym(r) ∧ trans(r)
// ===========================================================================

constant symbol equiv (A r : τ ι) : Prop;
constant symbol equiv_def (A r : τ ι) :
  π (equiv A r = (r ⊆ Sigma A (λ _, A) ∧ refl A r ∧ sym r ∧ trans r));

// ===========================================================================
// Helper: bnd_mono for the rtrancl operator
// ===========================================================================

// We need: bnd_mono(D, h) where D = Sigma(field(r), λ_. field(r))
// and h(s) = Un(id_rel(field(r)), rcomp(r,s))
// bnd_mono means: h(D) ⊆ D ∧ (∀W X. W ⊆ X → X ⊆ D → h(W) ⊆ h(X))

// Helper: fieldI1 — Pair(a,b) ∈ r → a ∈ field(r)
opaque symbol fieldI1 (a b r : τ ι) :
  π (Pair a b ∈ r) → π (a ∈ field r) ≔
begin
  assume a b r h;
  rewrite field_def;
  refine UnI1 a (domain r) (range r) (domainI a b r h)
end;

// Helper: fieldI2 — Pair(a,b) ∈ r → b ∈ field(r)
opaque symbol fieldI2 (a b r : τ ι) :
  π (Pair a b ∈ r) → π (b ∈ field r) ≔
begin
  assume a b r h;
  rewrite field_def;
  refine UnI2 b (domain r) (range r) (rangeI a b r h)
end;

// Private stand-in for Isabelle's fieldE (equalities.thy), missing upstream:
//   ⟦a ∈ field(r); ⋀x. ⟨a,x⟩∈ r ⟹ P; ⋀x. ⟨x,a⟩∈ r ⟹ P⟧ ⟹ P
private opaque symbol fieldE_h (a r : τ ι) (P : Prop) :
  π (a ∈ field r) → (Π (x : τ ι), π (Pair a x ∈ r) → π P) →
  (Π (x : τ ι), π (Pair x a ∈ r) → π P) → π P ≔
begin
  assume a r P h h1 h2;
  have h' : π (a ∈ Un (domain r) (range r))
    { refine ind_eq (eq_sym (field_def r)) (λ w, a ∈ w) h };
  refine ∨ₑ (UnE a (domain r) (range r) h') _ _
  { assume hd; refine ∃ₑ (domainE a r hd) _; assume x hx; refine h1 x hx }
  { assume hr; refine ∃ₑ (rangeE a r hr) _; assume x hx; refine h2 x hx }
end;

// Private stand-in for Isabelle's field_converse (equalities.thy), missing upstream:
//   field(converse(r)) = field(r)
private opaque symbol field_converse_h (r : τ ι) :
  π (field (converse r) = field r) ≔
begin
  assume r;
  refine subset_antisym (field (converse r)) (field r) _ _
  { assume a ha;
    refine fieldE_h a (converse r) (a ∈ field r) ha _ _
    { assume x hx; refine fieldI2 x a r (converseD a x r hx) }
    { assume x hx; refine fieldI1 a x r (converseD x a r hx) } }
  { assume a ha;
    refine fieldE_h a r (a ∈ field (converse r)) ha _ _
    { assume x hx; refine fieldI2 x a (converse r) (converseI a x r hx) }
    { assume x hx; refine fieldI1 a x (converse r) (converseI x a r hx) } }
end;

// relation(r) plumbing (Isabelle unfolds relation_def inline; the unfolding is
// isolated here so a change of relation_def's shape touches only these two).
private opaque symbol relationI_h (r : τ ι) :
  (Π (z : τ ι), π (z ∈ r) → π (`∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y)) →
  π (relation r) ≔
begin
  assume r h;
  rewrite relation_def;
  assume z hz;
  refine h z hz
end;

// Case analysis on a member of a relation: it is some ⟨x,y⟩.
private opaque symbol relation_pairE_h (p r : τ ι) (Q : τ ι → Prop) :
  π (relation r) → π (p ∈ r) →
  (Π (x y : τ ι), π (Pair x y ∈ r) → π (Q (Pair x y))) → π (Q p) ≔
begin
  assume p r Q hrel hp h;
  have hrel' : π (`∀ (z : τ ι), z ∈ r ⇒ `∃ (x : τ ι), `∃ (y : τ ι), z = Pair x y)
    { refine ind_eq (eq_sym (relation_def r)) (λ q, q) hrel };
  refine ∃ₑ (hrel' p hp) _;
  assume x hx;
  refine ∃ₑ hx _;
  assume y hy;
  have hpr : π (Pair x y ∈ r) { refine ind_eq (eq_sym hy) (λ w, w ∈ r) hp };
  rewrite hy;
  refine h x y hpr
end;

// Helper: id_rel membership — p ∈ id_rel(A) ⟷ ∃x∈A. p = Pair(x,x)
opaque symbol id_relI (a A : τ ι) :
  π (a ∈ A) → π (Pair a a ∈ id_rel A) ≔
begin
  assume a A h;
  refine RepFunI a A (λ x, Pair x x) h
end;

opaque symbol id_relE (p A : τ ι) :
  π (p ∈ id_rel A) → π (Bex A (λ x, p = Pair x x)) ≔
begin
  assume p A h;
  refine ∧ₑ₁ (RepFun_iff p A (λ x, Pair x x)) h
end;

// Helper: rcomp membership intro
opaque symbol rcompI (a b c r s : τ ι) :
  π (Pair a b ∈ s) → π (Pair b c ∈ r) →
  π (Pair a c ∈ rcomp r s) ≔
begin
  assume a b c r s hs hr;
  // rcomp r s = Collect(Sigma(domain(s), λ_. range(r)), λp. ∃y. Pair(fst(p),y) ∈ s ∧ Pair(y,snd(p)) ∈ r)
  // Need: Pair(a,c) ∈ Collect(Sigma(domain(s), λ_. range(r)), ...)
  rewrite rcomp_def;
  refine CollectI (Pair a c) (Sigma (domain s) (λ _, range r))
    (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) _ _
  { // Pair(a,c) ∈ Sigma(domain(s), λ_. range(r))
    refine SigmaI a c (domain s) (λ _, range r)
      (domainI a b s hs) (rangeI b c r hr) }
  { // ∃y. Pair(fst(Pair(a,c)), y) ∈ s ∧ Pair(y, snd(Pair(a,c))) ∈ r
    // fst(Pair(a,c)) = a, snd(Pair(a,c)) = c
    refine ∃ᵢ b _;
    apply ∧ᵢ
    { // Pair(fst(Pair(a,c)), b) ∈ s, i.e., Pair(a, b) ∈ s
      have hfst : π (fst (Pair a c) = a) { refine fst_conv a c };
      refine ind_eq hfst (λ z, Pair z b ∈ s) hs }
    { // Pair(b, snd(Pair(a,c))) ∈ r, i.e., Pair(b, c) ∈ r
      have hsnd : π (snd (Pair a c) = c) { refine snd_conv a c };
      refine ind_eq hsnd (λ z, Pair b z ∈ r) hr } }
end;

// Helper: rcomp membership elim
opaque symbol rcompE (p r s : τ ι) :
  π (p ∈ rcomp r s) →
  π (`∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) ≔
begin
  assume p r s h;
  have h' : π (p ∈ Collect (Sigma (domain s) (λ _, range r))
      (λ q, `∃ (y : τ ι), Pair (fst q) y ∈ s ∧ Pair y (snd q) ∈ r))
    { refine ind_eq (eq_sym (rcomp_def r s)) (λ z, p ∈ z) h };
  refine CollectD2 p (Sigma (domain s) (λ _, range r))
    (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) h'
end;

// Helper: rcomp elim for Pair — avoids fst/snd
opaque symbol rcompE_pair (u v r s : τ ι) :
  π (Pair u v ∈ rcomp r s) →
  π (`∃ (y : τ ι), Pair u y ∈ s ∧ Pair y v ∈ r) ≔
begin
  assume u v r s h;
  have hex : π (`∃ (y : τ ι), Pair (fst (Pair u v)) y ∈ s ∧ Pair y (snd (Pair u v)) ∈ r)
    { refine rcompE (Pair u v) r s h };
  refine ∃ₑ hex _;
  assume y hy;
  have hfst : π (fst (Pair u v) = u) { refine fst_conv u v };
  have hsnd : π (snd (Pair u v) = v) { refine snd_conv u v };
  have huy : π (Pair u y ∈ s)
    { refine ind_eq (eq_sym hfst) (λ z, Pair z y ∈ s) (∧ₑ₁ hy) };
  have hyv : π (Pair y v ∈ r)
    { refine ind_eq (eq_sym hsnd) (λ z, Pair y z ∈ r) (∧ₑ₂ hy) };
  refine ∃ᵢ y (∧ᵢ huy hyv)
end;

// Helper: Un subset monotonicity
opaque symbol Un_mono (A B C D : τ ι) :
  π (A ⊆ C) → π (B ⊆ D) → π (Un A B ⊆ Un C D) ≔
begin
  assume A B C D hAC hBD x hx;
  have hdisj : π (x ∈ A ∨ x ∈ B) { refine UnE x A B hx };
  refine ∨ₑ hdisj _ _
  { assume hA; refine UnI1 x C D (hAC x hA) }
  { assume hB; refine UnI2 x C D (hBD x hB) }
end;

// Helper: id_rel(A) ⊆ Sigma(A, λ_. A)
opaque symbol id_rel_subset (A : τ ι) :
  π (id_rel A ⊆ Sigma A (λ _, A)) ≔
begin
  assume A p hp;
  // p ∈ RepFun(A, λx. Pair(x,x)), so ∃x∈A. p = Pair(x,x)
  have hbex : π (Bex A (λ x, p = Pair x x))
    { refine ∧ₑ₁ (RepFun_iff p A (λ x, Pair x x)) hp };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hpeq : π (p = Pair x x) { refine ∧ₑ₂ hx };
  rewrite hpeq;
  refine SigmaI x x A (λ _, A) hxA hxA
end;

// Helper: rcomp(r,s) ⊆ Sigma(domain(s), λ_. range(r))
opaque symbol rcomp_subset (r s : τ ι) :
  π (rcomp r s ⊆ Sigma (domain s) (λ _, range r)) ≔
begin
  assume r s p hp;
  have hp' : π (p ∈ Collect (Sigma (domain s) (λ _, range r))
      (λ q, `∃ (y : τ ι), Pair (fst q) y ∈ s ∧ Pair y (snd q) ∈ r))
    { refine ind_eq (eq_sym (rcomp_def r s)) (λ z, p ∈ z) hp };
  refine CollectD1 p (Sigma (domain s) (λ _, range r))
    (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) hp'
end;

// Helper: domain and range monotonicity
opaque symbol domain_mono (r s : τ ι) :
  π (r ⊆ s) → π (domain r ⊆ domain s) ≔
begin
  assume r s hrs a ha;
  have hex : π (`∃ (y : τ ι), Pair a y ∈ r) { refine domainE a r ha };
  refine ∃ₑ hex _;
  assume y hy;
  refine domainI a y s (hrs (Pair a y) hy)
end;

opaque symbol range_mono (r s : τ ι) :
  π (r ⊆ s) → π (range r ⊆ range s) ≔
begin
  assume r s hrs b hb;
  have hex : π (`∃ (x : τ ι), Pair x b ∈ r) { refine rangeE b r hb };
  refine ∃ₑ hex _;
  assume x hx;
  refine rangeI x b s (hrs (Pair x b) hx)
end;

// Helper: Sigma monotonicity (in both components)
opaque symbol Sigma_mono (A C : τ ι) (B D : τ ι → τ ι) :
  π (A ⊆ C) → (Π (x : τ ι), π (x ∈ A) → π (B x ⊆ D x)) →
  π (Sigma A B ⊆ Sigma C D) ≔
begin
  assume A C B D hAC hBD p hp;
  have hbex : π (Bex A (λ x, Bex (B x) (λ y, p = Pair x y)))
    { refine SigmaE p A B hp };
  refine ∃ₑ hbex _;
  assume x hx;
  have hxA : π (x ∈ A) { refine ∧ₑ₁ hx };
  have hbex2 : π (Bex (B x) (λ y, p = Pair x y)) { refine ∧ₑ₂ hx };
  refine ∃ₑ hbex2 _;
  assume y hy;
  have hyB : π (y ∈ B x) { refine ∧ₑ₁ hy };
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  rewrite hpeq;
  refine SigmaI x y C D (hAC x hxA) (hBD x hxA y hyB)
end;

// Helper: rcomp monotonicity in second argument
opaque symbol rcomp_mono_right (r s t : τ ι) :
  π (s ⊆ t) → π (rcomp r s ⊆ rcomp r t) ≔
begin
  assume r s t hst p hp;
  rewrite rcomp_def;
  have hp' : π (p ∈ Collect (Sigma (domain s) (λ _, range r))
      (λ q, `∃ (y : τ ι), Pair (fst q) y ∈ s ∧ Pair y (snd q) ∈ r))
    { refine ind_eq (eq_sym (rcomp_def r s)) (λ z, p ∈ z) hp };
  have hpSig : π (p ∈ Sigma (domain s) (λ _, range r))
    { refine CollectD1 p (Sigma (domain s) (λ _, range r))
        (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) hp' };
  have hex : π (`∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r)
    { refine CollectD2 p (Sigma (domain s) (λ _, range r))
        (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) hp' };
  refine ∃ₑ hex _;
  assume y hy;
  have hys : π (Pair (fst p) y ∈ s) { refine ∧ₑ₁ hy };
  have hyr : π (Pair y (snd p) ∈ r) { refine ∧ₑ₂ hy };
  have hyt : π (Pair (fst p) y ∈ t) { refine hst (Pair (fst p) y) hys };
  refine CollectI p (Sigma (domain t) (λ _, range r))
    (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ t ∧ Pair y (snd p) ∈ r) _ _
  { // p ∈ Sigma(domain(t), λ_. range(r))
    // p ∈ Sigma(domain(s), λ_. range(r)) and domain(s) ⊆ domain(t)
    refine Sigma_mono (domain s) (domain t) (λ _, range r) (λ _, range r)
      (domain_mono s t hst) (λ x hx, subset_refl (range r)) p hpSig }
  { refine ∃ᵢ y (∧ᵢ hyt hyr) }
end;

// Helper: if s ⊆ Sigma(A, λ_. A), then rcomp(r,s) ⊆ Sigma(A, λ_. A)
// when r ⊆ Sigma(A, λ_. A) too.
// Actually we need: h(s) ⊆ D when s ⊆ D
// h(s) = Un(id_rel(field(r)), rcomp(r,s))
// We need h(D) ⊆ D, i.e., Un(id_rel(field(r)), rcomp(r,D)) ⊆ Sigma(field(r), λ_. field(r))

// Helper: rcomp(r,s) ⊆ Sigma(field(r), λ_. field(r)) when s ⊆ Sigma(field(r), λ_. field(r))
opaque symbol rcomp_field_sub (r s : τ ι) :
  π (s ⊆ Sigma (field r) (λ _, field r)) →
  π (rcomp r s ⊆ Sigma (field r) (λ _, field r)) ≔
begin
  assume r s hsub p hp;
  have hex : π (`∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r)
    { refine rcompE p r s hp };
  refine ∃ₑ hex _;
  assume y hy;
  have hfs : π (Pair (fst p) y ∈ s) { refine ∧ₑ₁ hy };
  have hyr : π (Pair y (snd p) ∈ r) { refine ∧ₑ₂ hy };
  // fst(p) ∈ field(r): Pair(fst(p),y) ∈ s ⊆ Sigma(field(r),...), so fst(p) ∈ field(r)
  // Actually fst(p) is in domain(s) which is ⊆ field(r) via hsub
  // snd(p) ∈ field(r): Pair(y,snd(p)) ∈ r, so snd(p) ∈ field(r) by fieldI2
  // But we need p = Pair(fst(p),snd(p)) and p ∈ Sigma(domain(s), λ_. range(r))
  have hp' : π (p ∈ Collect (Sigma (domain s) (λ _, range r))
      (λ q, `∃ (y : τ ι), Pair (fst q) y ∈ s ∧ Pair y (snd q) ∈ r))
    { refine ind_eq (eq_sym (rcomp_def r s)) (λ z, p ∈ z) hp };
  have hpSig : π (p ∈ Sigma (domain s) (λ _, range r))
    { refine CollectD1 p (Sigma (domain s) (λ _, range r))
        (λ p, `∃ (y : τ ι), Pair (fst p) y ∈ s ∧ Pair y (snd p) ∈ r) hp' };
  // p ∈ Sigma(domain(s), λ_. range(r)), so ∃a∈domain(s). ∃b∈range(r). p = Pair(a,b)
  have hbex : π (Bex (domain s) (λ a, Bex (range r) (λ b, p = Pair a b)))
    { refine SigmaE p (domain s) (λ _, range r) hpSig };
  refine ∃ₑ hbex _;
  assume a ha;
  have hadom : π (a ∈ domain s) { refine ∧ₑ₁ ha };
  have hbex2 : π (Bex (range r) (λ b, p = Pair a b)) { refine ∧ₑ₂ ha };
  refine ∃ₑ hbex2 _;
  assume b hb;
  have hbran : π (b ∈ range r) { refine ∧ₑ₁ hb };
  have hpeq : π (p = Pair a b) { refine ∧ₑ₂ hb };
  rewrite hpeq;
  // a ∈ domain(s), so ∃w. Pair(a,w) ∈ s ⊆ Sigma(field(r),...), so a ∈ field(r)
  have haex : π (`∃ (w : τ ι), Pair a w ∈ s) { refine domainE a s hadom };
  refine ∃ₑ haex _;
  assume w hw;
  // Pair(a,w) ∈ s ⊆ Sigma(field(r),...), so via SigmaE we get a ∈ field(r)
  have hawS : π (Pair a w ∈ Sigma (field r) (λ _, field r)) { refine hsub (Pair a w) hw };
  have hbexS : π (Bex (field r) (λ x, Bex (field r) (λ y, Pair a w = Pair x y)))
    { refine SigmaE (Pair a w) (field r) (λ _, field r) hawS };
  refine ∃ₑ hbexS _;
  assume x hx;
  have hxf : π (x ∈ field r) { refine ∧ₑ₁ hx };
  have hrest : π (Bex (field r) (λ y, Pair a w = Pair x y)) { refine ∧ₑ₂ hx };
  refine ∃ₑ hrest _;
  assume x2 hx2;
  have hx2f : π (x2 ∈ field r) { refine ∧ₑ₁ hx2 };
  have hpeq2 : π (Pair a w = Pair x x2) { refine ∧ₑ₂ hx2 };
  have hax : π (a = x) { refine Pair_inject1 a w x x2 hpeq2 };
  have hafield : π (a ∈ field r)
    { refine ind_eq hax (λ z, z ∈ field r) hxf };
  // b ∈ range(r), so ∃v. Pair(v,b) ∈ r, so b ∈ field(r) by fieldI2
  have hbex3 : π (`∃ (v : τ ι), Pair v b ∈ r) { refine rangeE b r hbran };
  refine ∃ₑ hbex3 _;
  assume v hv;
  have hbfield : π (b ∈ field r) { refine fieldI2 v b r hv };
  refine SigmaI a b (field r) (λ _, field r) hafield hbfield
end;

// The bnd_mono property for our operator
opaque symbol rtrancl_bnd_mono (r : τ ι) :
  π (bnd_mono (Sigma (field r) (λ _, field r))
              (λ s, Un (id_rel (field r)) (rcomp r s))) ≔
begin
  assume r;
  rewrite bnd_mono_def;
  apply ∧ᵢ
  { // h(D) ⊆ D: Un(id_rel(field(r)), rcomp(r,D)) ⊆ Sigma(field(r), λ_. field(r))
    assume p hp;
    have hdisj : π (p ∈ id_rel (field r) ∨ p ∈ rcomp r (Sigma (field r) (λ _, field r)))
      { refine UnE p (id_rel (field r)) (rcomp r (Sigma (field r) (λ _, field r))) hp };
    refine ∨ₑ hdisj _ _
    { assume hid; refine id_rel_subset (field r) p hid }
    { assume hrc; refine rcomp_field_sub r (Sigma (field r) (λ _, field r))
        (subset_refl (Sigma (field r) (λ _, field r))) p hrc } }
  { // Monotonicity: W ⊆ X → X ⊆ D → h(W) ⊆ h(X)
    assume W X hWX hXD;
    refine Un_mono (id_rel (field r)) (rcomp r W) (id_rel (field r)) (rcomp r X)
      (subset_refl (id_rel (field r))) (rcomp_mono_right r W X hWX) }
end;

// ===========================================================================
// Key theorems
// ===========================================================================

// 1. rtrancl is a subset of field(r) × field(r)
opaque symbol rtrancl_type (r : τ ι) :
  π (rtrancl r ⊆ Sigma (field r) (λ _, field r)) ≔
begin
  assume r;
  rewrite rtrancl_def;
  refine lfp_subset (Sigma (field r) (λ _, field r))
    (λ s, Un (id_rel (field r)) (rcomp r s))
end;

// rtrancl_unfold (Isabelle): r^* = id(field(r)) ∪ (r O r^*)
opaque symbol rtrancl_unfold (r : τ ι) :
  π (rtrancl r = Un (id_rel (field r)) (rcomp r (rtrancl r))) ≔
begin
  assume r;
  rewrite rtrancl_def;
  refine lfp_unfold (Sigma (field r) (λ _, field r))
    (λ s, Un (id_rel (field r)) (rcomp r s)) (rtrancl_bnd_mono r)
end;

// 3. Reflexivity: if a ∈ field(r) then Pair(a,a) ∈ r^*
opaque symbol rtrancl_refl (a : τ ι) (r : τ ι) :
  π (a ∈ field r) → π (Pair a a ∈ rtrancl r) ≔
begin
  assume a r haf;
  have hunfold : π (rtrancl r = Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine rtrancl_unfold r };
  have hid : π (Pair a a ∈ id_rel (field r))
    { refine id_relI a (field r) haf };
  have hun : π (Pair a a ∈ Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine UnI1 (Pair a a) (id_rel (field r)) (rcomp r (rtrancl r)) hid };
  refine ind_eq hunfold (λ z, Pair a a ∈ z) hun
end;

// 2. r ⊆ r^*: the original relation is contained in its rtrancl
opaque symbol r_into_rtrancl (a b : τ ι) (r : τ ι) :
  π (Pair a b ∈ r) → π (Pair a b ∈ rtrancl r) ≔
begin
  assume a b r hab;
  // rtrancl(r) = h(rtrancl(r)) = Un(id_rel(field(r)), rcomp(r, rtrancl(r)))
  have hunfold : π (rtrancl r = Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine rtrancl_unfold r };
  // Pair(a,b) ∈ rcomp(r, rtrancl(r)) via y=a:
  // Pair(a,a) ∈ rtrancl(r) and Pair(a,b) ∈ r
  have haa : π (Pair a a ∈ rtrancl r)
    { refine rtrancl_refl a r (fieldI1 a b r hab) };
  have hrc : π (Pair a b ∈ rcomp r (rtrancl r))
    { refine rcompI a a b r (rtrancl r) haa hab };
  have hun : π (Pair a b ∈ Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine UnI2 (Pair a b) (id_rel (field r)) (rcomp r (rtrancl r)) hrc };
  refine ind_eq hunfold (λ z, Pair a b ∈ z) hun
end;

// Helper: rtrancl_step — Pair(a,y) ∈ r^* and Pair(y,b) ∈ r implies Pair(a,b) ∈ r^*
// This follows from: Pair(a,b) ∈ rcomp(r, rtrancl(r)) ⊆ h(rtrancl(r)) = rtrancl(r)
opaque symbol rtrancl_step (a y b : τ ι) (r : τ ι) :
  π (Pair a y ∈ rtrancl r) → π (Pair y b ∈ r) → π (Pair a b ∈ rtrancl r) ≔
begin
  assume a y b r hay hyb;
  have hunfold : π (rtrancl r = Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine rtrancl_unfold r };
  have hrc : π (Pair a b ∈ rcomp r (rtrancl r))
    { refine rcompI a y b r (rtrancl r) hay hyb };
  have hun : π (Pair a b ∈ Un (id_rel (field r)) (rcomp r (rtrancl r)))
    { refine UnI2 (Pair a b) (id_rel (field r)) (rcomp r (rtrancl r)) hrc };
  refine ind_eq hunfold (λ z, Pair a b ∈ z) hun
end;

// rtrancl_into_rtrancl: ⟦⟨a,b⟩ ∈ r^*; ⟨b,c⟩ ∈ r⟧ ⟹ ⟨a,c⟩ ∈ r^*
opaque symbol rtrancl_into_rtrancl (a b c r : τ ι) :
  π (Pair a b ∈ rtrancl r) → π (Pair b c ∈ r) → π (Pair a c ∈ rtrancl r) ≔
begin
  assume a b c r hab hbc;
  refine rtrancl_step a b c r hab hbc
end;

// r_subset_rtrancl: relation(r) ⟹ r ⊆ r^*
opaque symbol r_subset_rtrancl (r : τ ι) :
  π (relation r) → π (r ⊆ rtrancl r) ≔
begin
  assume r hrel p hp;
  refine relation_pairE_h p r (λ q, q ∈ rtrancl r) hrel hp _;
  assume x y hxy;
  refine r_into_rtrancl x y r hxy
end;

// relation_rtrancl: relation(r^*)
opaque symbol relation_rtrancl (r : τ ι) : π (relation (rtrancl r)) ≔
begin
  assume r;
  refine relationI_h (rtrancl r) _;
  assume z hz;
  refine Sigma_pairE_h z (field r) (λ _, field r)
    (λ q, `∃ (x : τ ι), `∃ (y : τ ι), q = Pair x y) (rtrancl_type r z hz) _;
  assume x y hx hy;
  refine ∃ᵢ x (∃ᵢ y (eq_refl (Pair x y)))
end;

// rtrancl_field: field(r^*) = field(r)
opaque symbol rtrancl_field (r : τ ι) : π (field (rtrancl r) = field r) ≔
begin
  assume r;
  refine subset_antisym (field (rtrancl r)) (field r) _ _
  { assume a ha;
    refine fieldE_h a (rtrancl r) (a ∈ field r) ha _ _
    { assume x hx;
      refine SigmaD1_h a x (field r) (λ _, field r) (rtrancl_type r (Pair a x) hx) }
    { assume x hx;
      refine SigmaD2_h x a (field r) (λ _, field r) (rtrancl_type r (Pair x a) hx) } }
  { assume a ha;
    refine fieldE_h a r (a ∈ field (rtrancl r)) ha _ _
    { assume x hx; refine fieldI1 a x (rtrancl r) (r_into_rtrancl a x r hx) }
    { assume x hx; refine fieldI2 x a (rtrancl r) (r_into_rtrancl x a r hx) } }
end;

// rtrancl_full_induct (standard induction rule):
//   ⟦⟨a,b⟩ ∈ r^*; ⋀x. x ∈ field(r) ⟹ P(⟨x,x⟩);
//    ⋀x y z.⟦P(⟨x,y⟩); ⟨x,y⟩: r^*; ⟨y,z⟩: r⟧ ⟹ P(⟨x,z⟩)⟧ ⟹ P(⟨a,b⟩)
opaque symbol rtrancl_full_induct (a b r : τ ι) (P : τ ι → Prop) :
  π (Pair a b ∈ rtrancl r) →
  (Π (x : τ ι), π (x ∈ field r) → π (P (Pair x x))) →
  (Π (x y z : τ ι), π (P (Pair x y)) → π (Pair x y ∈ rtrancl r) →
     π (Pair y z ∈ r) → π (P (Pair x z))) →
  π (P (Pair a b)) ≔
begin
  assume a b r P hab hbase hstep;
  have hab' : π (Pair a b ∈ lfp (Sigma (field r) (λ _, field r))
                                (λ s, Un (id_rel (field r)) (rcomp r s)))
    { refine ind_eq (eq_sym (rtrancl_def r)) (λ w, Pair a b ∈ w) hab };
  refine induct (Sigma (field r) (λ _, field r)) (Pair a b)
    (λ s, Un (id_rel (field r)) (rcomp r s)) P hab' (rtrancl_bnd_mono r) _;
  assume p hp;
  have hp' : π (p ∈ Un (id_rel (field r))
      (rcomp r (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P)))
    { refine hp };
  refine ∨ₑ (UnE p (id_rel (field r)) (rcomp r (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P)) hp') _ _
  { // p = ⟨x,x⟩ with x ∈ field(r)
    assume hid;
    refine ∃ₑ (id_relE p (field r) hid) _;
    assume x hx;
    rewrite (∧ₑ₂ hx);
    refine hbase x (∧ₑ₁ hx) }
  { // p ∈ r O {q ∈ r^*. P(q)}
    assume hrc;
    have hpS : π (p ∈ Sigma (domain (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P)) (λ _, range r))
      { refine rcomp_subset r (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P) p hrc };
    refine Sigma_pairE_h p (domain (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P)) (λ _, range r)
      (λ q, q ∈ rcomp r (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P) ⇒ P q) hpS _ hrc;
    assume u v hu hv huv;
    refine ∃ₑ (rcompE_pair u v r (Collect (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P) huv) _;
    assume y hy;
    have huyL : π (Pair u y ∈ lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s)))
      { refine CollectD1 (Pair u y) (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P (∧ₑ₁ hy) };
    have hPuy : π (P (Pair u y))
      { refine CollectD2 (Pair u y) (lfp (Sigma (field r) (λ _, field r))
                             (λ s, Un (id_rel (field r)) (rcomp r s))) P (∧ₑ₁ hy) };
    have huyR : π (Pair u y ∈ rtrancl r)
      { refine ind_eq (rtrancl_def r) (λ w, Pair u y ∈ w) huyL };
    refine hstep u y v hPuy huyR (∧ₑ₂ hy) }
end;

// rtrancl_induct (nice induction rule):
//   ⟦⟨a,b⟩ ∈ r^*; P(a); ⋀y z.⟦⟨a,y⟩ ∈ r^*; ⟨y,z⟩ ∈ r; P(y)⟧ ⟹ P(z)⟧ ⟹ P(b)
opaque symbol rtrancl_induct (a b r : τ ι) (P : τ ι → Prop) :
  π (Pair a b ∈ rtrancl r) → π (P a) →
  (Π (y z : τ ι), π (Pair a y ∈ rtrancl r) → π (Pair y z ∈ r) → π (P y) → π (P z)) →
  π (P b) ≔
begin
  assume a b r P hab ha hstep;
  have hQ : π (`∀ (v : τ ι), Pair a b = Pair a v ⇒ P v)
    { refine rtrancl_full_induct a b r (λ p, `∀ (v : τ ι), p = Pair a v ⇒ P v) hab _ _
      { assume x hx v hxv;
        have hxa : π (x = a) { refine Pair_inject1 x x a v hxv };
        have hxv' : π (x = v) { refine Pair_inject2 x x a v hxv };
        rewrite left hxv';
        rewrite hxa;
        refine ha }
      { assume x y z hQxy hxy hyz v hxzv;
        have hxa : π (x = a) { refine Pair_inject1 x z a v hxzv };
        have hzv : π (z = v) { refine Pair_inject2 x z a v hxzv };
        have hPy : π (P y) { refine hQxy y _; rewrite hxa; reflexivity };
        have hay : π (Pair a y ∈ rtrancl r)
          { refine ind_eq (eq_sym hxa) (λ w, Pair w y ∈ rtrancl r) hxy };
        rewrite left hzv;
        refine hstep y z hay hyz hPy } };
  refine hQ b (eq_refl (Pair a b))
end;

// rtrancl_mono: r<=s ⟹ r^* ⊆ s^*
opaque symbol rtrancl_mono (r s : τ ι) :
  π (r ⊆ s) → π (rtrancl r ⊆ rtrancl s) ≔
begin
  assume r s hrs p hp;
  refine Sigma_pairE_h p (field r) (λ _, field r)
    (λ q, q ∈ rtrancl r ⇒ q ∈ rtrancl s) (rtrancl_type r p hp) _ hp;
  assume a b ha hb hab;
  refine rtrancl_full_induct a b r (λ q, q ∈ rtrancl s) hab _ _
  { assume x hx;
    refine rtrancl_refl x s _;
    refine fieldE_h x r (x ∈ field s) hx _ _
    { assume w hw; refine fieldI1 x w s (hrs (Pair x w) hw) }
    { assume w hw; refine fieldI2 w x s (hrs (Pair w x) hw) } }
  { assume x y z hxy hxyr hyz;
    refine rtrancl_into_rtrancl x y z s hxy (hrs (Pair y z) hyz) }
end;

// 4. Transitivity of r^*
// Proof by lfp_lowerbound. Fix a. Define
// T = Collect(D, λp. ∀x y. p = Pair(x,y) → Pair(a,x) ∈ r^* → Pair(a,y) ∈ r^*)
// This avoids fst/snd which don't reduce computationally.
opaque symbol trans_rtrancl (r : τ ι) : π (trans (rtrancl r)) ≔
begin
  assume r;
  rewrite trans_def;
  assume a b c hab hbc;
  // Define the predicate P(p) ≡ ∀x y. p = Pair(x,y) → Pair(a,x) ∈ r^* → Pair(a,y) ∈ r^*
  // T = Collect(D, P) where D = Sigma(field(r), λ_. field(r))
  // T ⊆ D is clear.
  have hTD : π (Collect (Sigma (field r) (λ _, field r))
      (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
    ⊆ Sigma (field r) (λ _, field r))
    { assume p hp;
      refine CollectD1 p (Sigma (field r) (λ _, field r))
        (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r) hp };
  // h(T) ⊆ T
  have hhT : π (Un (id_rel (field r)) (rcomp r
      (Collect (Sigma (field r) (λ _, field r))
        (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)))
    ⊆ Collect (Sigma (field r) (λ _, field r))
      (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
    { assume p hp;
      have hdisj : π (p ∈ id_rel (field r) ∨ p ∈ rcomp r
          (Collect (Sigma (field r) (λ _, field r))
            (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)))
        { refine UnE p (id_rel (field r)) (rcomp r
            (Collect (Sigma (field r) (λ _, field r))
              (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))) hp };
      refine ∨ₑ hdisj _ _
      { // Case: p ∈ id_rel(field(r))
        assume hid;
        have hpD : π (p ∈ Sigma (field r) (λ _, field r))
          { refine id_rel_subset (field r) p hid };
        have hpred : π (`∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
          { assume x y hpeq hax;
            // p ∈ id_rel(field(r)) means p = Pair(w,w) for some w
            have hbex : π (Bex (field r) (λ w, p = Pair w w)) { refine id_relE p (field r) hid };
            refine ∃ₑ hbex _;
            assume w hw;
            have hwf : π (w ∈ field r) { refine ∧ₑ₁ hw };
            have hpw : π (p = Pair w w) { refine ∧ₑ₂ hw };
            // p = Pair(w,w) and p = Pair(x,y), so x = w and y = w
            have hpxy : π (Pair w w = Pair x y)
              { refine ind_eq (eq_sym hpw) (λ z, z = Pair x y) hpeq };
            have hwx : π (w = x) { refine Pair_inject1 w w x y hpxy };
            have hwy : π (w = y) { refine Pair_inject2 w w x y hpxy };
            // x = w = y, so Pair(a,y) = Pair(a,x) ∈ r^*
            have hxy : π (x = y)
              { refine ind_eq (eq_sym hwx) (λ z, z = y) hwy };
            refine ind_eq (eq_sym hxy) (λ z, Pair a z ∈ rtrancl r) hax };
        refine CollectI p (Sigma (field r) (λ _, field r))
          (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
          hpD hpred }
      { // Case: p ∈ rcomp(r, T)
        assume hrc;
        // p ∈ D via rcomp_field_sub
        have hpD : π (p ∈ Sigma (field r) (λ _, field r))
          { refine rcomp_field_sub r
              (Collect (Sigma (field r) (λ _, field r))
                (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
              hTD p hrc };
        // Decompose p via SigmaE to avoid fst/snd
        have hpbex : π (Bex (field r) (λ u, Bex (field r) (λ v, p = Pair u v)))
          { refine SigmaE p (field r) (λ _, field r) hpD };
        refine ∃ₑ hpbex _;
        assume u hu;
        have huf : π (u ∈ field r) { refine ∧ₑ₁ hu };
        have hvbex : π (Bex (field r) (λ v, p = Pair u v)) { refine ∧ₑ₂ hu };
        refine ∃ₑ hvbex _;
        assume v hv;
        have hvf : π (v ∈ field r) { refine ∧ₑ₁ hv };
        have hpuv : π (p = Pair u v) { refine ∧ₑ₂ hv };
        // Transport hrc: Pair(u,v) ∈ rcomp(r,T)
        have hrcuv : π (Pair u v ∈ rcomp r (Collect (Sigma (field r) (λ _, field r))
            (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)))
          { refine ind_eq (eq_sym hpuv) (λ z, z ∈ rcomp r (Collect (Sigma (field r) (λ _, field r))
              (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))) hrc };
        // Use rcompE_pair to avoid fst/snd
        have hex : π (`∃ (m : τ ι), Pair u m ∈ Collect (Sigma (field r) (λ _, field r))
            (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
          ∧ Pair m v ∈ r)
          { refine rcompE_pair u v r (Collect (Sigma (field r) (λ _, field r))
              (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)) hrcuv };
        // Build the predicate for p
        have hpred : π (`∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
          { assume x y hpeq hax;
            refine ∃ₑ hex _;
            assume m hm;
            have humT : π (Pair u m ∈ Collect (Sigma (field r) (λ _, field r))
                (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
              { refine ∧ₑ₁ hm };
            have hmv : π (Pair m v ∈ r) { refine ∧ₑ₂ hm };
            // IH from humT: ∀x' y'. Pair(u,m) = Pair(x',y') → Pair(a,x') ∈ r^* → Pair(a,y') ∈ r^*
            have hih : π (`∀ (x1 : τ ι), `∀ (y1 : τ ι),
                Pair u m = Pair x1 y1 ⇒ Pair a x1 ∈ rtrancl r ⇒ Pair a y1 ∈ rtrancl r)
              { refine CollectD2 (Pair u m) (Sigma (field r) (λ _, field r))
                  (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
                  humT };
            // Apply hih with u, m: Pair(u,m) = Pair(u,m) by refl
            // Gives: Pair(a,u) ∈ r^* → Pair(a,m) ∈ r^*
            // We need Pair(a,u) ∈ r^*:
            // p = Pair(u,v) and p = Pair(x,y), so u = x and v = y
            have hpuv_xy : π (Pair u v = Pair x y)
              { refine ind_eq (eq_sym hpuv) (λ z, z = Pair x y) hpeq };
            have hux : π (u = x) { refine Pair_inject1 u v x y hpuv_xy };
            have hvy : π (v = y) { refine Pair_inject2 u v x y hpuv_xy };
            // Pair(a,u) ∈ r^* since u = x and hax: Pair(a,x) ∈ r^*
            have hau : π (Pair a u ∈ rtrancl r)
              { refine ind_eq hux (λ z, Pair a z ∈ rtrancl r) hax };
            // Pair(a,m) ∈ r^* by IH
            have ham : π (Pair a m ∈ rtrancl r)
              { refine hih u m (eq_refl (Pair u m)) hau };
            // Pair(m,v) ∈ r, so Pair(a,v) ∈ r^* by rtrancl_step
            have hav : π (Pair a v ∈ rtrancl r)
              { refine rtrancl_step a m v r ham hmv };
            // v = y, so Pair(a,y) ∈ r^*
            refine ind_eq (eq_sym hvy) (λ z, Pair a z ∈ rtrancl r) hav };
        refine CollectI p (Sigma (field r) (λ _, field r))
          (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
          hpD hpred } };
  // Now use lfp_lowerbound to get lfp(D,h) ⊆ T (rtrancl unfolded on the left
  // only — T keeps its rtrancl occurrences)
  have hlb : π (lfp (Sigma (field r) (λ _, field r))
                    (λ s, Un (id_rel (field r)) (rcomp r s))
    ⊆ Collect (Sigma (field r) (λ _, field r))
      (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
    { refine lfp_lowerbound (Sigma (field r) (λ _, field r))
        (Collect (Sigma (field r) (λ _, field r))
          (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
        (λ s, Un (id_rel (field r)) (rcomp r s)) hhT hTD };
  // Pair(b,c) ∈ rtrancl(r) = lfp(D,h) ⊆ T
  have hbc0 : π (Pair b c ∈ lfp (Sigma (field r) (λ _, field r))
                                (λ s, Un (id_rel (field r)) (rcomp r s)))
    { refine ind_eq (eq_sym (rtrancl_def r)) (λ w, Pair b c ∈ w) hbc };
  have hbcT : π (Pair b c ∈ Collect (Sigma (field r) (λ _, field r))
      (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r))
    { refine hlb (Pair b c) hbc0 };
  // Extract: Pair(b,c) = Pair(b,c) → Pair(a,b) ∈ r^* → Pair(a,c) ∈ r^*
  have hpred : π (`∀ (x : τ ι), `∀ (y : τ ι), Pair b c = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r)
    { refine CollectD2 (Pair b c) (Sigma (field r) (λ _, field r))
        (λ p, `∀ (x : τ ι), `∀ (y : τ ι), p = Pair x y ⇒ Pair a x ∈ rtrancl r ⇒ Pair a y ∈ rtrancl r) hbcT };
  refine hpred b c (eq_refl (Pair b c)) hab
end;

// rtrancl_trans (lemmas = trans_rtrancl [THEN transD]):
//   ⟦⟨a,b⟩ ∈ r^*; ⟨b,c⟩ ∈ r^*⟧ ⟹ ⟨a,c⟩ ∈ r^*
opaque symbol rtrancl_trans (a b c r : τ ι) :
  π (Pair a b ∈ rtrancl r) → π (Pair b c ∈ rtrancl r) → π (Pair a c ∈ rtrancl r) ≔
begin
  assume a b c r hab hbc;
  refine transD (rtrancl r) a b c (trans_rtrancl r) hab hbc
end;

// rtranclE: ⟦⟨a,b⟩ ∈ r^*; (a=b) ⟹ P; ⋀y.⟦⟨a,y⟩ ∈ r^*; ⟨y,b⟩ ∈ r⟧ ⟹ P⟧ ⟹ P
opaque symbol rtranclE (a b r : τ ι) (P : Prop) :
  π (Pair a b ∈ rtrancl r) → (π (a = b) → π P) →
  (Π (y : τ ι), π (Pair a y ∈ rtrancl r) → π (Pair y b ∈ r) → π P) → π P ≔
begin
  assume a b r P hab h1 h2;
  have hd : π (a = b ∨ `∃ (y : τ ι), Pair a y ∈ rtrancl r ∧ Pair y b ∈ r)
    { refine rtrancl_induct a b r
        (λ z, a = z ∨ `∃ (y : τ ι), Pair a y ∈ rtrancl r ∧ Pair y z ∈ r) hab _ _
      { refine ∨ᵢ₁ (eq_refl a) }
      { assume y z hay hyz hPy;
        refine ∨ᵢ₂ (∃ᵢ y (∧ᵢ hay hyz)) } };
  refine ∨ₑ hd _ _
  { assume he; refine h1 he }
  { assume hex;
    refine ∃ₑ hex _;
    assume y hy;
    refine h2 y (∧ₑ₁ hy) (∧ₑ₂ hy) }
end;

// 5. r ⊆ r^+
// trancl(r) = rcomp(r, rtrancl(r)) = {Pair(x,z) | ∃y. Pair(x,y) ∈ rtrancl(r) ∧ Pair(y,z) ∈ r}
// For Pair(a,b) ∈ r: take y=a, need Pair(a,a) ∈ rtrancl(r) and Pair(a,b) ∈ r
opaque symbol r_into_trancl (a b : τ ι) (r : τ ι) :
  π (Pair a b ∈ r) → π (Pair a b ∈ trancl r) ≔
begin
  assume a b r hab;
  // trancl(r) = rcomp(r, rtrancl(r))
  // Need: Pair(a,b) ∈ rcomp(r, rtrancl(r))
  // i.e., ∃y. Pair(a,y) ∈ rtrancl(r) ∧ Pair(y,b) ∈ r
  // Take y = a: Pair(a,a) ∈ rtrancl(r) [by rtrancl_refl] ∧ Pair(a,b) ∈ r ✓
  have haa : π (Pair a a ∈ rtrancl r)
    { refine rtrancl_refl a r (fieldI1 a b r hab) };
  rewrite trancl_def;
  refine rcompI a a b r (rtrancl r) haa hab
end;

// 6. Transitivity of r^+
// trans(trancl(r)): Pair(x,y) ∈ trancl(r) → Pair(y,z) ∈ trancl(r) → Pair(x,z) ∈ trancl(r)
// trancl(r) = rcomp(r, rtrancl(r))
// Pair(x,y) ∈ trancl(r): ∃u. Pair(x,u) ∈ rtrancl(r) ∧ Pair(u,y) ∈ r
// Pair(y,z) ∈ trancl(r): ∃v. Pair(y,v) ∈ rtrancl(r) ∧ Pair(v,z) ∈ r
// Need Pair(x,z) ∈ trancl(r), i.e., ∃w. Pair(x,w) ∈ rtrancl(r) ∧ Pair(w,z) ∈ r
// Take w = v. Need Pair(x,v) ∈ rtrancl(r) and Pair(v,z) ∈ r.
// Pair(v,z) ∈ r ✓
// Pair(x,v) ∈ rtrancl(r): by transitivity of rtrancl:
//   Pair(x,u) ∈ rtrancl(r), Pair(u,y) ∈ r → Pair(u,y) ∈ rtrancl(r),
//   Pair(y,v) ∈ rtrancl(r)
//   So Pair(x,y) ∈ rtrancl(r) (via trans) then Pair(x,v) ∈ rtrancl(r) (via trans)
opaque symbol trans_trancl (r : τ ι) : π (trans (trancl r)) ≔
begin
  assume r;
  rewrite trans_def;
  assume x y z hxy hyz;
  rewrite trancl_def;
  // hxy : Pair(x,y) ∈ trancl(r) = rcomp(r, rtrancl(r))
  // hyz : Pair(y,z) ∈ trancl(r) = rcomp(r, rtrancl(r))
  have hxy' : π (Pair x y ∈ rcomp r (rtrancl r))
    { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair x y ∈ w) hxy };
  have hyz' : π (Pair y z ∈ rcomp r (rtrancl r))
    { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair y z ∈ w) hyz };
  // Decompose: ∃u. Pair(x,u) ∈ rtrancl(r) ∧ Pair(u,y) ∈ r
  have hxu : π (`∃ (u : τ ι), Pair x u ∈ rtrancl r ∧ Pair u y ∈ r)
    { refine rcompE_pair x y r (rtrancl r) hxy' };
  // ∃v. Pair(y,v) ∈ rtrancl(r) ∧ Pair(v,z) ∈ r
  have hyv : π (`∃ (v : τ ι), Pair y v ∈ rtrancl r ∧ Pair v z ∈ r)
    { refine rcompE_pair y z r (rtrancl r) hyz' };
  refine ∃ₑ hxu _;
  assume u hu;
  have hxu_rt : π (Pair x u ∈ rtrancl r) { refine ∧ₑ₁ hu };
  have huy_r : π (Pair u y ∈ r) { refine ∧ₑ₂ hu };
  refine ∃ₑ hyv _;
  assume v hv;
  have hyv_rt : π (Pair y v ∈ rtrancl r) { refine ∧ₑ₁ hv };
  have hvz_r : π (Pair v z ∈ r) { refine ∧ₑ₂ hv };
  // Pair(x,y) ∈ rtrancl(r) by rtrancl_step(x,u,y): Pair(x,u) ∈ r^* ∧ Pair(u,y) ∈ r
  have hxy_rt : π (Pair x y ∈ rtrancl r)
    { refine rtrancl_step x u y r hxu_rt huy_r };
  // Pair(x,v) ∈ rtrancl(r) by trans_rtrancl: Pair(x,y) ∈ r^* ∧ Pair(y,v) ∈ r^*
  have hxv_rt : π (Pair x v ∈ rtrancl r)
    { refine transD (rtrancl r) x y v (trans_rtrancl r) hxy_rt hyv_rt };
  // Pair(x,z) ∈ trancl(r) = rcomp(r,rtrancl(r)) via witness v
  refine rcompI x v z r (rtrancl r) hxv_rt hvz_r
end;

// trans_on_trancl (lemmas = trans_trancl [THEN trans_imp_trans_on]): trans[A](r^+)
opaque symbol trans_on_trancl (A r : τ ι) : π (trans_on A (trancl r)) ≔
begin
  assume A r;
  refine trans_imp_trans_on (trancl r) A (trans_trancl r)
end;

// trancl_trans (lemmas = trans_trancl [THEN transD]):
//   ⟦⟨a,b⟩ ∈ r^+; ⟨b,c⟩ ∈ r^+⟧ ⟹ ⟨a,c⟩ ∈ r^+
opaque symbol trancl_trans (a b c r : τ ι) :
  π (Pair a b ∈ trancl r) → π (Pair b c ∈ trancl r) → π (Pair a c ∈ trancl r) ≔
begin
  assume a b c r hab hbc;
  refine transD (trancl r) a b c (trans_trancl r) hab hbc
end;

// 7. r^+ ⊆ r^*
// trancl(r) = rcomp(r, rtrancl(r))
// Pair(a,b) ∈ rcomp(r, rtrancl(r)): ∃y. Pair(a,y) ∈ rtrancl(r) ∧ Pair(y,b) ∈ r
// Pair(y,b) ∈ r → Pair(y,b) ∈ rtrancl(r) (by r_into_rtrancl)
// Pair(a,y) ∈ rtrancl(r) and Pair(y,b) ∈ rtrancl(r) → Pair(a,b) ∈ rtrancl(r) (by trans_rtrancl)
opaque symbol trancl_into_rtrancl (a b : τ ι) (r : τ ι) :
  π (Pair a b ∈ trancl r) → π (Pair a b ∈ rtrancl r) ≔
begin
  assume a b r hab;
  // hab : Pair(a,b) ∈ trancl(r); unfold to rcomp(r, rtrancl(r))
  have hab' : π (Pair a b ∈ rcomp r (rtrancl r))
    { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair a b ∈ w) hab };
  have hex : π (`∃ (y : τ ι), Pair a y ∈ rtrancl r ∧ Pair y b ∈ r)
    { refine rcompE_pair a b r (rtrancl r) hab' };
  refine ∃ₑ hex _;
  assume y hy;
  have hay : π (Pair a y ∈ rtrancl r) { refine ∧ₑ₁ hy };
  have hyb : π (Pair y b ∈ r) { refine ∧ₑ₂ hy };
  // Pair(a,b) ∈ rtrancl(r) by rtrancl_step
  refine rtrancl_step a y b r hay hyb
end;

// r_subset_trancl: relation(r) ⟹ r ⊆ r^+
opaque symbol r_subset_trancl (r : τ ι) :
  π (relation r) → π (r ⊆ trancl r) ≔
begin
  assume r hrel p hp;
  refine relation_pairE_h p r (λ q, q ∈ trancl r) hrel hp _;
  assume x y hxy;
  refine r_into_trancl x y r hxy
end;

// rtrancl_into_trancl1: ⟦⟨a,b⟩ ∈ r^*; ⟨b,c⟩ ∈ r⟧ ⟹ ⟨a,c⟩ ∈ r^+
opaque symbol rtrancl_into_trancl1 (a b c r : τ ι) :
  π (Pair a b ∈ rtrancl r) → π (Pair b c ∈ r) → π (Pair a c ∈ trancl r) ≔
begin
  assume a b c r hab hbc;
  rewrite trancl_def;
  refine rcompI a b c r (rtrancl r) hab hbc
end;

// rtrancl_into_trancl2: ⟦⟨a,b⟩ ∈ r; ⟨b,c⟩ ∈ r^*⟧ ⟹ ⟨a,c⟩ ∈ r^+
opaque symbol rtrancl_into_trancl2 (a b c r : τ ι) :
  π (Pair a b ∈ r) → π (Pair b c ∈ rtrancl r) → π (Pair a c ∈ trancl r) ≔
begin
  assume a b c r hab hbc;
  refine rtrancl_induct b c r (λ z, Pair a z ∈ trancl r) hbc (r_into_trancl a b r hab) _;
  assume y z hby hyz hay;
  refine trancl_trans a y z r hay (r_into_trancl y z r hyz)
end;

// trancl_induct (nice induction rule for trancl):
//   ⟦⟨a,b⟩ ∈ r^+; ⋀y. ⟦⟨a,y⟩ ∈ r⟧ ⟹ P(y);
//    ⋀y z.⟦⟨a,y⟩ ∈ r^+; ⟨y,z⟩ ∈ r; P(y)⟧ ⟹ P(z)⟧ ⟹ P(b)
opaque symbol trancl_induct (a b r : τ ι) (P : τ ι → Prop) :
  π (Pair a b ∈ trancl r) →
  (Π (y : τ ι), π (Pair a y ∈ r) → π (P y)) →
  (Π (y z : τ ι), π (Pair a y ∈ trancl r) → π (Pair y z ∈ r) → π (P y) → π (P z)) →
  π (P b) ≔
begin
  assume a b r P hab h1 h2;
  have hab' : π (Pair a b ∈ rcomp r (rtrancl r))
    { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair a b ∈ w) hab };
  refine ∃ₑ (rcompE_pair a b r (rtrancl r) hab') _;
  assume y hy;
  have hQ : π (`∀ (z : τ ι), Pair y z ∈ r ⇒ P z)
    { refine rtrancl_induct a y r (λ w, `∀ (z : τ ι), Pair w z ∈ r ⇒ P z) (∧ₑ₁ hy) _ _
      { assume z haz; refine h1 z haz }
      { assume u v hau huv hQu z hvz;
        have hPv : π (P v) { refine hQu v huv };
        have hav : π (Pair a v ∈ trancl r) { refine rtrancl_into_trancl1 a u v r hau huv };
        refine h2 v z hav hvz hPv } };
  refine hQ b (∧ₑ₂ hy)
end;

// tranclE: ⟦⟨a,b⟩ ∈ r^+; ⟨a,b⟩ ∈ r ⟹ P; ⋀y.⟦⟨a,y⟩ ∈ r^+; ⟨y,b⟩ ∈ r⟧ ⟹ P⟧ ⟹ P
opaque symbol tranclE (a b r : τ ι) (P : Prop) :
  π (Pair a b ∈ trancl r) → (π (Pair a b ∈ r) → π P) →
  (Π (y : τ ι), π (Pair a y ∈ trancl r) → π (Pair y b ∈ r) → π P) → π P ≔
begin
  assume a b r P hab h1 h2;
  have hab' : π (Pair a b ∈ rcomp r (rtrancl r))
    { refine ind_eq (eq_sym (trancl_def r)) (λ w, Pair a b ∈ w) hab };
  refine ∃ₑ (rcompE_pair a b r (rtrancl r) hab') _;
  assume y hy;
  refine rtranclE a y r P (∧ₑ₁ hy) _ _
  { assume hay; refine h1 (ind_eq hay (λ w, Pair w b ∈ r) (∧ₑ₂ hy)) }
  { assume w haw hwy; refine h2 y (rtrancl_into_trancl1 a w y r haw hwy) (∧ₑ₂ hy) }
end;

// trancl_type: r^+ ⊆ field(r)*field(r)
opaque symbol trancl_type (r : τ ι) :
  π (trancl r ⊆ Sigma (field r) (λ _, field r)) ≔
begin
  assume r;
  rewrite trancl_def;
  refine rcomp_field_sub r (rtrancl r) (rtrancl_type r)
end;

// relation_trancl: relation(r^+)
opaque symbol relation_trancl (r : τ ι) : π (relation (trancl r)) ≔
begin
  assume r;
  refine relationI_h (trancl r) _;
  assume z hz;
  refine Sigma_pairE_h z (field r) (λ _, field r)
    (λ q, `∃ (x : τ ι), `∃ (y : τ ι), q = Pair x y) (trancl_type r z hz) _;
  assume x y hx hy;
  refine ∃ᵢ x (∃ᵢ y (eq_refl (Pair x y)))
end;

// trancl_subset_times: r ⊆ A * A ⟹ r^+ ⊆ A * A
opaque symbol trancl_subset_times (r A : τ ι) :
  π (r ⊆ Sigma A (λ _, A)) → π (trancl r ⊆ Sigma A (λ _, A)) ≔
begin
  assume r A h;
  have hf : π (field r ⊆ A) { refine field_rel_subset r A h };
  refine subset_trans (trancl r) (Sigma (field r) (λ _, field r)) (Sigma A (λ _, A))
    (trancl_type r) _;
  refine Sigma_mono (field r) A (λ _, field r) (λ _, A) hf (λ x hx, hf)
end;

// trancl_mono: r<=s ⟹ r^+ ⊆ s^+
opaque symbol trancl_mono (r s : τ ι) :
  π (r ⊆ s) → π (trancl r ⊆ trancl s) ≔
begin
  assume r s h;
  rewrite (trancl_def r);
  rewrite (trancl_def s);
  refine comp_mono _ _ _ _ h (rtrancl_mono r s h)
end;

// trancl_eq_r: ⟦relation(r); trans(r)⟧ ⟹ r^+ = r
opaque symbol trancl_eq_r (r : τ ι) :
  π (relation r) → π (trans r) → π (trancl r = r) ≔
begin
  assume r hrel htr;
  refine subset_antisym (trancl r) r _ (r_subset_trancl r hrel);
  assume p hp;
  refine Sigma_pairE_h p (field r) (λ _, field r)
    (λ q, q ∈ trancl r ⇒ q ∈ r) (trancl_type r p hp) _ hp;
  assume x y hx hy hxy;
  refine trancl_induct x y r (λ z, Pair x z ∈ r) hxy _ _
  { assume z hz; refine hz }
  { assume u v hxu huv hxur; refine transD r x u v htr hxur huv }
end;

// ---------------------------------------------------------------------------
// Suggested by Sidi Ould Ehmety
// ---------------------------------------------------------------------------

// rtrancl_idemp: (r^*)^* = r^*
opaque symbol rtrancl_idemp (r : τ ι) : π (rtrancl (rtrancl r) = rtrancl r) ≔
begin
  assume r;
  refine subset_antisym (rtrancl (rtrancl r)) (rtrancl r) _ _
  { assume p hp;
    refine Sigma_pairE_h p (field (rtrancl r)) (λ _, field (rtrancl r))
      (λ q, q ∈ rtrancl (rtrancl r) ⇒ q ∈ rtrancl r)
      (rtrancl_type (rtrancl r) p hp) _ hp;
    assume a b ha hb hab;
    refine rtrancl_induct a b (rtrancl r) (λ z, Pair a z ∈ rtrancl r) hab _ _
    { refine rtrancl_refl a r (ind_eq (eq_sym (rtrancl_field r)) (λ w, a ∈ w) ha) }
    { assume y z hay hyz hay'; refine rtrancl_trans a y z r hay' hyz } }
  { assume p hp;
    refine Sigma_pairE_h p (field r) (λ _, field r)
      (λ q, q ∈ rtrancl r ⇒ q ∈ rtrancl (rtrancl r)) (rtrancl_type r p hp) _ hp;
    assume a b ha hb hab;
    refine r_into_rtrancl a b (rtrancl r) hab }
end;

// rtrancl_subset: ⟦R ⊆ S; S ⊆ R^*⟧ ⟹ S^* = R^*
opaque symbol rtrancl_subset (R S : τ ι) :
  π (R ⊆ S) → π (S ⊆ rtrancl R) → π (rtrancl S = rtrancl R) ≔
begin
  assume R S h1 h2;
  refine subset_antisym (rtrancl S) (rtrancl R) _ (rtrancl_mono R S h1);
  have hm : π (rtrancl S ⊆ rtrancl (rtrancl R)) { refine rtrancl_mono S (rtrancl R) h2 };
  refine ind_eq (eq_sym (rtrancl_idemp R)) (λ w, rtrancl S ⊆ w) hm
end;

// rtrancl_Un_rtrancl: ⟦relation(r); relation(s)⟧ ⟹ (r^* ∪ s^*)^* = (r ∪ s)^*
opaque symbol rtrancl_Un_rtrancl (r s : τ ι) :
  π (relation r) → π (relation s) →
  π (rtrancl (Un (rtrancl r) (rtrancl s)) = rtrancl (Un r s)) ≔
begin
  assume r s hr hs;
  refine rtrancl_subset (Un r s) (Un (rtrancl r) (rtrancl s)) _ _
  { refine Un_mono r s (rtrancl r) (rtrancl s)
      (r_subset_rtrancl r hr) (r_subset_rtrancl s hs) }
  { refine Un_least (rtrancl r) (rtrancl s) (rtrancl (Un r s))
      (rtrancl_mono r (Un r s) (Un_upper1 r s))
      (rtrancl_mono s (Un r s) (Un_upper2 r s)) }
end;

// ---------------------------------------------------------------------------
// "converse" laws by Sidi Ould Ehmety — rtrancl
// ---------------------------------------------------------------------------

// rtrancl_converseD: ⟨x,y⟩:converse(r)^* ⟹ ⟨x,y⟩:converse(r^*)
opaque symbol rtrancl_converseD (x y r : τ ι) :
  π (Pair x y ∈ rtrancl (converse r)) → π (Pair x y ∈ converse (rtrancl r)) ≔
begin
  assume x y r h;
  refine converseI y x (rtrancl r) _;
  have hx0 : π (x ∈ field (converse r))
    { refine SigmaD1_h x y (field (converse r)) (λ _, field (converse r))
        (rtrancl_type (converse r) (Pair x y) h) };
  have hx : π (x ∈ field r)
    { refine ind_eq (eq_sym (field_converse_h r)) (λ w, x ∈ w) hx0 };
  refine rtrancl_induct x y (converse r) (λ z, Pair z x ∈ rtrancl r) h
    (rtrancl_refl x r hx) _;
  assume u v hxu huv hux;
  refine rtrancl_trans v u x r (r_into_rtrancl v u r (converseD u v r huv)) hux
end;

// rtrancl_converseI: ⟨x,y⟩:converse(r^*) ⟹ ⟨x,y⟩:converse(r)^*
opaque symbol rtrancl_converseI (x y r : τ ι) :
  π (Pair x y ∈ converse (rtrancl r)) → π (Pair x y ∈ rtrancl (converse r)) ≔
begin
  assume x y r h;
  have hyx : π (Pair y x ∈ rtrancl r) { refine converseD x y (rtrancl r) h };
  have hy : π (y ∈ field (converse r))
    { refine ind_eq (field_converse_h r) (λ w, y ∈ w)
        (SigmaD1_h y x (field r) (λ _, field r) (rtrancl_type r (Pair y x) hyx)) };
  refine rtrancl_induct y x r (λ z, Pair z y ∈ rtrancl (converse r)) hyx
    (rtrancl_refl y (converse r) hy) _;
  assume u v hyu huv huy;
  refine rtrancl_trans v u y (converse r)
    (r_into_rtrancl v u (converse r) (converseI u v r huv)) huy
end;

// rtrancl_converse: converse(r)^* = converse(r^*)
opaque symbol rtrancl_converse (r : τ ι) :
  π (rtrancl (converse r) = converse (rtrancl r)) ≔
begin
  assume r;
  refine subset_antisym (rtrancl (converse r)) (converse (rtrancl r)) _ _
  { assume p hp;
    refine Sigma_pairE_h p (field (converse r)) (λ _, field (converse r))
      (λ q, q ∈ rtrancl (converse r) ⇒ q ∈ converse (rtrancl r))
      (rtrancl_type (converse r) p hp) _ hp;
    assume x y hx hy hxy;
    refine rtrancl_converseD x y r hxy }
  { assume p hp;
    refine ∃ₑ (converseE p (rtrancl r) hp) _;
    assume x hx;
    refine ∃ₑ hx _;
    assume y hy;
    rewrite (∧ₑ₁ hy);
    refine rtrancl_converseI x y r (converseI y x (rtrancl r) (∧ₑ₂ hy)) }
end;

// ---------------------------------------------------------------------------
// "converse" laws by Sidi Ould Ehmety — trancl
// ---------------------------------------------------------------------------

// trancl_converseD: ⟨a, b⟩:converse(r)^+ ⟹ ⟨a, b⟩:converse(r^+)
opaque symbol trancl_converseD (a b r : τ ι) :
  π (Pair a b ∈ trancl (converse r)) → π (Pair a b ∈ converse (trancl r)) ≔
begin
  assume a b r h;
  refine trancl_induct a b (converse r) (λ z, Pair a z ∈ converse (trancl r)) h _ _
  { assume y hay;
    refine converseI y a (trancl r) (r_into_trancl y a r (converseD a y r hay)) }
  { assume y z hay hyz hay';
    refine converseI z a (trancl r)
      (trancl_trans z y a r (r_into_trancl z y r (converseD y z r hyz))
        (converseD a y (trancl r) hay')) }
end;

// trancl_converseI: ⟨x,y⟩:converse(r^+) ⟹ ⟨x,y⟩:converse(r)^+
opaque symbol trancl_converseI (x y r : τ ι) :
  π (Pair x y ∈ converse (trancl r)) → π (Pair x y ∈ trancl (converse r)) ≔
begin
  assume x y r h;
  refine trancl_induct y x r (λ z, Pair z y ∈ trancl (converse r))
    (converseD x y (trancl r) h) _ _
  { assume z hyz; refine r_into_trancl z y (converse r) (converseI y z r hyz) }
  { assume u v hyu huv huy;
    refine trancl_trans v u y (converse r)
      (r_into_trancl v u (converse r) (converseI u v r huv)) huy }
end;

// trancl_converse: converse(r)^+ = converse(r^+)
opaque symbol trancl_converse (r : τ ι) :
  π (trancl (converse r) = converse (trancl r)) ≔
begin
  assume r;
  refine subset_antisym (trancl (converse r)) (converse (trancl r)) _ _
  { assume p hp;
    refine Sigma_pairE_h p (field (converse r)) (λ _, field (converse r))
      (λ q, q ∈ trancl (converse r) ⇒ q ∈ converse (trancl r))
      (trancl_type (converse r) p hp) _ hp;
    assume x y hx hy hxy;
    refine trancl_converseD x y r hxy }
  { assume p hp;
    refine ∃ₑ (converseE p (trancl r) hp) _;
    assume x hx;
    refine ∃ₑ hx _;
    assume y hy;
    rewrite (∧ₑ₁ hy);
    refine trancl_converseI x y r (converseI y x (trancl r) (∧ₑ₂ hy)) }
end;

// converse_trancl_induct:
//   ⟦⟨a, b⟩:r^+; ⋀y. ⟨y, b⟩ :r ⟹ P(y);
//    ⋀y z. ⟦⟨y, z⟩ ∈ r; ⟨z, b⟩ ∈ r^+; P(z)⟧ ⟹ P(y)⟧ ⟹ P(a)
opaque symbol converse_trancl_induct (a b r : τ ι) (P : τ ι → Prop) :
  π (Pair a b ∈ trancl r) →
  (Π (y : τ ι), π (Pair y b ∈ r) → π (P y)) →
  (Π (y z : τ ι), π (Pair y z ∈ r) → π (Pair z b ∈ trancl r) → π (P z) → π (P y)) →
  π (P a) ≔
begin
  assume a b r P hab h1 h2;
  have hba : π (Pair b a ∈ trancl (converse r))
    { refine trancl_converseI b a r (converseI a b (trancl r) hab) };
  refine trancl_induct b a (converse r) P hba _ _
  { assume y hby; refine h1 y (converseD b y r hby) }
  { assume y z hby hyz hPy;
    have hyb : π (Pair y b ∈ trancl r)
      { refine converseD b y (trancl r) (trancl_converseD b y r hby) };
    refine h2 z y (converseD y z r hyz) hyb hPy }
end;
