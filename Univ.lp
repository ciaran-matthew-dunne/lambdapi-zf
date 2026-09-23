// Univ.lp — The cumulative hierarchy Vfrom/Vset.
// Translated from Isabelle/ZF Univ.thy (Paulson).
//
// Key definitions: Vfrom(A,i), Vset(i) = Vfrom(0,i)
// Key results: unfolding, monotonicity, 0/succ/limit cases,
//   rank characterization of membership.

// Isabelle: `theory Univ imports Epsilon Cardinal`.  Sum, Finite and Cardinal
// are required WITHOUT `open` (their symbols are used qualified): an `open`
// here would re-export Order/OrderType/... names to every module downstream of
// Univ and change how they resolve shared names (e.g. `refl` in Int.lp).
// (No cycle: none of Sum/Finite/Cardinal depends on Univ.)
require ZF.Sum as Su;
require ZF.Finite as Fi;
require ZF.Cardinal as Ca;
require open ZF.ZF_Base ZF.upair ZF.pair ZF.equalities
            ZF.func ZF.Fixedpt ZF.Trancl ZF.WF ZF.Ordinal ZF.Nat_ZF ZF.Epsilon;

// ===========================================================================
// Vfrom(A, i) = A ∪ ⋃_{j ∈ i} Pow(Vfrom(A, j))
// Defined via transrec: Vfrom(A,i) = transrec(i, λx f. A ∪ ⋃_{y∈x} Pow(f`y))
// ===========================================================================

constant symbol Vfrom (A i : τ ι) : τ ι;
constant symbol Vfrom_def (A i : τ ι) :
  π (Vfrom A i = transrec i (λ x f, Un A (Union (RepFun x (λ y, Pow (fapply f y))))));

// Vset(i) = Vfrom(∅, i)   (Isabelle abbreviation — stays transparent)
symbol Vset (i : τ ι) : τ ι ≔ Vfrom empty i;

// ===========================================================================
// Recursion over Vset levels (Univ.thy)
//   Vrec(a,H)      = transrec(rank a, λx g. λz∈Vset(succ x). H(z, λw∈Vset x. g`rank w`w)) ` a
//   Vrecursor(H,a) = transrec(rank a, λx g. λz∈Vset(succ x). H(λw∈Vset x. g`rank w`w, z)) ` a
// ===========================================================================

constant symbol Vrec (a : τ ι) (H : τ ι → τ ι → τ ι) : τ ι;
constant symbol Vrec_def (a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (Vrec a H =
     fapply (transrec (rank a)
       (λ x g, Lambda (Vset (succ x))
         (λ z, H z (Lambda (Vset x) (λ w, fapply (fapply g (rank w)) w))))) a);

constant symbol Vrecursor (H : τ ι → τ ι → τ ι) (a : τ ι) : τ ι;
constant symbol Vrecursor_def (H : τ ι → τ ι → τ ι) (a : τ ι) :
  π (Vrecursor H a =
     fapply (transrec (rank a)
       (λ x g, Lambda (Vset (succ x))
         (λ z, H (Lambda (Vset x) (λ w, fapply (fapply g (rank w)) w)) z))) a);

// univ(A) = Vfrom(A, nat)  [nat = omega in this port]
constant symbol univ (A : τ ι) : τ ι;
constant symbol univ_def (A : τ ι) :
  π (univ A = Vfrom A omega);

// ---------------------------------------------------------------------------
// Port-internal helpers.  Those suffixed `_h` stand in for facts that are
// missing from UPSTREAM modules (the Isabelle source lemma is named on each);
// they are private so they do not mask the upstream gap.
// ---------------------------------------------------------------------------

// Isabelle Ordinal.Un_least_lt: ⟦i<k; j<k⟧ ⟹ i ∪ j < k
private opaque symbol Un_least_lt_h (i j k : τ ι) :
  π (lt i k) → π (lt j k) → π (lt (Un i j) k) ≔
begin
  assume i j k hik hjk;
  have hOi : π (Ord i) { refine lt_Ord i k hik };
  have hOj : π (Ord j) { refine lt_Ord j k hjk };
  refine ∨ₑ (Ord_linear i j hOi hOj) _ _
  { assume hij;
    have heq : π (Un i j = j)
      { refine subset_antisym (Un i j) j
          (Un_least i j j (OrdmemD j i hij hOj) (subset_refl j)) (Un_upper2 i j) };
    refine ind_eq heq (λ w, lt w k) hjk }
  { assume hd;
    refine ∨ₑ hd _ _
    { assume heqij;
      have heq : π (Un i j = j)
        { refine ind_eq heqij (λ w, Un w j = j) (Un_absorb j) };
      refine ind_eq heq (λ w, lt w k) hjk }
    { assume hji;
      have heq : π (Un i j = i)
        { refine subset_antisym (Un i j) i
            (Un_least i j i (subset_refl i) (OrdmemD i j hji hOi)) (Un_upper1 i j) };
      refine ind_eq heq (λ w, lt w k) hik } }
end;

// Isabelle func.sum_mono: ⟦A<=C; B<=D⟧ ⟹ A+B ⊆ C+D
private opaque symbol sum_mono_h (A B C D : τ ι) :
  π (A ⊆ C) → π (B ⊆ D) → π (Su.sum A B ⊆ Su.sum C D) ≔
begin
  assume A B C D hAC hBD;
  refine ∧ₑ₂ (Su.sum_subset_iff A B C D) (∧ᵢ hAC hBD)
end;

// Isabelle func.Pi_mono: B<=C ⟹ A->B ⊆ A->C
private opaque symbol Pi_mono_h (A B C : τ ι) :
  π (B ⊆ C) → π (Pi A (λ _, B) ⊆ Pi A (λ _, C)) ≔
begin
  assume A B C hBC f hf;
  have h : π (function f ∧ (f ⊆ Sigma A (λ _, B) ∧ A ⊆ domain f))
    { refine ∧ₑ₁ (Pi_iff f A (λ _, B)) hf };
  refine ∧ₑ₂ (Pi_iff f A (λ _, C)) (∧ᵢ (∧ₑ₁ h) (∧ᵢ _ (∧ₑ₂ (∧ₑ₂ h))));
  refine subset_trans f (Sigma A (λ _, B)) (Sigma A (λ _, C)) (∧ₑ₁ (∧ₑ₂ h))
    (Sigma_mono A A (λ _, B) (λ _, C) (subset_refl A) (λ _ _, hBC))
end;

// Form-agnostic facts about the Kuratowski pair ⟨a,b⟩ = {{a,a},{a,b}} — the
// only places in this file that look inside Pair_eq_Upair: each component lies in
// some element of the pair, and each element of an element of ⟨a,b⟩ is a or b.
private opaque symbol Pair_fst_mem_h (a b : τ ι) : π (Bex (Pair a b) (λ x, a ∈ x)) ≔
begin
  assume a b;
  rewrite Pair_eq_Upair;
  refine ∃ᵢ (singleton a) (∧ᵢ (UpairI1 (singleton a) (Upair a b)) (singletonI a))
end;

private opaque symbol Pair_snd_mem_h (a b : τ ι) : π (Bex (Pair a b) (λ x, b ∈ x)) ≔
begin
  assume a b;
  rewrite Pair_eq_Upair;
  refine ∃ᵢ (Upair a b) (∧ᵢ (UpairI2 (singleton a) (Upair a b)) (UpairI2 a b))
end;

private opaque symbol Pair_elem_h (a b x y : τ ι) :
  π (x ∈ Pair a b) → π (y ∈ x) → π (y = a ∨ y = b) ≔
begin
  assume a b x y hx hy;
  have hx' : π (x ∈ Upair (singleton a) (Upair a b))
    { refine ind_eq (eq_sym (Pair_eq_Upair a b)) (λ w, x ∈ w) hx };
  refine ∨ₑ (UpairD x (singleton a) (Upair a b) hx') _ _
  { assume hxa;
    refine ∨ᵢ₁ (singletonD y a (ind_eq (eq_sym hxa) (λ w, y ∈ w) hy)) }
  { assume hxab;
    refine UpairD y a b (ind_eq (eq_sym hxab) (λ w, y ∈ w) hy) }
end;

// j < i, Limit(i) ⟹ succ(j) < i
private opaque symbol priv_succ_lt_Limit (j i : τ ι) :
  π (Limit i) → π (lt j i) → π (lt (succ j) i) ≔
begin
  assume j i hL hji;
  refine ltI (succ j) i (Limit_has_succ_mem i j hL (ltD j i hji)) (Limit_is_Ord i hL)
end;

// ---------------------------------------------------------------------------
// Unfolding
// ---------------------------------------------------------------------------

// Vfrom(A, i) = A ∪ ⋃_{j ∈ i} Pow(Vfrom(A, j))   (Isabelle Univ.thy:43, def_transrec)
// (Isabelle's lemma `Vfrom`; renamed because the constant takes that name)
// isa: Vfrom
opaque symbol Vfrom_eq (A i : τ ι) :
  π (Vfrom A i = Un A (Union (RepFun i (λ j, Pow (Vfrom A j))))) ≔
begin
  assume A i;
  have hdt : π (Vfrom A i =
      Un A (Union (RepFun i (λ y, Pow (fapply (Lambda i (λ x, Vfrom A x)) y)))))
    { refine def_transrec (λ z, Vfrom A z)
        (λ x f, Un A (Union (RepFun x (λ y, Pow (fapply f y))))) i _;
      assume x; refine Vfrom_def A x };
  have hcong : π (Un A (Union (RepFun i (λ y, Pow (fapply (Lambda i (λ x, Vfrom A x)) y)))) =
      Un A (Union (RepFun i (λ j, Pow (Vfrom A j)))))
    { refine feq (Un A) _; refine feq Union _;
      refine RepFun_cong i i (λ y, Pow (fapply (Lambda i (λ x, Vfrom A x)) y)) (λ j, Pow (Vfrom A j)) (eq_refl i) _;
      assume y hy; refine feq Pow (beta i (λ x, Vfrom A x) y hy) };
  refine eq_trans hdt hcong
end;

// a ⊆ Vfrom(A,j) → j ∈ i → a ∈ Vfrom(A,i)   (one unfolding of Vfrom)
private opaque symbol priv_Vfrom_mem_Pow (a A j i : τ ι) :
  π (a ⊆ Vfrom A j) → π (j ∈ i) → π (a ∈ Vfrom A i) ≔
begin
  assume a A j i ha hj;
  refine ind_eq (Vfrom_eq A i) (λ w, a ∈ w)
    (Un_upper2 A (Union (RepFun i (λ k, Pow (Vfrom A k)))) a
      (UnionI a (Pow (Vfrom A j)) (RepFun i (λ k, Pow (Vfrom A k)))
        (PowI a (Vfrom A j) ha) (RepFunI j i (λ k, Pow (Vfrom A k)) hj)))
end;

// Vset(i) = ⋃_{j ∈ i} Pow(Vset(j))    (Isabelle Univ.thy:409)
// (Since A = ∅, the A ∪ ... simplifies to just the union via Un_empty_left)
// isa: Vset
opaque symbol Vset_eq (i : τ ι) :
  π (Vset i = Union (RepFun i (λ j, Pow (Vset j)))) ≔
begin
  assume i;
  refine eq_trans (Vfrom_eq empty i)
    (Un_empty_left (Union (RepFun i (λ j, Pow (Vfrom empty j)))))
end;

// ---------------------------------------------------------------------------
// Base cases
// ---------------------------------------------------------------------------

// Vfrom(A, 0) = A    (Isabelle Univ.thy:140)
opaque symbol Vfrom_0 (A : τ ι) :
  π (Vfrom A empty = A) ≔
begin
  assume A;
  have hempty : π (Union (RepFun empty (λ j, Pow (Vfrom A j))) = empty)
    { refine subset_antisym (Union (RepFun empty (λ j, Pow (Vfrom A j)))) empty _
        (empty_subset (Union (RepFun empty (λ j, Pow (Vfrom A j)))));
      assume z hz;
      have hbex : π (Bex (RepFun empty (λ j, Pow (Vfrom A j))) (λ S, z ∈ S))
        { refine UnionE_bex z (RepFun empty (λ j, Pow (Vfrom A j))) hz };
      refine ∃ₑ hbex _; assume S hS;
      have hbex2 : π (Bex empty (λ j, S = Pow (Vfrom A j)))
        { refine ∧ₑ₁ (RepFun_iff S empty (λ j, Pow (Vfrom A j))) (∧ₑ₁ hS) };
      refine ∃ₑ hbex2 _; assume j hj; refine ⊥ₑ (not_mem_empty j (∧ₑ₁ hj)) };
  refine eq_trans (Vfrom_eq A empty)
    (eq_trans (feq (Un A) hempty) (Un_empty_right A))
end;

// Vset(0) = ∅    (Vfrom_0 at A := ∅)
opaque symbol Vset_0 : π (Vset empty = empty) ≔
begin
  refine Vfrom_0 empty
end;

// Successor equations (Vfrom_succ, Vset_succ, Vfrom_succ_Transset) are proved
// in the "Successor & Transset equations" section at the end of this file —
// they depend on Vfrom_rank_eq / A_subset_Vfrom / Transset_Vfrom below.

// Limit equations (Limit_Vfrom_eq, Limit_Vset_eq) and the helper Vfrom_Union are
// proved in the "Limit equations" section at the end of this file — they depend
// on A_subset_Vfrom below.

// ---------------------------------------------------------------------------
// Monotonicity
// ---------------------------------------------------------------------------

// A ⊆ B → i ⊆ j → Vfrom(A, i) ⊆ Vfrom(B, j)   (Isabelle Univ.thy:48)
opaque symbol Vfrom_mono (A B i j : τ ι) :
  π (A ⊆ B) → π (i ⊆ j) → π (Vfrom A i ⊆ Vfrom B j) ≔
begin
  assume A B i j hAB hij;
  refine eps_induct
    (λ i', `∀ (j' : τ ι), i' ⊆ j' ⇒ Vfrom A i' ⊆ Vfrom B j') i _ j hij;
  assume x IH j' hxj';
  // hxj' : x ⊆ j' ;  goal : Vfrom A x ⊆ Vfrom B j'
  rewrite (Vfrom_eq A x);
  rewrite (Vfrom_eq B j');
  refine Un_mono A B (Union (RepFun x (λ y, Pow (Vfrom A y)))) (Union (RepFun j' (λ k, Pow (Vfrom B k)))) hAB _;
  refine UN_mono x j' (λ y, Pow (Vfrom A y)) (λ k, Pow (Vfrom B k)) hxj' _;
  assume y hy;
  refine Pow_mono (Vfrom A y) (Vfrom B y) (IH y hy y (subset_refl y))
end;

// VfromI: ⟦a ∈ Vfrom(A,j); j<i⟧ ⟹ a ∈ Vfrom(A,i)   (Isabelle Univ.thy:58)
opaque symbol VfromI (a A j i : τ ι) :
  π (a ∈ Vfrom A j) → π (lt j i) → π (a ∈ Vfrom A i) ≔
begin
  assume a A j i ha hji;
  refine Vfrom_mono A A j i (subset_refl A)
    (OrdmemD i j (ltD j i hji) (lt_Ord2 j i hji)) a ha
end;

// Vfrom(A, x) ⊆ Vfrom(A, rank(x))   (Isabelle Univ.thy:66)
opaque symbol Vfrom_rank_subset1 (A x : τ ι) :
  π (Vfrom A x ⊆ Vfrom A (rank x)) ≔
begin
  assume A x;
  refine eps_induct (λ x', Vfrom A x' ⊆ Vfrom A (rank x')) x _;
  assume x0 IH;
  rewrite (Vfrom_eq A x0);
  rewrite (Vfrom_eq A (rank x0));
  refine Un_least A (Union (RepFun x0 (λ y, Pow (Vfrom A y))))
    (Un A (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k)))))
    (Un_upper1 A (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k))))) _;
  refine subset_trans (Union (RepFun x0 (λ y, Pow (Vfrom A y))))
    (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k))))
    (Un A (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k))))) _
    (Un_upper2 A (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k)))));
  refine UN_least x0 (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k))))
    (λ y, Pow (Vfrom A y)) _;
  assume y hy;
  refine subset_trans (Pow (Vfrom A y)) (Pow (Vfrom A (rank y)))
    (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k))))
    (Pow_mono (Vfrom A y) (Vfrom A (rank y)) (IH y hy))
    (UN_upper (rank y) (rank x0) (λ k, Pow (Vfrom A k))
      (ltD (rank y) (rank x0) (rank_lt y x0 hy)))
end;

// Vfrom(A, rank(x)) ⊆ Vfrom(A, x)   (Isabelle Univ.thy:75)
opaque symbol Vfrom_rank_subset2 (A x : τ ι) :
  π (Vfrom A (rank x) ⊆ Vfrom A x) ≔
begin
  assume A x;
  refine eps_induct (λ x', Vfrom A (rank x') ⊆ Vfrom A x') x _;
  assume x0 IH;
  rewrite (Vfrom_eq A (rank x0));
  rewrite (Vfrom_eq A x0);
  refine Un_mono A A (Union (RepFun (rank x0) (λ k, Pow (Vfrom A k)))) (Union (RepFun x0 (λ y, Pow (Vfrom A y)))) (subset_refl A) _;
  refine UN_least (rank x0) (Union (RepFun x0 (λ y, Pow (Vfrom A y))))
    (λ k, Pow (Vfrom A k)) _;
  assume k hk;
  // hk : k ∈ rank x0 = ⋃_{y∈x0} succ(rank y)
  have hkU : π (k ∈ Union (RepFun x0 (λ y, succ (rank y))))
    { refine ind_eq (eq_sym (rank_eq x0)) (λ w, k ∈ w) hk };
  have hbex : π (Bex (RepFun x0 (λ y, succ (rank y))) (λ S, k ∈ S))
    { refine UnionE_bex k (RepFun x0 (λ y, succ (rank y))) hkU };
  refine ∃ₑ hbex _; assume S hS;
  have hSrep : π (Bex x0 (λ y, S = succ (rank y)))
    { refine ∧ₑ₁ (RepFun_iff S x0 (λ y, succ (rank y))) (∧ₑ₁ hS) };
  refine ∃ₑ hSrep _; assume y hy;
  have hyx : π (y ∈ x0) { refine ∧ₑ₁ hy };
  have hksucc : π (k ∈ succ (rank y))
    { refine ind_eq (eq_sym (∧ₑ₂ hy)) (λ w, k ∈ w) (∧ₑ₂ hS) };
  have hksub : π (k ⊆ rank y)
    { refine le_imp_subset k (rank y)
        (ltI k (succ (rank y)) hksucc (Ord_succ (rank y) (Ord_rank y))) };
  have hVsub : π (Vfrom A k ⊆ Vfrom A y)
    { refine subset_trans (Vfrom A k) (Vfrom A (rank y)) (Vfrom A y)
        (Vfrom_mono A A k (rank y) (subset_refl A) hksub) (IH y hyx) };
  refine subset_trans (Pow (Vfrom A k)) (Pow (Vfrom A y))
    (Union (RepFun x0 (λ y', Pow (Vfrom A y'))))
    (Pow_mono (Vfrom A k) (Vfrom A y) hVsub)
    (UN_upper y x0 (λ y', Pow (Vfrom A y')) hyx)
end;

// Vfrom(A, rank(x)) = Vfrom(A, x)   (Isabelle Univ.thy:90)
opaque symbol Vfrom_rank_eq (A x : τ ι) :
  π (Vfrom A (rank x) = Vfrom A x) ≔
begin
  assume A x;
  refine subset_antisym (Vfrom A (rank x)) (Vfrom A x)
    (Vfrom_rank_subset2 A x) (Vfrom_rank_subset1 A x)
end;

// ---------------------------------------------------------------------------
// Inclusion properties
// ---------------------------------------------------------------------------

// A ⊆ Vfrom(A, i)   (Isabelle Univ.thy:107)
opaque symbol A_subset_Vfrom (A i : τ ι) :
  π (A ⊆ Vfrom A i) ≔
begin
  assume A i;
  refine ind_eq (Vfrom_eq A i) (λ w, A ⊆ w)
    (Un_upper1 A (Union (RepFun i (λ j, Pow (Vfrom A j)))))
end;

// i ⊆ Vfrom(A, i)   (Isabelle Univ.thy:102)
opaque symbol i_subset_Vfrom (A i : τ ι) :
  π (i ⊆ Vfrom A i) ≔
begin
  assume A i;
  refine eps_induct (λ i', i' ⊆ Vfrom A i') i _;
  assume x IH c hc;
  // hc : c ∈ x ;  goal : c ∈ Vfrom A x
  have hcU : π (c ∈ Union (RepFun x (λ j, Pow (Vfrom A j))))
    { refine UnionI c (Pow (Vfrom A c)) (RepFun x (λ j, Pow (Vfrom A j)))
        (PowI c (Vfrom A c) (IH c hc))
        (RepFunI c x (λ j, Pow (Vfrom A j)) hc) };
  refine ind_eq (Vfrom_eq A x) (λ w, c ∈ w)
    (Un_upper2 A (Union (RepFun x (λ j, Pow (Vfrom A j)))) c hcU)
end;

// ---------------------------------------------------------------------------
// Basic closure properties (Isabelle Univ.thy:97-136)
// ---------------------------------------------------------------------------

// zero_in_Vfrom: y ∈ x ⟹ 0 ∈ Vfrom(A,x)
opaque symbol zero_in_Vfrom (y x A : τ ι) :
  π (y ∈ x) → π (empty ∈ Vfrom A x) ≔
begin
  assume y x A hy;
  refine priv_Vfrom_mem_Pow empty A y x (empty_subset (Vfrom A y)) hy
end;

// A_into_Vfrom = A_subset_Vfrom [THEN subsetD]:  c ∈ A ⟹ c ∈ Vfrom(A,i)
opaque symbol A_into_Vfrom (A i c : τ ι) :
  π (c ∈ A) → π (c ∈ Vfrom A i) ≔
begin
  assume A i c hc;
  refine A_subset_Vfrom A i c hc
end;

// subset_mem_Vfrom: a ⊆ Vfrom(A,i) ⟹ a ∈ Vfrom(A,succ(i))
opaque symbol subset_mem_Vfrom (a A i : τ ι) :
  π (a ⊆ Vfrom A i) → π (a ∈ Vfrom A (succ i)) ≔
begin
  assume a A i ha;
  refine priv_Vfrom_mem_Pow a A i (succ i) ha (succI1 i)
end;

// singleton_in_Vfrom: a ∈ Vfrom(A,i) ⟹ {a} ∈ Vfrom(A,succ(i))
opaque symbol singleton_in_Vfrom (a A i : τ ι) :
  π (a ∈ Vfrom A i) → π (singleton a ∈ Vfrom A (succ i)) ≔
begin
  assume a A i ha;
  refine subset_mem_Vfrom (singleton a) A i _;
  assume z hz;
  refine ind_eq (singletonD z a hz) (λ w, w ∈ Vfrom A i) ha
end;

// Upair_in_Vfrom: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i)⟧ ⟹ {a,b} ∈ Vfrom(A,succ(i))
opaque symbol Upair_in_Vfrom (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Upair a b ∈ Vfrom A (succ i)) ≔
begin
  assume a b A i ha hb;
  refine subset_mem_Vfrom (Upair a b) A i _;
  assume z hz;
  refine ∨ₑ (UpairD z a b hz) _ _
  { assume hza; refine ind_eq hza (λ w, w ∈ Vfrom A i) ha }
  { assume hzb; refine ind_eq hzb (λ w, w ∈ Vfrom A i) hb }
end;

opaque symbol doubleton_in_Vfrom (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (cons a (singleton b) ∈ Vfrom A (succ i)) ≔
begin
  assume a b A i ha hb; rewrite doubleton_eq_Upair a b; refine Upair_in_Vfrom a b A i ha hb
end;


// Pair_in_Vfrom: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i)⟧ ⟹ ⟨a,b⟩ ∈ Vfrom(A,succ(succ(i)))
opaque symbol Pair_in_Vfrom (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Pair a b ∈ Vfrom A (succ (succ i))) ≔
begin
  assume a b A i ha hb;
  refine subset_mem_Vfrom (Pair a b) A (succ i) _;
  assume x hx;
  refine subset_mem_Vfrom x A i _;
  assume y hy;
  refine ∨ₑ (Pair_elem_h a b x y hx hy) _ _
  { assume hya; refine ind_eq hya (λ w, w ∈ Vfrom A i) ha }
  { assume hyb; refine ind_eq hyb (λ w, w ∈ Vfrom A i) hb }
end;

// succ_in_Vfrom: a ⊆ Vfrom(A,i) ⟹ succ(a) ∈ Vfrom(A,succ(succ(i)))
opaque symbol succ_in_Vfrom (a A i : τ ι) :
  π (a ⊆ Vfrom A i) → π (succ a ∈ Vfrom A (succ (succ i))) ≔
begin
  assume a A i ha;
  have hsub : π (Vfrom A i ⊆ Vfrom A (succ i))
    { refine Vfrom_mono A A i (succ i) (subset_refl A) _;
      assume z hz; refine succI2 z i hz };
  refine subset_mem_Vfrom (succ a) A (succ i) _;
  assume z hz;
  refine ∨ₑ (∧ₑ₁ (succ_iff z a) hz) _ _
  { assume hza; refine ind_eq hza (λ w, w ∈ Vfrom A (succ i)) (subset_mem_Vfrom a A i ha) }
  { assume hza; refine hsub z (ha z hza) }
end;

// Transset(A) → Transset(Vfrom(A, i))   (Isabelle Univ.thy:271)
opaque symbol Transset_Vfrom (A i : τ ι) :
  π (Transset A) → π (Transset (Vfrom A i)) ≔
begin
  assume A i hTA;
  refine eps_induct (λ i', Transset (Vfrom A i')) i _;
  assume x IH;
  rewrite (Vfrom_eq A x);
  refine Transset_Un A (Union (RepFun x (λ j, Pow (Vfrom A j)))) hTA _;
  refine Transset_Union_family (RepFun x (λ j, Pow (Vfrom A j))) _;
  assume S hS;
  have hbex : π (Bex x (λ j, S = Pow (Vfrom A j)))
    { refine ∧ₑ₁ (RepFun_iff S x (λ j, Pow (Vfrom A j))) hS };
  refine ∃ₑ hbex _; assume j hj;
  refine ind_eq (∧ₑ₂ hj) (λ w, Transset w)
    (Transset_Pow (Vfrom A j) (IH j (∧ₑ₁ hj)))
end;

// Transset(Vset(i))   (Isabelle Univ.thy:413)
opaque symbol Transset_Vset (i : τ ι) :
  π (Transset (Vset i)) ≔
begin
  assume i;
  refine Transset_Vfrom empty i Transset_0
end;

// ---------------------------------------------------------------------------
// Rank characterization of Vset membership
// ---------------------------------------------------------------------------

// Ord(i) → b ∈ Vset(i) → rank(b) < i   (Isabelle Univ.thy:417)
opaque symbol VsetD (i b : τ ι) :
  π (Ord i) → π (b ∈ Vset i) → π (lt (rank b) i) ≔
begin
  assume i b hOi hbV;
  refine trans_induct i (λ k, `∀ (c : τ ι), c ∈ Vset k ⇒ lt (rank c) k) hOi _ b hbV;
  assume x hOx IH c hcV;
  // hcV : c ∈ Vset x ;  goal : lt (rank c) x
  have hcU : π (c ∈ Union (RepFun x (λ j, Pow (Vset j))))
    { refine ind_eq (eq_sym (Vset_eq x)) (λ w, c ∈ w) hcV };
  have hbex : π (Bex (RepFun x (λ j, Pow (Vset j))) (λ S, c ∈ S))
    { refine UnionE_bex c (RepFun x (λ j, Pow (Vset j))) hcU };
  refine ∃ₑ hbex _; assume S hS;
  have hSrep : π (Bex x (λ j, S = Pow (Vset j)))
    { refine ∧ₑ₁ (RepFun_iff S x (λ j, Pow (Vset j))) (∧ₑ₁ hS) };
  refine ∃ₑ hSrep _; assume j hj;
  have hjx : π (j ∈ x) { refine ∧ₑ₁ hj };
  have hcPow : π (c ∈ Pow (Vset j))
    { refine ind_eq (eq_sym (∧ₑ₂ hj)) (λ w, c ∈ w) (∧ₑ₂ hS) };
  have hcsub : π (c ⊆ Vset j) { refine PowD c (Vset j) hcPow };
  have hlt : π (lt (Union (RepFun c (λ d, succ (rank d)))) x)
    { refine UN_succ_least_lt x j c (λ d, rank d) (ltI j x hjx hOx) _;
      assume d hd;
      refine IH j hjx d (hcsub d hd) };
  refine ind_eq (rank_eq c) (λ w, lt w x) hlt
end;

// VsetI_lemma [rule_format]: Ord(i) ⟹ rank(b) ∈ i ⟹ b ∈ Vset(i)   (Isabelle Univ.thy:424)
opaque symbol VsetI_lemma (i b0 : τ ι) :
  π (Ord i) → π (rank b0 ∈ i) → π (b0 ∈ Vset i) ≔
begin
  assume i b0 hOi;
  refine trans_induct i (λ k, `∀ (b : τ ι), rank b ∈ k ⇒ b ∈ Vset k) hOi _ b0;
  assume x hOx IH b hb;
  // hb : rank b ∈ x ;  goal : b ∈ Vset x
  have hsub : π (b ⊆ Vset (rank b))
    { assume c hc;
      refine IH (rank b) hb c (ltD (rank c) (rank b) (rank_lt c b hc)) };
  have hbU : π (b ∈ Union (RepFun x (λ j, Pow (Vset j))))
    { refine UnionI b (Pow (Vset (rank b))) (RepFun x (λ j, Pow (Vset j)))
        (PowI b (Vset (rank b)) hsub)
        (RepFunI (rank b) x (λ j, Pow (Vset j)) hb) };
  refine ind_eq (Vset_eq x) (λ w, b ∈ w) hbU
end;

// rank(x) < i → x ∈ Vset(i)   (Isabelle Univ.thy:432)
opaque symbol VsetI (x i : τ ι) :
  π (lt (rank x) i) → π (x ∈ Vset i) ≔
begin
  assume x i hlt;
  refine ltE (rank x) i (x ∈ Vset i) hlt _;
  assume hmem hOrx hOi;
  refine VsetI_lemma i x hOi hmem
end;

// b ∈ Vset(i) ↔ rank(b) < i, for ordinal i   (Isabelle Univ.thy:435)
opaque symbol Vset_Ord_rank_iff (i b : τ ι) :
  π (Ord i) → π (b ∈ Vset i ⇔ lt (rank b) i) ≔
begin
  assume i b hOi;
  refine ∧ᵢ _ _
  { assume hbV; refine VsetD i b hOi hbV }
  { assume hlt; refine VsetI b i hlt }
end;

// b ∈ Vset(a) ↔ rank(b) < rank(a)   (Isabelle Univ.thy:439)
opaque symbol Vset_rank_iff (a b : τ ι) :
  π (b ∈ Vset a ⇔ lt (rank b) (rank a)) ≔
begin
  assume a b;
  // Vset(a) = Vset(rank a) via Vfrom_rank_eq (at A := ∅)
  have heq : π (Vset a = Vset (rank a)) { refine eq_sym (Vfrom_rank_eq empty a) };
  refine ind_eq heq (λ w, b ∈ w ⇔ lt (rank b) (rank a))
    (Vset_Ord_rank_iff (rank a) b (Ord_rank a))
end;

// Ord(i) → rank(Vset(i)) = i   (Isabelle Univ.thy:447)
opaque symbol rank_Vset (i : τ ι) :
  π (Ord i) → π (rank (Vset i) = i) ≔
begin
  assume i hOi;
  refine eq_trans (rank_eq (Vset i)) _;
  // goal: ⋃_{y ∈ Vset i} succ(rank y) = i
  refine subset_antisym (Union (RepFun (Vset i) (λ y, succ (rank y)))) i _ _
  { // ⊆ : for y ∈ Vset i, rank y < i, so succ(rank y) ≤ i, so succ(rank y) ⊆ i
    refine UN_least (Vset i) i (λ y, succ (rank y)) _;
    assume y hy;
    refine le_imp_subset (succ (rank y)) i
      (succ_leI_mem (rank y) i hOi (ltD (rank y) i (VsetD i y hOi hy))) }
  { // ⊇ : for w ∈ i, w is an ordinal, rank w = w, so w ∈ Vset i and w ∈ succ(rank w)
    assume w hw;
    have hOw : π (Ord w) { refine Ord_in_Ord i w hOi hw };
    have hrw : π (rank w = w) { refine rank_of_Ord w hOw };
    have hwV : π (w ∈ Vset i)
      { refine VsetI w i (ind_eq hrw (λ z, lt z i) (ltI w i hw hOi)) };
    have hwsucc : π (w ∈ succ (rank w))
      { refine ind_eq (feq succ hrw) (λ z, w ∈ z) (succI1 w) };
    refine UnionI w (succ (rank w)) (RepFun (Vset i) (λ y, succ (rank y)))
      hwsucc (RepFunI w (Vset i) (λ y, succ (rank y)) hwV) }
end;

// Every set belongs to some Vset (take i = succ(rank x)).
// Port-specific helper (not an Isabelle/ZF Univ.thy lemma), kept for consumers.
opaque symbol Vset_rank_exists (x : τ ι) :
  π (`∃ i : τ ι, Ord i ∧ x ∈ Vset i) ≔
begin
  assume x;
  have hOs : π (Ord (succ (rank x))) { refine Ord_succ (rank x) (Ord_rank x) };
  have hlt : π (lt (rank x) (succ (rank x)))
    { refine ltI (rank x) (succ (rank x)) (succI1 (rank x)) hOs };
  refine ∃ᵢ (succ (rank x)) (∧ᵢ hOs (VsetI x (succ (rank x)) hlt))
end;

// ===========================================================================
// Successor & Transset equations
// (placed here: they depend on Vfrom_rank_eq / A_subset_Vfrom / Transset_Vfrom)
// ===========================================================================

// Ord(i) → Vfrom(A, succ(i)) = A ∪ Pow(Vfrom(A, i))   (Isabelle Univ.thy:143)
opaque symbol Vfrom_succ_lemma (A i : τ ι) :
  π (Ord i) → π (Vfrom A (succ i) = Un A (Pow (Vfrom A i))) ≔
begin
  assume A i hOi;
  refine eq_trans (Vfrom_eq A (succ i)) _;
  refine feq (Un A) _;
  refine subset_antisym (Union (RepFun (succ i) (λ j, Pow (Vfrom A j)))) (Pow (Vfrom A i)) _
    (UN_upper i (succ i) (λ j, Pow (Vfrom A j)) (succI1 i));
  refine UN_least (succ i) (Pow (Vfrom A i)) (λ j, Pow (Vfrom A j)) _;
  assume j hj;
  refine Pow_mono (Vfrom A j) (Vfrom A i)
    (Vfrom_mono A A j i (subset_refl A)
      (le_imp_subset j i (ltI j (succ i) hj (Ord_succ i hOi))))
end;

// Vfrom(A, succ(i)) = A ∪ Pow(Vfrom(A, i))   (Isabelle Univ.thy:153)
opaque symbol Vfrom_succ (A i : τ ι) :
  π (Vfrom A (succ i) = Un A (Pow (Vfrom A i))) ≔
begin
  assume A i;
  have e1 : π (Vfrom A (succ i) = Vfrom A (succ (rank i)))
    { refine eq_trans (eq_sym (Vfrom_rank_eq A (succ i))) (feq (Vfrom A) (rank_succ i)) };
  have e2 : π (Vfrom A (succ (rank i)) = Un A (Pow (Vfrom A (rank i))))
    { refine Vfrom_succ_lemma A (rank i) (Ord_rank i) };
  have e3 : π (Un A (Pow (Vfrom A (rank i))) = Un A (Pow (Vfrom A i)))
    { refine feq (λ w, Un A (Pow w)) (Vfrom_rank_eq A i) };
  refine eq_trans e1 (eq_trans e2 e3)
end;

// Vset(succ(i)) = Pow(Vset(i))   (Isabelle Univ.thy:412)
opaque symbol Vset_succ (i : τ ι) :
  π (Vset (succ i) = Pow (Vset i)) ≔
begin
  assume i;
  refine eq_trans (Vfrom_succ empty i) (Un_empty_left (Pow (Vfrom empty i)))
end;

// Transset(A) → Vfrom(A, succ(i)) = Pow(Vfrom(A, i))   (Isabelle Univ.thy:277)
opaque symbol Vfrom_succ_Transset (A i : τ ι) :
  π (Transset A) → π (Vfrom A (succ i) = Pow (Vfrom A i)) ≔
begin
  assume A i hTA;
  refine eq_trans (Vfrom_succ A i) _;
  refine subset_antisym (Un A (Pow (Vfrom A i))) (Pow (Vfrom A i)) _
    (Un_upper2 A (Pow (Vfrom A i)));
  refine Un_least A (Pow (Vfrom A i)) (Pow (Vfrom A i)) _ (subset_refl (Pow (Vfrom A i)));
  refine subset_trans A (Vfrom A i) (Pow (Vfrom A i))
    (A_subset_Vfrom A i)
    (Transset_iff_Pow_fwd (Vfrom A i) (Transset_Vfrom A i hTA))
end;

// Transset_Vfrom_succ: Transset(A) ⟹ Vfrom(A, succ(i)) = Pow(Vfrom(A,i))
// (Isabelle name; Vfrom_succ_Transset above is the same fact, kept for consumers)
opaque symbol Transset_Vfrom_succ (A i : τ ι) :
  π (Transset A) → π (Vfrom A (succ i) = Pow (Vfrom A i)) ≔
begin
  assume A i hTA;
  refine Vfrom_succ_Transset A i hTA
end;

// ===========================================================================
// Limit equations
// (Vfrom_Union depends on A_subset_Vfrom; the Limit lemmas depend on Vfrom_Union)
// ===========================================================================

// y ∈ X → Vfrom(A, ⋃X) = ⋃_{y ∈ X} Vfrom(A, y)   (Isabelle Univ.thy:162)
opaque symbol Vfrom_Union (A X y0 : τ ι) :
  π (y0 ∈ X) → π (Vfrom A (Union X) = Union (RepFun X (λ y, Vfrom A y))) ≔
begin
  assume A X y0 hy0;
  refine eq_trans (Vfrom_eq A (Union X)) _;
  refine subset_antisym
    (Un A (Union (RepFun (Union X) (λ j, Pow (Vfrom A j)))))
    (Union (RepFun X (λ y, Vfrom A y))) _ _
  { // A ∪ ⋃_{j∈⋃X} Pow(Vfrom A j)  ⊆  ⋃_{y∈X} Vfrom A y
    refine Un_least A (Union (RepFun (Union X) (λ j, Pow (Vfrom A j))))
      (Union (RepFun X (λ y, Vfrom A y))) _ _
    { // A ⊆ Vfrom A y0 ⊆ ⋃
      refine subset_trans A (Vfrom A y0) (Union (RepFun X (λ y, Vfrom A y)))
        (A_subset_Vfrom A y0) (UN_upper y0 X (λ y, Vfrom A y) hy0) }
    { // ⋃_{j∈⋃X} Pow(Vfrom A j) ⊆ ⋃_{y∈X} Vfrom A y
      refine UN_least (Union X) (Union (RepFun X (λ y, Vfrom A y)))
        (λ j, Pow (Vfrom A j)) _;
      assume j hj;
      have hbex : π (Bex X (λ W, j ∈ W)) { refine UnionE_bex j X hj };
      refine ∃ₑ hbex _; assume W hW;
      have hWX : π (W ∈ X) { refine ∧ₑ₁ hW };
      have hjW : π (j ∈ W) { refine ∧ₑ₂ hW };
      // Pow(Vfrom A j) ⊆ Vfrom A W ⊆ ⋃
      refine subset_trans (Pow (Vfrom A j)) (Vfrom A W)
        (Union (RepFun X (λ y, Vfrom A y)))
        _ (UN_upper W X (λ y, Vfrom A y) hWX);
      rewrite (Vfrom_eq A W);
      refine subset_trans (Pow (Vfrom A j)) (Union (RepFun W (λ k, Pow (Vfrom A k))))
        (Un A (Union (RepFun W (λ k, Pow (Vfrom A k)))))
        (UN_upper j W (λ k, Pow (Vfrom A k)) hjW)
        (Un_upper2 A (Union (RepFun W (λ k, Pow (Vfrom A k))))) } }
  { // ⋃_{y∈X} Vfrom A y  ⊆  A ∪ ⋃_{j∈⋃X} Pow(Vfrom A j)
    refine UN_least X (Un A (Union (RepFun (Union X) (λ j, Pow (Vfrom A j)))))
      (λ y, Vfrom A y) _;
    assume y hyX;
    rewrite (Vfrom_eq A y);
    refine Un_mono A A (Union (RepFun y (λ k, Pow (Vfrom A k)))) (Union (RepFun (Union X) (λ j, Pow (Vfrom A j)))) (subset_refl A) _;
    refine UN_mono y (Union X) (λ k, Pow (Vfrom A k)) (λ j, Pow (Vfrom A j)) _ _
    { assume c hc; refine UnionI c y X hc hyX }
    { assume k hk; refine subset_refl (Pow (Vfrom A k)) } }
end;

// Limit(i) → Vfrom(A, i) = ⋃_{j ∈ i} Vfrom(A, j)   (Isabelle Univ.thy:183)
opaque symbol Limit_Vfrom_eq (A i : τ ι) :
  π (Limit i) → π (Vfrom A i = Union (RepFun i (λ j, Vfrom A j))) ≔
begin
  assume A i hLim;
  have h0i : π (empty ∈ i) { refine ltD empty i (Limit_has_0 i hLim) };
  have hVU : π (Vfrom A (Union i) = Union (RepFun i (λ j, Vfrom A j)))
    { refine Vfrom_Union A i empty h0i };
  refine eq_trans (feq (Vfrom A) (eq_sym (Limit_Union_eq i hLim))) hVU
end;

// Limit(i) → Vset(i) = ⋃_{j ∈ i} Vset(j)   (Limit_Vfrom_eq at A := ∅)
opaque symbol Limit_Vset_eq (i : τ ι) :
  π (Limit i) → π (Vset i = Union (RepFun i (λ j, Vset j))) ≔
begin
  assume i hLim;
  refine Limit_Vfrom_eq empty i hLim
end;

// ===========================================================================
// Recursion equations for Vrec / Vrecursor (Univ.thy:493-521)
// NOT suitable for rewriting: recursive.
// ===========================================================================

// Vrec(a,H) = H(a, λx∈Vset(rank a). Vrec(x,H))
// isa: Vrec
opaque symbol Vrec_eq (a : τ ι) (H : τ ι → τ ι → τ ι) :
  π (Vrec a H = H a (Lambda (Vset (rank a)) (λ x, Vrec x H))) ≔
begin
  assume a H;
  have hOra : π (Ord (rank a)) { refine Ord_rank a };
  have hOsra : π (Ord (succ (rank a))) { refine Ord_succ (rank a) hOra };
  have ha_in : π (a ∈ Vset (succ (rank a)))
    { refine VsetI a (succ (rank a))
        (ltI (rank a) (succ (rank a)) (succI1 (rank a)) hOsra) };
  // the recursive calls g`rank(w)`w collapse to Vrec w H on Vset(rank a)
  have hlam : π (Lambda (Vset (rank a))
        (λ w, fapply (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H z (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)))))) (rank w)) w)
      = Lambda (Vset (rank a)) (λ x, Vrec x H)) {
    refine lam_cong_Ball (Vset (rank a)) (Vset (rank a)) _ _ (eq_refl (Vset (rank a))) _;
    assume w hw;
    have hrw : π (rank w ∈ rank a)
      { refine ltD (rank w) (rank a) (VsetD (rank a) w hOra hw) };
    have hb : π (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H z (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)))))) (rank w)
        = transrec (rank w) (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H z (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)))))
      { refine beta (rank a) (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H z (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2))))) (rank w) hrw };
    rewrite hb;
    refine eq_sym (Vrec_def w H)
  };
  have h1 : π (fapply (transrec (rank a) (λ x2 g, Lambda (Vset (succ x2))
        (λ z, H z (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2))))) a
      = H a (Lambda (Vset (rank a)) (λ x, Vrec x H))) {
    rewrite transrec_eq;
    simplify rule off;
    rewrite (beta (Vset (succ (rank a)))
      (λ z, H z (Lambda (Vset (rank a))
        (λ w, fapply (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z2, H z2 (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)))))) (rank w)) w)))
      a ha_in);
    simplify rule off;
    rewrite hlam;
    reflexivity
  };
  rewrite Vrec_def;
  refine h1
end;

// Vrecursor(H,a) = H(λx∈Vset(rank a). Vrecursor(H,x), a)
// isa: Vrecursor
opaque symbol Vrecursor_eq (H : τ ι → τ ι → τ ι) (a : τ ι) :
  π (Vrecursor H a = H (Lambda (Vset (rank a)) (λ x, Vrecursor H x)) a) ≔
begin
  assume H a;
  have hOra : π (Ord (rank a)) { refine Ord_rank a };
  have hOsra : π (Ord (succ (rank a))) { refine Ord_succ (rank a) hOra };
  have ha_in : π (a ∈ Vset (succ (rank a)))
    { refine VsetI a (succ (rank a))
        (ltI (rank a) (succ (rank a)) (succI1 (rank a)) hOsra) };
  have hlam : π (Lambda (Vset (rank a))
        (λ w, fapply (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z)))) (rank w)) w)
      = Lambda (Vset (rank a)) (λ x, Vrecursor H x)) {
    refine lam_cong_Ball (Vset (rank a)) (Vset (rank a)) _ _ (eq_refl (Vset (rank a))) _;
    assume w hw;
    have hrw : π (rank w ∈ rank a)
      { refine ltD (rank w) (rank a) (VsetD (rank a) w hOra hw) };
    have hb : π (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z)))) (rank w)
        = transrec (rank w) (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z)))
      { refine beta (rank a) (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z))) (rank w) hrw };
    rewrite hb;
    refine eq_sym (Vrecursor_def H w)
  };
  have h1 : π (fapply (transrec (rank a) (λ x2 g, Lambda (Vset (succ x2))
        (λ z, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z))) a
      = H (Lambda (Vset (rank a)) (λ x, Vrecursor H x)) a) {
    rewrite transrec_eq;
    simplify rule off;
    rewrite (beta (Vset (succ (rank a)))
      (λ z, H (Lambda (Vset (rank a))
        (λ w, fapply (fapply (Lambda (rank a)
          (λ xk, transrec xk (λ x2 g, Lambda (Vset (succ x2))
            (λ z2, H (Lambda (Vset x2) (λ w2, fapply (fapply g (rank w2)) w2)) z2)))) (rank w)) w)) z)
      a ha_in);
    simplify rule off;
    rewrite hlam;
    reflexivity
  };
  rewrite Vrecursor_def;
  refine h1
end;

// def_Vrec / def_Vrecursor: the h≡Vrec(_,H) form (avoids re-unfolding h)
opaque symbol def_Vrec (h : τ ι → τ ι) (H : τ ι → τ ι → τ ι)
  (hdef : Π x, π (h x = Vrec x H)) (a : τ ι) :
  π (h a = H a (Lambda (Vset (rank a)) (λ x, h x))) ≔
begin
  assume h H hdef a;
  rewrite (hdef a);
  have hlam : π (Lambda (Vset (rank a)) (λ x, h x) = Lambda (Vset (rank a)) (λ x, Vrec x H))
    { refine lam_cong_Ball (Vset (rank a)) (Vset (rank a)) _ _ (eq_refl (Vset (rank a))) _;
      assume x hx; refine hdef x };
  rewrite hlam;
  refine Vrec_eq a H
end;

opaque symbol def_Vrecursor (h : τ ι → τ ι) (H : τ ι → τ ι → τ ι)
  (hdef : Π x, π (h x = Vrecursor H x)) (a : τ ι) :
  π (h a = H (Lambda (Vset (rank a)) (λ x, h x)) a) ≔
begin
  assume h H hdef a;
  rewrite (hdef a);
  have hlam : π (Lambda (Vset (rank a)) (λ x, h x) = Lambda (Vset (rank a)) (λ x, Vrecursor H x))
    { refine lam_cong_Ball (Vset (rank a)) (Vset (rank a)) _ _ (eq_refl (Vset (rank a))) _;
      assume x hx; refine hdef x };
  rewrite hlam;
  refine Vrecursor_eq H a
end;

// ===========================================================================
// Vfrom applied to Limit ordinals (Isabelle Univ.thy:179-265)
// ===========================================================================

// Limit_VfromE: ⟦a ∈ Vfrom(A,i); ¬R ⟹ Limit(i); ⋀x. ⟦x<i; a ∈ Vfrom(A,x)⟧ ⟹ R⟧ ⟹ R
opaque symbol Limit_VfromE (a A i : τ ι) (R : Prop) :
  π (a ∈ Vfrom A i) → (π (¬ R) → π (Limit i)) →
  (Π (x : τ ι), π (lt x i) → π (a ∈ Vfrom A x) → π R) → π R ≔
begin
  assume a A i R ha hLim hcont;
  refine ∨ₑ (em R) _ _
  { assume hR; refine hR }
  { assume hnR;
    have hL : π (Limit i) { refine hLim hnR };
    have hU : π (a ∈ Union (RepFun i (λ j, Vfrom A j)))
      { refine ind_eq (eq_sym (Limit_Vfrom_eq A i hL)) (λ w, a ∈ w) ha };
    refine ∃ₑ (UnionE_bex a (RepFun i (λ j, Vfrom A j)) hU) _;
    assume S hS;
    refine ∃ₑ (∧ₑ₁ (RepFun_iff S i (λ j, Vfrom A j)) (∧ₑ₁ hS)) _;
    assume x hx;
    refine hcont x (ltI x i (∧ₑ₁ hx) (Limit_is_Ord i hL))
      (ind_eq (eq_sym (∧ₑ₂ hx)) (λ w, a ∈ w) (∧ₑ₂ hS)) }
end;

// singleton_in_VLimit: ⟦a ∈ Vfrom(A,i); Limit(i)⟧ ⟹ {a} ∈ Vfrom(A,i)
opaque symbol singleton_in_VLimit (a A i : τ ι) :
  π (a ∈ Vfrom A i) → π (Limit i) → π (singleton a ∈ Vfrom A i) ≔
begin
  assume a A i ha hL;
  refine Limit_VfromE a A i (singleton a ∈ Vfrom A i) ha (λ _, hL) _;
  assume x hx hax;
  refine VfromI (singleton a) A (succ x) i (singleton_in_Vfrom a A x hax)
    (priv_succ_lt_Limit x i hL hx)
end;

// Vfrom_UnI1 = Un_upper1 [THEN subset_refl [THEN Vfrom_mono, THEN subsetD]]:
//   c ∈ Vfrom(A,i) ⟹ c ∈ Vfrom(A, i ∪ j)
opaque symbol Vfrom_UnI1 (c A i j : τ ι) :
  π (c ∈ Vfrom A i) → π (c ∈ Vfrom A (Un i j)) ≔
begin
  assume c A i j hc;
  refine Vfrom_mono A A i (Un i j) (subset_refl A) (Un_upper1 i j) c hc
end;

// Vfrom_UnI2 = Un_upper2 [THEN subset_refl [THEN Vfrom_mono, THEN subsetD]]:
//   c ∈ Vfrom(A,j) ⟹ c ∈ Vfrom(A, i ∪ j)
opaque symbol Vfrom_UnI2 (c A i j : τ ι) :
  π (c ∈ Vfrom A j) → π (c ∈ Vfrom A (Un i j)) ≔
begin
  assume c A i j hc;
  refine Vfrom_mono A A j (Un i j) (subset_refl A) (Un_upper2 i j) c hc
end;

// Upair_in_VLimit: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i)⟧ ⟹ {a,b} ∈ Vfrom(A,i)
opaque symbol Upair_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (Upair a b ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL;
  refine Limit_VfromE a A i (Upair a b ∈ Vfrom A i) ha (λ _, hL) _;
  assume x hx hax;
  refine Limit_VfromE b A i (Upair a b ∈ Vfrom A i) hb (λ _, hL) _;
  assume y hy hby;
  refine VfromI (Upair a b) A (succ (Un x y)) i
    (Upair_in_Vfrom a b A (Un x y) (Vfrom_UnI1 a A x y hax) (Vfrom_UnI2 b A x y hby))
    (priv_succ_lt_Limit (Un x y) i hL (Un_least_lt_h x y i hx hy))
end;

opaque symbol doubleton_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (cons a (singleton b) ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL; rewrite doubleton_eq_Upair a b; refine Upair_in_VLimit a b A i ha hb hL
end;


// Pair_in_VLimit: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i)⟧ ⟹ ⟨a,b⟩ ∈ Vfrom(A,i)
opaque symbol Pair_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (Pair a b ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL;
  refine Limit_VfromE a A i (Pair a b ∈ Vfrom A i) ha (λ _, hL) _;
  assume x hx hax;
  refine Limit_VfromE b A i (Pair a b ∈ Vfrom A i) hb (λ _, hL) _;
  assume y hy hby;
  refine VfromI (Pair a b) A (succ (succ (Un x y))) i
    (Pair_in_Vfrom a b A (Un x y) (Vfrom_UnI1 a A x y hax) (Vfrom_UnI2 b A x y hby))
    (priv_succ_lt_Limit (succ (Un x y)) i hL
      (priv_succ_lt_Limit (Un x y) i hL (Un_least_lt_h x y i hx hy)))
end;

// product_VLimit: Limit(i) ⟹ Vfrom(A,i) * Vfrom(A,i) ⊆ Vfrom(A,i)
opaque symbol product_VLimit (A i : τ ι) :
  π (Limit i) → π (Sigma (Vfrom A i) (λ _, Vfrom A i) ⊆ Vfrom A i) ≔
begin
  assume A i hL p hp;
  refine ∃ₑ (SigmaD p (Vfrom A i) (λ _, Vfrom A i) hp) _;
  assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _;
  assume y hy;
  refine ind_eq (∧ₑ₂ hy) (λ w, w ∈ Vfrom A i) (Pair_in_VLimit x y A i (∧ₑ₁ hx) (∧ₑ₁ hy) hL)
end;

// Sigma_subset_VLimit = subset_trans [OF Sigma_mono product_VLimit]:
//   ⟦X ⊆ Vfrom(A,i); ⋀x. x ∈ X ⟹ B(x) ⊆ Vfrom(A,i); Limit(i)⟧ ⟹ Sigma(X,B) ⊆ Vfrom(A,i)
opaque symbol Sigma_subset_VLimit (X : τ ι) (B : τ ι → τ ι) (A i : τ ι) :
  π (X ⊆ Vfrom A i) → (Π (x : τ ι), π (x ∈ X) → π (B x ⊆ Vfrom A i)) → π (Limit i) →
  π (Sigma X B ⊆ Vfrom A i) ≔
begin
  assume X B A i hX hB hL;
  refine subset_trans (Sigma X B) (Sigma (Vfrom A i) (λ _, Vfrom A i)) (Vfrom A i)
    (Sigma_mono X (Vfrom A i) B (λ _, Vfrom A i) hX hB) (product_VLimit A i hL)
end;

// nat_subset_VLimit = subset_trans [OF nat_le_Limit [THEN le_imp_subset] i_subset_Vfrom]:
//   Limit(i) ⟹ nat ⊆ Vfrom(A,i)
opaque symbol nat_subset_VLimit (A i : τ ι) :
  π (Limit i) → π (omega ⊆ Vfrom A i) ≔
begin
  assume A i hL;
  refine subset_trans omega i (Vfrom A i)
    (le_imp_subset omega i (nat_le_Limit i hL)) (i_subset_Vfrom A i)
end;

// nat_into_VLimit: ⟦n ∈ nat; Limit(i)⟧ ⟹ n ∈ Vfrom(A,i)
opaque symbol nat_into_VLimit (n A i : τ ι) :
  π (n ∈ omega) → π (Limit i) → π (n ∈ Vfrom A i) ≔
begin
  assume n A i hn hL;
  refine nat_subset_VLimit A i hL n hn
end;

// zero_in_VLimit = Limit_has_0 [THEN ltD, THEN zero_in_Vfrom]:  Limit(i) ⟹ 0 ∈ Vfrom(A,i)
opaque symbol zero_in_VLimit (A i : τ ι) :
  π (Limit i) → π (empty ∈ Vfrom A i) ≔
begin
  assume A i hL;
  refine zero_in_Vfrom empty i A (ltD empty i (Limit_has_0 i hL))
end;

// one_in_VLimit: Limit(i) ⟹ 1 ∈ Vfrom(A,i)
opaque symbol one_in_VLimit (A i : τ ι) :
  π (Limit i) → π (one ∈ Vfrom A i) ≔
begin
  assume A i hL;
  refine nat_into_VLimit one A i nat_1I hL
end;

// Inl_in_VLimit: ⟦a ∈ Vfrom(A,i); Limit(i)⟧ ⟹ Inl(a) ∈ Vfrom(A,i)
opaque symbol Inl_in_VLimit (a A i : τ ι) :
  π (a ∈ Vfrom A i) → π (Limit i) → π (Su.Inl a ∈ Vfrom A i) ≔
begin
  assume a A i ha hL;
  rewrite Su.Inl_def;
  refine Pair_in_VLimit empty a A i (zero_in_VLimit A i hL) ha hL
end;

// Inr_in_VLimit: ⟦b ∈ Vfrom(A,i); Limit(i)⟧ ⟹ Inr(b) ∈ Vfrom(A,i)
opaque symbol Inr_in_VLimit (b A i : τ ι) :
  π (b ∈ Vfrom A i) → π (Limit i) → π (Su.Inr b ∈ Vfrom A i) ≔
begin
  assume b A i hb hL;
  rewrite Su.Inr_def;
  refine Pair_in_VLimit one b A i (one_in_VLimit A i hL) hb hL
end;

// sum_VLimit: Limit(i) ⟹ Vfrom(C,i)+Vfrom(C,i) ⊆ Vfrom(C,i)
opaque symbol sum_VLimit (C i : τ ι) :
  π (Limit i) → π (Su.sum (Vfrom C i) (Vfrom C i) ⊆ Vfrom C i) ≔
begin
  assume C i hL u hu;
  refine Su.sumE u (Vfrom C i) (Vfrom C i) (u ∈ Vfrom C i) hu _ _
  { assume x hx hux;
    refine ind_eq hux (λ w, w ∈ Vfrom C i) (Inl_in_VLimit x C i hx hL) }
  { assume y hy huy;
    refine ind_eq huy (λ w, w ∈ Vfrom C i) (Inr_in_VLimit y C i hy hL) }
end;

// sum_subset_VLimit = subset_trans [OF sum_mono sum_VLimit]:
//   ⟦A ⊆ Vfrom(C,i); B ⊆ Vfrom(C,i); Limit(i)⟧ ⟹ A+B ⊆ Vfrom(C,i)
opaque symbol sum_subset_VLimit (A B C i : τ ι) :
  π (A ⊆ Vfrom C i) → π (B ⊆ Vfrom C i) → π (Limit i) → π (Su.sum A B ⊆ Vfrom C i) ≔
begin
  assume A B C i hA hB hL;
  refine subset_trans (Su.sum A B) (Su.sum (Vfrom C i) (Vfrom C i)) (Vfrom C i)
    (sum_mono_h A B (Vfrom C i) (Vfrom C i) hA hB) (sum_VLimit C i hL)
end;

// ===========================================================================
// Properties assuming Transset(A) (Isabelle Univ.thy:269-405)
// ===========================================================================

// Transset_Pair_subset: ⟦⟨a,b⟩ ⊆ C; Transset(C)⟧ ⟹ a ∈ C ∧ b ∈ C
opaque symbol Transset_Pair_subset (a b C : τ ι) :
  π (Pair a b ⊆ C) → π (Transset C) → π (a ∈ C ∧ b ∈ C) ≔
begin
  assume a b C hsub hT;
  apply ∧ᵢ
  { refine ∃ₑ (Pair_fst_mem_h a b) _; assume x hx;
    refine TranssetD C x hT (hsub x (∧ₑ₁ hx)) a (∧ₑ₂ hx) }
  { refine ∃ₑ (Pair_snd_mem_h a b) _; assume x hx;
    refine TranssetD C x hT (hsub x (∧ₑ₁ hx)) b (∧ₑ₂ hx) }
end;

// Transset_Pair_subset_VLimit:
//   ⟦⟨a,b⟩ ⊆ Vfrom(A,i); Transset(A); Limit(i)⟧ ⟹ ⟨a,b⟩ ∈ Vfrom(A,i)
opaque symbol Transset_Pair_subset_VLimit (a b A i : τ ι) :
  π (Pair a b ⊆ Vfrom A i) → π (Transset A) → π (Limit i) → π (Pair a b ∈ Vfrom A i) ≔
begin
  assume a b A i hsub hT hL;
  have hab : π (a ∈ Vfrom A i ∧ b ∈ Vfrom A i)
    { refine Transset_Pair_subset a b (Vfrom A i) hsub (Transset_Vfrom A i hT) };
  refine Pair_in_VLimit a b A i (∧ₑ₁ hab) (∧ₑ₂ hab) hL
end;

// Union_in_Vfrom: ⟦X ∈ Vfrom(A,j); Transset(A)⟧ ⟹ ⋃(X) ∈ Vfrom(A, succ(j))
opaque symbol Union_in_Vfrom (X A j : τ ι) :
  π (X ∈ Vfrom A j) → π (Transset A) → π (Union X ∈ Vfrom A (succ j)) ≔
begin
  assume X A j hX hT;
  have hTV : π (Transset (Vfrom A j)) { refine Transset_Vfrom A j hT };
  refine subset_mem_Vfrom (Union X) A j _;
  assume z hz;
  refine ∃ₑ (UnionE_bex z X hz) _; assume Y hY;
  refine TranssetD (Vfrom A j) Y hTV (TranssetD (Vfrom A j) X hTV hX Y (∧ₑ₁ hY)) z (∧ₑ₂ hY)
end;

// Union_in_VLimit: ⟦X ∈ Vfrom(A,i); Limit(i); Transset(A)⟧ ⟹ ⋃(X) ∈ Vfrom(A,i)
opaque symbol Union_in_VLimit (X A i : τ ι) :
  π (X ∈ Vfrom A i) → π (Limit i) → π (Transset A) → π (Union X ∈ Vfrom A i) ≔
begin
  assume X A i hX hL hT;
  refine Limit_VfromE X A i (Union X ∈ Vfrom A i) hX (λ _, hL) _;
  assume x hx hXx;
  refine VfromI (Union X) A (succ x) i (Union_in_Vfrom X A x hXx hT)
    (priv_succ_lt_Limit x i hL hx)
end;

// in_VLimit — general theorem for membership in Vfrom(A,i) when i is a limit:
//   ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i);
//    ⋀x y j. ⟦j<i; 1∈j; x ∈ Vfrom(A,j); y ∈ Vfrom(A,j)⟧ ⟹ ∃k. h(x,y) ∈ Vfrom(A,k) ∧ k<i⟧
//   ⟹ h(a,b) ∈ Vfrom(A,i)
opaque symbol in_VLimit (a b A i : τ ι) (h : τ ι → τ ι → τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) →
  (Π (x y j : τ ι), π (lt j i) → π (one ∈ j) → π (x ∈ Vfrom A j) → π (y ∈ Vfrom A j) →
     π (`∃ (k : τ ι), h x y ∈ Vfrom A k ∧ lt k i)) →
  π (h a b ∈ Vfrom A i) ≔
begin
  assume a b A i h ha hb hL hstep;
  refine Limit_VfromE a A i (h a b ∈ Vfrom A i) ha (λ _, hL) _;
  assume x hx hax;
  refine Limit_VfromE b A i (h a b ∈ Vfrom A i) hb (λ _, hL) _;
  assume y hy hby;
  have h2 : π (lt (succ one) i)
    { refine priv_succ_lt_Limit one i hL (priv_succ_lt_Limit empty i hL (Limit_has_0 i hL)) };
  have hj : π (lt (Un (Un x y) (succ one)) i)
    { refine Un_least_lt_h (Un x y) (succ one) i (Un_least_lt_h x y i hx hy) h2 };
  have h1j : π (one ∈ Un (Un x y) (succ one))
    { refine UnI2 one (Un x y) (succ one) (succI1 one) };
  have ha' : π (a ∈ Vfrom A (Un (Un x y) (succ one)))
    { refine Vfrom_UnI1 a A (Un x y) (succ one) (Vfrom_UnI1 a A x y hax) };
  have hb' : π (b ∈ Vfrom A (Un (Un x y) (succ one)))
    { refine Vfrom_UnI1 b A (Un x y) (succ one) (Vfrom_UnI2 b A x y hby) };
  refine ∃ₑ (hstep a b (Un (Un x y) (succ one)) hj h1j ha' hb') _;
  assume k hk;
  refine VfromI (h a b) A k i (∧ₑ₁ hk) (∧ₑ₂ hk)
end;

// a, b ∈ Vfrom(A,j), Transset(A) ⟹ a*b ⊆ Vfrom(A, succ(succ(j)))
private opaque symbol priv_prod_subset_Vfrom (a b A j : τ ι) :
  π (a ∈ Vfrom A j) → π (b ∈ Vfrom A j) → π (Transset A) →
  π (Sigma a (λ _, b) ⊆ Vfrom A (succ (succ j))) ≔
begin
  assume a b A j ha hb hT;
  have hTV : π (Transset (Vfrom A j)) { refine Transset_Vfrom A j hT };
  assume p hp;
  refine ∃ₑ (SigmaD p a (λ _, b) hp) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  refine ind_eq (∧ₑ₂ hy) (λ w, w ∈ Vfrom A (succ (succ j)))
    (Pair_in_Vfrom x y A j (TranssetD (Vfrom A j) a hTV ha x (∧ₑ₁ hx))
      (TranssetD (Vfrom A j) b hTV hb y (∧ₑ₁ hy)))
end;

// prod_in_Vfrom: ⟦a ∈ Vfrom(A,j); b ∈ Vfrom(A,j); Transset(A)⟧
//                ⟹ a*b ∈ Vfrom(A, succ(succ(succ(j))))
opaque symbol prod_in_Vfrom (a b A j : τ ι) :
  π (a ∈ Vfrom A j) → π (b ∈ Vfrom A j) → π (Transset A) →
  π (Sigma a (λ _, b) ∈ Vfrom A (succ (succ (succ j)))) ≔
begin
  assume a b A j ha hb hT;
  refine subset_mem_Vfrom (Sigma a (λ _, b)) A (succ (succ j))
    (priv_prod_subset_Vfrom a b A j ha hb hT)
end;

// prod_in_VLimit: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i); Transset(A)⟧ ⟹ a*b ∈ Vfrom(A,i)
opaque symbol prod_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (Transset A) →
  π (Sigma a (λ _, b) ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL hT;
  refine in_VLimit a b A i (λ x y, Sigma x (λ _, y)) ha hb hL _;
  assume x y j hj h1 hx hy;
  refine ∃ᵢ (succ (succ (succ j))) (∧ᵢ (prod_in_Vfrom x y A j hx hy hT) _);
  refine priv_succ_lt_Limit (succ (succ j)) i hL
    (priv_succ_lt_Limit (succ j) i hL (priv_succ_lt_Limit j i hL hj))
end;

// sum_in_Vfrom: ⟦a ∈ Vfrom(A,j); b ∈ Vfrom(A,j); Transset(A); 1∈j⟧
//               ⟹ a+b ∈ Vfrom(A, succ(succ(succ(j))))
opaque symbol sum_in_Vfrom (a b A j : τ ι) :
  π (a ∈ Vfrom A j) → π (b ∈ Vfrom A j) → π (Transset A) → π (one ∈ j) →
  π (Su.sum a b ∈ Vfrom A (succ (succ (succ j)))) ≔
begin
  assume a b A j ha hb hT h1;
  have hTV : π (Transset (Vfrom A j)) { refine Transset_Vfrom A j hT };
  have h0V : π (empty ∈ Vfrom A j) { refine zero_in_Vfrom one j A h1 };
  have h1V : π (one ∈ Vfrom A j) { refine i_subset_Vfrom A j one h1 };
  refine subset_mem_Vfrom (Su.sum a b) A (succ (succ j)) _;
  assume u hu;
  refine Su.sumE u a b (u ∈ Vfrom A (succ (succ j))) hu _ _
  { assume x hx hux;
    rewrite hux; rewrite Su.Inl_def;
    refine Pair_in_Vfrom empty x A j h0V (TranssetD (Vfrom A j) a hTV ha x hx) }
  { assume y hy huy;
    rewrite huy; rewrite Su.Inr_def;
    refine Pair_in_Vfrom one y A j h1V (TranssetD (Vfrom A j) b hTV hb y hy) }
end;

// sum_in_VLimit: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i); Transset(A)⟧ ⟹ a+b ∈ Vfrom(A,i)
opaque symbol sum_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (Transset A) →
  π (Su.sum a b ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL hT;
  refine in_VLimit a b A i (λ x y, Su.sum x y) ha hb hL _;
  assume x y j hj h1 hx hy;
  refine ∃ᵢ (succ (succ (succ j))) (∧ᵢ (sum_in_Vfrom x y A j hx hy hT h1) _);
  refine priv_succ_lt_Limit (succ (succ j)) i hL
    (priv_succ_lt_Limit (succ j) i hL (priv_succ_lt_Limit j i hL hj))
end;

// fun_in_Vfrom: ⟦a ∈ Vfrom(A,j); b ∈ Vfrom(A,j); Transset(A)⟧
//               ⟹ a->b ∈ Vfrom(A, succ(succ(succ(succ(j)))))
opaque symbol fun_in_Vfrom (a b A j : τ ι) :
  π (a ∈ Vfrom A j) → π (b ∈ Vfrom A j) → π (Transset A) →
  π (Pi a (λ _, b) ∈ Vfrom A (succ (succ (succ (succ j))))) ≔
begin
  assume a b A j ha hb hT;
  refine subset_mem_Vfrom (Pi a (λ _, b)) A (succ (succ (succ j))) _;
  assume f hf;
  refine subset_mem_Vfrom f A (succ (succ j)) _;
  refine subset_trans f (Sigma a (λ _, b)) (Vfrom A (succ (succ j)))
    (∧ₑ₁ (∧ₑ₂ (∧ₑ₁ (Pi_iff f a (λ _, b)) hf))) (priv_prod_subset_Vfrom a b A j ha hb hT)
end;

// fun_in_VLimit: ⟦a ∈ Vfrom(A,i); b ∈ Vfrom(A,i); Limit(i); Transset(A)⟧ ⟹ a->b ∈ Vfrom(A,i)
opaque symbol fun_in_VLimit (a b A i : τ ι) :
  π (a ∈ Vfrom A i) → π (b ∈ Vfrom A i) → π (Limit i) → π (Transset A) →
  π (Pi a (λ _, b) ∈ Vfrom A i) ≔
begin
  assume a b A i ha hb hL hT;
  refine in_VLimit a b A i (λ x y, Pi x (λ _, y)) ha hb hL _;
  assume x y j hj h1 hx hy;
  refine ∃ᵢ (succ (succ (succ (succ j)))) (∧ᵢ (fun_in_Vfrom x y A j hx hy hT) _);
  refine priv_succ_lt_Limit (succ (succ (succ j))) i hL
    (priv_succ_lt_Limit (succ (succ j)) i hL
      (priv_succ_lt_Limit (succ j) i hL (priv_succ_lt_Limit j i hL hj)))
end;

// Pow_in_Vfrom: ⟦a ∈ Vfrom(A,j); Transset(A)⟧ ⟹ Pow(a) ∈ Vfrom(A, succ(succ(j)))
opaque symbol Pow_in_Vfrom (a A j : τ ι) :
  π (a ∈ Vfrom A j) → π (Transset A) → π (Pow a ∈ Vfrom A (succ (succ j))) ≔
begin
  assume a A j ha hT;
  have hTV : π (Transset (Vfrom A j)) { refine Transset_Vfrom A j hT };
  refine subset_mem_Vfrom (Pow a) A (succ j) _;
  assume x hx;
  refine subset_mem_Vfrom x A j _;
  refine subset_trans x a (Vfrom A j) (PowD x a hx) (TranssetD (Vfrom A j) a hTV ha)
end;

// Pow_in_VLimit: ⟦a ∈ Vfrom(A,i); Limit(i); Transset(A)⟧ ⟹ Pow(a) ∈ Vfrom(A,i)
opaque symbol Pow_in_VLimit (a A i : τ ι) :
  π (a ∈ Vfrom A i) → π (Limit i) → π (Transset A) → π (Pow a ∈ Vfrom A i) ≔
begin
  assume a A i ha hL hT;
  refine Limit_VfromE a A i (Pow a ∈ Vfrom A i) ha (λ _, hL) _;
  assume x hx hax;
  refine VfromI (Pow a) A (succ (succ x)) i (Pow_in_Vfrom a A x hax hT)
    (priv_succ_lt_Limit (succ x) i hL (priv_succ_lt_Limit x i hL hx))
end;

// ===========================================================================
// The set Vset(i) (Isabelle Univ.thy:407-488)
// ===========================================================================

// Finite_Vset: i ∈ nat ⟹ Finite(Vset(i))
opaque symbol Finite_Vset (i : τ ι) :
  π (i ∈ omega) → π (Ca.Finite (Vset i)) ≔
begin
  assume i hi;
  have hall : π (Ball omega (λ n, Ca.Finite (Vset n))) {
    refine nat_induct_ball (λ n, Ca.Finite (Vset n)) _ _
    { refine ind_eq Vset_0 (λ w, Ca.Finite w) Ca.Finite_0 }
    { assume n hn IH;
      refine ind_eq (Vset_succ n) (λ w, Ca.Finite w) (Ca.Finite_Pow (Vset n) IH) }
  };
  refine hall i hi
end;

// arg_subset_Vset_rank: a ⊆ Vset(rank(a))
opaque symbol arg_subset_Vset_rank (a : τ ι) :
  π (a ⊆ Vset (rank a)) ≔
begin
  assume a x hx;
  refine VsetI x (rank a) (rank_lt x a hx)
end;

// Int_Vset_subset: ⟦⋀i. Ord(i) ⟹ a ∩ Vset(i) ⊆ b⟧ ⟹ a ⊆ b
opaque symbol Int_Vset_subset (a b : τ ι) :
  (Π (i : τ ι), π (Ord i) → π (Int a (Vset i) ⊆ b)) → π (a ⊆ b) ≔
begin
  assume a b h x hx;
  refine h (rank a) (Ord_rank a) x
    (IntI x a (Vset (rank a)) hx (arg_subset_Vset_rank a x hx))
end;

// rank_Inl: rank(a) < rank(Inl(a))
opaque symbol rank_Inl (a : τ ι) :
  π (lt (rank a) (rank (Su.Inl a))) ≔
begin
  assume a;
  rewrite Su.Inl_def;
  refine rank_pair2 empty a
end;

// rank_Inr: rank(a) < rank(Inr(a))
opaque symbol rank_Inr (a : τ ι) :
  π (lt (rank a) (rank (Su.Inr a))) ≔
begin
  assume a;
  rewrite Su.Inr_def;
  refine rank_pair2 one a
end;

// ===========================================================================
// The datatype universe univ(A) = Vfrom(A,nat) (Isabelle Univ.thy:523-667)
// ===========================================================================

// univ(A) is Vfrom(A,nat): transport membership / inclusion across univ_def.
private opaque symbol priv_univ_in (a A : τ ι) :
  π (a ∈ univ A) → π (a ∈ Vfrom A omega) ≔
begin
  assume a A ha;
  refine ind_eq (eq_sym (univ_def A)) (λ w, a ∈ w) ha
end;

private opaque symbol priv_univ_out (a A : τ ι) :
  π (a ∈ Vfrom A omega) → π (a ∈ univ A) ≔
begin
  assume a A ha;
  refine ind_eq (univ_def A) (λ w, a ∈ w) ha
end;

private opaque symbol priv_univ_sub_in (X A : τ ι) :
  π (X ⊆ univ A) → π (X ⊆ Vfrom A omega) ≔
begin
  assume X A hX x hx;
  refine priv_univ_in x A (hX x hx)
end;

private opaque symbol priv_univ_sub_out (X A : τ ι) :
  π (X ⊆ Vfrom A omega) → π (X ⊆ univ A) ≔
begin
  assume X A hX x hx;
  refine priv_univ_out x A (hX x hx)
end;

// univ_mono: A<=B ⟹ univ(A) ⊆ univ(B)
opaque symbol univ_mono (A B : τ ι) :
  π (A ⊆ B) → π (univ A ⊆ univ B) ≔
begin
  assume A B hAB;
  rewrite (univ_def A); rewrite (univ_def B);
  refine Vfrom_mono A B omega omega hAB (subset_refl omega)
end;

// Transset_univ: Transset(A) ⟹ Transset(univ(A))
opaque symbol Transset_univ (A : τ ι) :
  π (Transset A) → π (Transset (univ A)) ≔
begin
  assume A hT;
  rewrite univ_def;
  refine Transset_Vfrom A omega hT
end;

// univ_eq_UN: univ(A) = (⋃i∈nat. Vfrom(A,i))
opaque symbol univ_eq_UN (A : τ ι) :
  π (univ A = Union (RepFun omega (λ i, Vfrom A i))) ≔
begin
  assume A;
  refine eq_trans (univ_def A) (Limit_Vfrom_eq A omega Limit_omega)
end;

// subset_univ_eq_Int: c ⊆ univ(A) ⟹ c = (⋃i∈nat. c ∩ Vfrom(A,i))
opaque symbol subset_univ_eq_Int (c A : τ ι) :
  π (c ⊆ univ A) → π (c = Union (RepFun omega (λ i, Int c (Vfrom A i)))) ≔
begin
  assume c A hc;
  refine subset_antisym c (Union (RepFun omega (λ i, Int c (Vfrom A i)))) _ _
  { assume x hx;
    have hxU : π (x ∈ Union (RepFun omega (λ i, Vfrom A i)))
      { refine ind_eq (eq_sym (univ_eq_UN A)) (λ w, x ∈ w) (hc x hx) };
    refine ∃ₑ (UnionE_bex x (RepFun omega (λ i, Vfrom A i)) hxU) _; assume S hS;
    refine ∃ₑ (∧ₑ₁ (RepFun_iff S omega (λ i, Vfrom A i)) (∧ₑ₁ hS)) _; assume n hn;
    refine UnionI x (Int c (Vfrom A n)) (RepFun omega (λ i, Int c (Vfrom A i)))
      (IntI x c (Vfrom A n) hx (ind_eq (eq_sym (∧ₑ₂ hn)) (λ w, x ∈ w) (∧ₑ₂ hS)))
      (RepFunI n omega (λ i, Int c (Vfrom A i)) (∧ₑ₁ hn)) }
  { refine UN_least omega c (λ i, Int c (Vfrom A i)) _;
    assume i hi;
    refine Int_lower1 c (Vfrom A i) }
end;

// univ_Int_Vfrom_subset: ⟦a ⊆ univ(X); ⋀i. i ∈ nat ⟹ a ∩ Vfrom(X,i) ⊆ b⟧ ⟹ a ⊆ b
opaque symbol univ_Int_Vfrom_subset (a b X : τ ι) :
  π (a ⊆ univ X) → (Π (i : τ ι), π (i ∈ omega) → π (Int a (Vfrom X i) ⊆ b)) →
  π (a ⊆ b) ≔
begin
  assume a b X ha hi;
  refine ind_eq (subset_univ_eq_Int a X ha) (λ w, w ⊆ b) _;
  refine UN_least omega b (λ i, Int a (Vfrom X i)) hi
end;

// univ_Int_Vfrom_eq:
//   ⟦a ⊆ univ(X); b ⊆ univ(X); ⋀i. i ∈ nat ⟹ a ∩ Vfrom(X,i) = b ∩ Vfrom(X,i)⟧ ⟹ a = b
opaque symbol univ_Int_Vfrom_eq (a b X : τ ι) :
  π (a ⊆ univ X) → π (b ⊆ univ X) →
  (Π (i : τ ι), π (i ∈ omega) → π (Int a (Vfrom X i) = Int b (Vfrom X i))) →
  π (a = b) ≔
begin
  assume a b X ha hb heq;
  refine subset_antisym a b _ _
  { refine univ_Int_Vfrom_subset a b X ha _;
    assume i hi;
    refine subset_trans (Int a (Vfrom X i)) (Int b (Vfrom X i)) b
      (eq_subset (Int a (Vfrom X i)) (Int b (Vfrom X i)) (heq i hi))
      (Int_lower1 b (Vfrom X i)) }
  { refine univ_Int_Vfrom_subset b a X hb _;
    assume i hi;
    refine subset_trans (Int b (Vfrom X i)) (Int a (Vfrom X i)) a
      (eq_subset (Int b (Vfrom X i)) (Int a (Vfrom X i)) (eq_sym (heq i hi)))
      (Int_lower1 a (Vfrom X i)) }
end;

// zero_in_univ: 0 ∈ univ(A)
opaque symbol zero_in_univ (A : τ ι) : π (empty ∈ univ A) ≔
begin
  assume A;
  refine priv_univ_out empty A (zero_in_Vfrom empty omega A zero_in_omega)
end;

// zero_subset_univ: {0} ⊆ univ(A)
opaque symbol zero_subset_univ (A : τ ι) : π (singleton empty ⊆ univ A) ≔
begin
  assume A x hx;
  refine ind_eq (singletonD x empty hx) (λ w, w ∈ univ A) (zero_in_univ A)
end;

// A_subset_univ: A ⊆ univ(A)
opaque symbol A_subset_univ (A : τ ι) : π (A ⊆ univ A) ≔
begin
  assume A;
  refine priv_univ_sub_out A A (A_subset_Vfrom A omega)
end;

// A_into_univ = A_subset_univ [THEN subsetD]:  c ∈ A ⟹ c ∈ univ(A)
opaque symbol A_into_univ (A c : τ ι) :
  π (c ∈ A) → π (c ∈ univ A) ≔
begin
  assume A c hc;
  refine A_subset_univ A c hc
end;

// singleton_in_univ: a ∈ univ(A) ⟹ {a} ∈ univ(A)
opaque symbol singleton_in_univ (a A : τ ι) :
  π (a ∈ univ A) → π (singleton a ∈ univ A) ≔
begin
  assume a A ha;
  refine priv_univ_out (singleton a) A
    (singleton_in_VLimit a A omega (priv_univ_in a A ha) Limit_omega)
end;

// Upair_in_univ: ⟦a ∈ univ(A); b ∈ univ(A)⟧ ⟹ {a,b} ∈ univ(A)
opaque symbol Upair_in_univ (a b A : τ ι) :
  π (a ∈ univ A) → π (b ∈ univ A) → π (Upair a b ∈ univ A) ≔
begin
  assume a b A ha hb;
  refine priv_univ_out (Upair a b) A
    (Upair_in_VLimit a b A omega (priv_univ_in a A ha) (priv_univ_in b A hb) Limit_omega)
end;

opaque symbol doubleton_in_univ (a b A : τ ι) :
  π (a ∈ univ A) → π (b ∈ univ A) → π (cons a (singleton b) ∈ univ A) ≔
begin
  assume a b A ha hb; rewrite doubleton_eq_Upair a b; refine Upair_in_univ a b A ha hb
end;


// Pair_in_univ: ⟦a ∈ univ(A); b ∈ univ(A)⟧ ⟹ ⟨a,b⟩ ∈ univ(A)
opaque symbol Pair_in_univ (a b A : τ ι) :
  π (a ∈ univ A) → π (b ∈ univ A) → π (Pair a b ∈ univ A) ≔
begin
  assume a b A ha hb;
  refine priv_univ_out (Pair a b) A
    (Pair_in_VLimit a b A omega (priv_univ_in a A ha) (priv_univ_in b A hb) Limit_omega)
end;

// Union_in_univ: ⟦X ∈ univ(A); Transset(A)⟧ ⟹ ⋃(X) ∈ univ(A)
opaque symbol Union_in_univ (X A : τ ι) :
  π (X ∈ univ A) → π (Transset A) → π (Union X ∈ univ A) ≔
begin
  assume X A hX hT;
  refine priv_univ_out (Union X) A
    (Union_in_VLimit X A omega (priv_univ_in X A hX) Limit_omega hT)
end;

// product_univ: univ(A)*univ(A) ⊆ univ(A)
opaque symbol product_univ (A : τ ι) :
  π (Sigma (univ A) (λ _, univ A) ⊆ univ A) ≔
begin
  assume A;
  rewrite univ_def;
  refine product_VLimit A omega Limit_omega
end;

// nat_subset_univ: nat ⊆ univ(A)
opaque symbol nat_subset_univ (A : τ ι) : π (omega ⊆ univ A) ≔
begin
  assume A;
  refine priv_univ_sub_out omega A (i_subset_Vfrom A omega)
end;

// nat_into_univ: n ∈ nat ⟹ n ∈ univ(A)
opaque symbol nat_into_univ (n A : τ ι) :
  π (n ∈ omega) → π (n ∈ univ A) ≔
begin
  assume n A hn;
  refine nat_subset_univ A n hn
end;

// one_in_univ: 1 ∈ univ(A)
opaque symbol one_in_univ (A : τ ι) : π (one ∈ univ A) ≔
begin
  assume A;
  refine priv_univ_out one A (one_in_VLimit A omega Limit_omega)
end;

// two_in_univ: 2 ∈ univ(A)
opaque symbol two_in_univ (A : τ ι) : π (succ one ∈ univ A) ≔
begin
  assume A;
  refine nat_into_univ (succ one) A (succ_in_omega one nat_1I)
end;

// bool_subset_univ: bool ⊆ univ(A)
opaque symbol bool_subset_univ (A : τ ι) : π (bool_set ⊆ univ A) ≔
begin
  assume A x hx;
  refine ∨ₑ (∧ₑ₁ (bool_iff x) hx) _ _
  { assume h0; refine ind_eq h0 (λ w, w ∈ univ A) (zero_in_univ A) }
  { assume h1; refine ind_eq h1 (λ w, w ∈ univ A) (one_in_univ A) }
end;

// bool_into_univ = bool_subset_univ [THEN subsetD]:  c ∈ bool ⟹ c ∈ univ(A)
opaque symbol bool_into_univ (A c : τ ι) :
  π (c ∈ bool_set) → π (c ∈ univ A) ≔
begin
  assume A c hc;
  refine bool_subset_univ A c hc
end;

// Inl_in_univ: a ∈ univ(A) ⟹ Inl(a) ∈ univ(A)
opaque symbol Inl_in_univ (a A : τ ι) :
  π (a ∈ univ A) → π (Su.Inl a ∈ univ A) ≔
begin
  assume a A ha;
  refine priv_univ_out (Su.Inl a) A (Inl_in_VLimit a A omega (priv_univ_in a A ha) Limit_omega)
end;

// Inr_in_univ: b ∈ univ(A) ⟹ Inr(b) ∈ univ(A)
opaque symbol Inr_in_univ (b A : τ ι) :
  π (b ∈ univ A) → π (Su.Inr b ∈ univ A) ≔
begin
  assume b A hb;
  refine priv_univ_out (Su.Inr b) A (Inr_in_VLimit b A omega (priv_univ_in b A hb) Limit_omega)
end;

// sum_univ: univ(C)+univ(C) ⊆ univ(C)
opaque symbol sum_univ (C : τ ι) :
  π (Su.sum (univ C) (univ C) ⊆ univ C) ≔
begin
  assume C;
  rewrite univ_def;
  refine sum_VLimit C omega Limit_omega
end;

// sum_subset_univ = subset_trans [OF sum_mono sum_univ]:
//   ⟦A ⊆ univ(C); B ⊆ univ(C)⟧ ⟹ A+B ⊆ univ(C)
opaque symbol sum_subset_univ (A B C : τ ι) :
  π (A ⊆ univ C) → π (B ⊆ univ C) → π (Su.sum A B ⊆ univ C) ≔
begin
  assume A B C hA hB;
  refine subset_trans (Su.sum A B) (Su.sum (univ C) (univ C)) (univ C)
    (sum_mono_h A B (univ C) (univ C) hA hB) (sum_univ C)
end;

// Sigma_subset_univ: ⟦A ⊆ univ(D); ⋀x. x ∈ A ⟹ B(x) ⊆ univ(D)⟧ ⟹ Sigma(A,B) ⊆ univ(D)
opaque symbol Sigma_subset_univ (A : τ ι) (B : τ ι → τ ι) (D : τ ι) :
  π (A ⊆ univ D) → (Π (x : τ ι), π (x ∈ A) → π (B x ⊆ univ D)) →
  π (Sigma A B ⊆ univ D) ≔
begin
  assume A B D hA hB;
  refine priv_univ_sub_out (Sigma A B) D
    (Sigma_subset_VLimit A B D omega (priv_univ_sub_in A D hA)
      (λ x hx, priv_univ_sub_in (B x) D (hB x hx)) Limit_omega)
end;

// ===========================================================================
// Finite branching closure properties (Isabelle Univ.thy:675-752)
// ===========================================================================

// Fin_Vfrom_lemma: ⟦b ∈ Fin(Vfrom(A,i)); Limit(i)⟧ ⟹ ∃j. b ⊆ Vfrom(A,j) ∧ j<i
opaque symbol Fin_Vfrom_lemma (b A i : τ ι) :
  π (b ∈ Fi.Fin (Vfrom A i)) → π (Limit i) →
  π (`∃ (j : τ ι), b ⊆ Vfrom A j ∧ lt j i) ≔
begin
  assume b A i hb hL;
  refine Fi.Fin_induct (Vfrom A i) b (λ c, `∃ (j : τ ι), c ⊆ Vfrom A j ∧ lt j i) hb _ _
  { refine ∃ᵢ empty (∧ᵢ (empty_subset (Vfrom A empty)) (Limit_has_0 i hL)) }
  { assume x y hx hy hxy IH;
    refine ∃ₑ IH _; assume j hj;
    refine Limit_VfromE x A i (`∃ (j2 : τ ι), cons x y ⊆ Vfrom A j2 ∧ lt j2 i)
      hx (λ _, hL) _;
    assume k hk hxk;
    refine ∃ᵢ (Un j k) (∧ᵢ _ (Un_least_lt_h j k i (∧ₑ₂ hj) hk));
    assume z hz;
    refine ∨ₑ (∧ₑ₁ (cons_iff z x y) hz) _ _
    { assume hzx; refine ind_eq hzx (λ w, w ∈ Vfrom A (Un j k)) (Vfrom_UnI2 x A j k hxk) }
    { assume hzy; refine Vfrom_UnI1 z A j k ((∧ₑ₁ hj) z hzy) } }
end;

// Fin_VLimit: Limit(i) ⟹ Fin(Vfrom(A,i)) ⊆ Vfrom(A,i)
opaque symbol Fin_VLimit (A i : τ ι) :
  π (Limit i) → π (Fi.Fin (Vfrom A i) ⊆ Vfrom A i) ≔
begin
  assume A i hL b hb;
  refine ∃ₑ (Fin_Vfrom_lemma b A i hb hL) _; assume j hj;
  refine priv_Vfrom_mem_Pow b A j i (∧ₑ₁ hj) (ltD j i (∧ₑ₂ hj))
end;

// Fin_subset_VLimit = subset_trans [OF Fin_mono Fin_VLimit]:
//   ⟦X ⊆ Vfrom(A,i); Limit(i)⟧ ⟹ Fin(X) ⊆ Vfrom(A,i)
opaque symbol Fin_subset_VLimit (X A i : τ ι) :
  π (X ⊆ Vfrom A i) → π (Limit i) → π (Fi.Fin X ⊆ Vfrom A i) ≔
begin
  assume X A i hX hL;
  refine subset_trans (Fi.Fin X) (Fi.Fin (Vfrom A i)) (Vfrom A i)
    (Fi.Fin_mono X (Vfrom A i) hX) (Fin_VLimit A i hL)
end;

// Fin_univ: Fin(univ(A)) ⊆ univ(A)
opaque symbol Fin_univ (A : τ ι) : π (Fi.Fin (univ A) ⊆ univ A) ≔
begin
  assume A;
  refine ind_eq (univ_def A) (λ w, Fi.Fin w ⊆ w) (Fin_VLimit A omega Limit_omega)
end;

// nat_fun_VLimit: ⟦n ∈ nat; Limit(i)⟧ ⟹ n -> Vfrom(A,i) ⊆ Vfrom(A,i)
opaque symbol nat_fun_VLimit (n A i : τ ι) :
  π (n ∈ omega) → π (Limit i) → π (Pi n (λ _, Vfrom A i) ⊆ Vfrom A i) ≔
begin
  assume n A i hn hL;
  refine subset_trans (Pi n (λ _, Vfrom A i)) (Fi.Fin (Sigma omega (λ _, Vfrom A i))) (Vfrom A i)
    (Fi.nat_fun_subset_Fin n (Vfrom A i) hn) _;
  refine Fin_subset_VLimit (Sigma omega (λ _, Vfrom A i)) A i _ hL;
  refine Sigma_subset_VLimit omega (λ _, Vfrom A i) A i (nat_subset_VLimit A i hL)
    (λ _ _, subset_refl (Vfrom A i)) hL
end;

// nat_fun_subset_VLimit = subset_trans [OF Pi_mono nat_fun_VLimit]:
//   ⟦B ⊆ Vfrom(A,i); n ∈ nat; Limit(i)⟧ ⟹ n -> B ⊆ Vfrom(A,i)
opaque symbol nat_fun_subset_VLimit (B n A i : τ ι) :
  π (B ⊆ Vfrom A i) → π (n ∈ omega) → π (Limit i) → π (Pi n (λ _, B) ⊆ Vfrom A i) ≔
begin
  assume B n A i hB hn hL;
  refine subset_trans (Pi n (λ _, B)) (Pi n (λ _, Vfrom A i)) (Vfrom A i)
    (Pi_mono_h n B (Vfrom A i) hB) (nat_fun_VLimit n A i hn hL)
end;

// nat_fun_univ: n ∈ nat ⟹ n -> univ(A) ⊆ univ(A)
opaque symbol nat_fun_univ (n A : τ ι) :
  π (n ∈ omega) → π (Pi n (λ _, univ A) ⊆ univ A) ≔
begin
  assume n A hn;
  rewrite univ_def;
  refine nat_fun_VLimit n A omega hn Limit_omega
end;

// FiniteFun.dom_subset:  A -||> B ⊆ Fin(A*B)
private opaque symbol priv_FiniteFun_dom_subset (A B : τ ι) :
  π (Fi.FiniteFun A B ⊆ Fi.Fin (Sigma A (λ _, B))) ≔
begin
  assume A B;
  refine lfp_subset (Fi.Fin (Sigma A (λ _, B))) _
end;

// FiniteFun_VLimit1: Limit(i) ⟹ Vfrom(A,i) -||> Vfrom(A,i) ⊆ Vfrom(A,i)
opaque symbol FiniteFun_VLimit1 (A i : τ ι) :
  π (Limit i) → π (Fi.FiniteFun (Vfrom A i) (Vfrom A i) ⊆ Vfrom A i) ≔
begin
  assume A i hL;
  refine subset_trans (Fi.FiniteFun (Vfrom A i) (Vfrom A i))
    (Fi.Fin (Sigma (Vfrom A i) (λ _, Vfrom A i))) (Vfrom A i)
    (priv_FiniteFun_dom_subset (Vfrom A i) (Vfrom A i)) _;
  refine Fin_subset_VLimit (Sigma (Vfrom A i) (λ _, Vfrom A i)) A i _ hL;
  refine Sigma_subset_VLimit (Vfrom A i) (λ _, Vfrom A i) A i (subset_refl (Vfrom A i))
    (λ _ _, subset_refl (Vfrom A i)) hL
end;

// FiniteFun_univ1: univ(A) -||> univ(A) ⊆ univ(A)
opaque symbol FiniteFun_univ1 (A : τ ι) :
  π (Fi.FiniteFun (univ A) (univ A) ⊆ univ A) ≔
begin
  assume A;
  refine ind_eq (univ_def A) (λ w, Fi.FiniteFun w w ⊆ w) (FiniteFun_VLimit1 A omega Limit_omega)
end;

// FiniteFun_VLimit: ⟦W ⊆ Vfrom(A,i); Limit(i)⟧ ⟹ W -||> Vfrom(A,i) ⊆ Vfrom(A,i)
opaque symbol FiniteFun_VLimit (W A i : τ ι) :
  π (W ⊆ Vfrom A i) → π (Limit i) → π (Fi.FiniteFun W (Vfrom A i) ⊆ Vfrom A i) ≔
begin
  assume W A i hW hL;
  refine subset_trans (Fi.FiniteFun W (Vfrom A i)) (Fi.FiniteFun (Vfrom A i) (Vfrom A i)) (Vfrom A i)
    (Fi.FiniteFun_mono W (Vfrom A i) (Vfrom A i) (Vfrom A i) hW (subset_refl (Vfrom A i)))
    (FiniteFun_VLimit1 A i hL)
end;

// FiniteFun_univ: W ⊆ univ(A) ⟹ W -||> univ(A) ⊆ univ(A)
opaque symbol FiniteFun_univ (W A : τ ι) :
  π (W ⊆ univ A) → π (Fi.FiniteFun W (univ A) ⊆ univ A) ≔
begin
  assume W A hW;
  refine ind_eq (univ_def A) (λ w, Fi.FiniteFun W w ⊆ w)
    (FiniteFun_VLimit W A omega (priv_univ_sub_in W A hW) Limit_omega)
end;

// FiniteFun_in_univ: ⟦f ∈ W -||> univ(A); W ⊆ univ(A)⟧ ⟹ f ∈ univ(A)
opaque symbol FiniteFun_in_univ (f W A : τ ι) :
  π (f ∈ Fi.FiniteFun W (univ A)) → π (W ⊆ univ A) → π (f ∈ univ A) ≔
begin
  assume f W A hf hW;
  refine FiniteFun_univ W A hW f hf
end;

// FiniteFun_in_univ' = FiniteFun_in_univ [OF _ subsetI]:
//   ⟦f ∈ W -||> univ(A); ⋀x. x ∈ W ⟹ x ∈ univ(A)⟧ ⟹ f ∈ univ(A)
opaque symbol FiniteFun_in_univ' (f W A : τ ι) :
  π (f ∈ Fi.FiniteFun W (univ A)) → (Π (x : τ ι), π (x ∈ W) → π (x ∈ univ A)) →
  π (f ∈ univ A) ≔
begin
  assume f W A hf hW;
  refine FiniteFun_in_univ f W A hf hW
end;

// ===========================================================================
// For QUniv: properties of Vfrom analogous to the "take-lemma"
// (Isabelle Univ.thy:755-787)
// ===========================================================================

// Upair_in_Vfrom_D: ⟦{a,b} ∈ Vfrom(X,succ(i)); Transset(X)⟧
//                       ⟹ a ∈ Vfrom(X,i) ∧ b ∈ Vfrom(X,i)
opaque symbol Upair_in_Vfrom_D (a b X i : τ ι) :
  π (Upair a b ∈ Vfrom X (succ i)) → π (Transset X) →
  π (a ∈ Vfrom X i ∧ b ∈ Vfrom X i) ≔
begin
  assume a b X i h hT;
  have hP : π (Upair a b ∈ Pow (Vfrom X i))
    { refine ind_eq (eq_sym (Transset_Vfrom_succ X i hT)) (λ w, Upair a b ∈ w) h };
  have hs : π (Upair a b ⊆ Vfrom X i) { refine PowD (Upair a b) (Vfrom X i) hP };
  refine ∧ᵢ (hs a (UpairI1 a b)) (hs b (UpairI2 a b))
end;

opaque symbol doubleton_in_Vfrom_D (a b X i : τ ι) :
  π (cons a (singleton b) ∈ Vfrom X (succ i)) → π (Transset X) → π (a ∈ Vfrom X i ∧ b ∈ Vfrom X i) ≔
begin
  assume a b X i h hT;
  refine Upair_in_Vfrom_D a b X i (ind_eq (eq_sym (doubleton_eq_Upair a b)) (λ w, w ∈ Vfrom X (succ i)) h) hT
end;


// Vfrom_Upair_D = Transset_Vfrom [THEN Transset_Upair_D]:
//   ⟦Transset(A); {a,b} ∈ Vfrom(A,i)⟧ ⟹ a ∈ Vfrom(A,i) ∧ b ∈ Vfrom(A,i)
opaque symbol Vfrom_Upair_D (A i a b : τ ι) :
  π (Transset A) → π (Upair a b ∈ Vfrom A i) → π (a ∈ Vfrom A i ∧ b ∈ Vfrom A i) ≔
begin
  assume A i a b hT h;
  refine Transset_Upair_D (Vfrom A i) a b (Transset_Vfrom A i hT) h
end;

opaque symbol Vfrom_doubleton_D (A i a b : τ ι) :
  π (Transset A) → π (cons a (singleton b) ∈ Vfrom A i) → π (a ∈ Vfrom A i ∧ b ∈ Vfrom A i) ≔
begin
  assume A i a b hT h;
  refine Vfrom_Upair_D A i a b hT (ind_eq (eq_sym (doubleton_eq_Upair a b)) (λ w, w ∈ Vfrom A i) h)
end;


// Pair_in_Vfrom_D: ⟦⟨a,b⟩ ∈ Vfrom(X,succ(i)); Transset(X)⟧
//                  ⟹ a ∈ Vfrom(X,i) ∧ b ∈ Vfrom(X,i)
opaque symbol Pair_in_Vfrom_D (a b X i : τ ι) :
  π (Pair a b ∈ Vfrom X (succ i)) → π (Transset X) →
  π (a ∈ Vfrom X i ∧ b ∈ Vfrom X i) ≔
begin
  assume a b X i h hT;
  have hP : π (Pair a b ∈ Pow (Vfrom X i))
    { refine ind_eq (eq_sym (Transset_Vfrom_succ X i hT)) (λ w, Pair a b ∈ w) h };
  refine Transset_Pair_subset a b (Vfrom X i) (PowD (Pair a b) (Vfrom X i) hP)
    (Transset_Vfrom X i hT)
end;

// product_Int_Vfrom_subset:
//   Transset(X) ⟹ (a*b) ∩ Vfrom(X, succ(i)) ⊆ (a ∩ Vfrom(X,i)) * (b ∩ Vfrom(X,i))
opaque symbol product_Int_Vfrom_subset (a b X i : τ ι) :
  π (Transset X) →
  π (Int (Sigma a (λ _, b)) (Vfrom X (succ i)) ⊆
     Sigma (Int a (Vfrom X i)) (λ _, Int b (Vfrom X i))) ≔
begin
  assume a b X i hT p hp;
  have hpS : π (p ∈ Sigma a (λ _, b)) { refine IntD1 p (Sigma a (λ _, b)) (Vfrom X (succ i)) hp };
  have hpV : π (p ∈ Vfrom X (succ i)) { refine IntD2 p (Sigma a (λ _, b)) (Vfrom X (succ i)) hp };
  refine ∃ₑ (SigmaD p a (λ _, b) hpS) _; assume x hx;
  refine ∃ₑ (∧ₑ₂ hx) _; assume y hy;
  have hpeq : π (p = Pair x y) { refine ∧ₑ₂ hy };
  have hD : π (x ∈ Vfrom X i ∧ y ∈ Vfrom X i)
    { refine Pair_in_Vfrom_D x y X i (ind_eq (eq_sym hpeq) (λ w, w ∈ Vfrom X (succ i)) hpV) hT };
  rewrite hpeq;
  refine SigmaI x y (Int a (Vfrom X i)) (λ _, Int b (Vfrom X i))
    (IntI x a (Vfrom X i) (∧ₑ₁ hx) (∧ₑ₁ hD)) (IntI y b (Vfrom X i) (∧ₑ₁ hy) (∧ₑ₂ hD))
end;
