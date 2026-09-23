// ZF.lp — module ZF.ZF.
// Mirrors Isabelle/ZF ZF.thy: transrec3, three-case ordinal recursion
// (ZF.thy:44-64), and the iterates F^n(x) / F^ω(x) section (ZF.thy:8-39).
//
// Prerequisite `pred` is Isabelle's ordinal predecessor (Arith.thy:19-20,
// pred(y) ≡ nat_case(0, λx. x, y)).  It is homed here as the direct dependency
// of transrec3's successor case; Arith.lp defines it too, but ZF.lp keeps a
// local copy rather than importing Arith.
//
// Reuses: transrec/def_transrec (Epsilon.lp), If/If_P/If_not_P (upair.lp),
// nat_case/nat_case_0/nat_case_succ (Nat_ZF.lp), not_succ_Limit/Limit_nonzero
// (Ordinal.lp), beta/lam_cong (func.lp).

require open ZF.ZF_Base ZF.upair ZF.pair ZF.equalities
            ZF.func ZF.Fixedpt ZF.Trancl ZF.WF ZF.Ordinal ZF.Nat_ZF ZF.Epsilon;

// ===========================================================================
// pred — ordinal predecessor (Arith.thy:19-20)
// ===========================================================================

// pred(y) = nat_case(0, λx. x, y)
symbol pred (y : τ ι) : τ ι ≔ nat_case empty (λ x, x) y;

// pred(0) = 0                       (Isabelle Arith.thy:393, pred_0)
opaque symbol pred_0 : π (pred empty = empty) ≔
begin
  refine nat_case_0 empty (λ x, x)
end;

// pred(succ(y)) = y                 (Isabelle Arith.thy:90, pred_succ_eq)
opaque symbol pred_succ_eq (y : τ ι) : π (pred (succ y) = y) ≔
begin
  assume y;
  refine nat_case_succ empty (λ x, x) y
end;

// ===========================================================================
// transrec3(k, a, b, c) — three-case transfinite recursion (ZF.thy:47-54)
//
// transrec3(k, a, b, c) ≡
//   transrec(k, λx r.
//     if x = 0      then a
//     else if Limit(x) then c(x, λy∈x. r`y)
//     else             b(pred(x), r`pred(x)))
// ===========================================================================

constant symbol transrec3 (k a : τ ι) (b c : τ ι → τ ι → τ ι) : τ ι;
constant symbol transrec3_def (k a : τ ι) (b c : τ ι → τ ι → τ ι) :
  π (transrec3 k a b c =
     transrec k (λ x r,
       If (x = empty) a
         (If (Limit x)
           (c x (Lambda x (λ y, fapply r y)))
           (b (pred x) (fapply r (pred x))))));

// Unfolding equation (via def_transrec).  Mirrors Isabelle's
// `transrec3_def [THEN def_transrec]`.
opaque symbol transrec3_unfold (k a : τ ι) (b c : τ ι → τ ι → τ ι) :
  π (transrec3 k a b c =
     If (k = empty) a
       (If (Limit k)
         (c k (Lambda k (λ y, fapply (Lambda k (λ x, transrec3 x a b c)) y)))
         (b (pred k) (fapply (Lambda k (λ x, transrec3 x a b c)) (pred k))))) ≔
begin
  assume k a b c;
  refine def_transrec (λ z, transrec3 z a b c)
    (λ x r, If (x = empty) a
      (If (Limit x)
        (c x (Lambda x (λ y, fapply r y)))
        (b (pred x) (fapply r (pred x))))) k _;
  assume x; refine transrec3_def x a b c
end;

// transrec3(0, a, b, c) = a                              (ZF.thy:56, simp)
opaque symbol transrec3_0 (a : τ ι) (b c : τ ι → τ ι → τ ι) :
  π (transrec3 empty a b c = a) ≔
begin
  assume a b c;
  rewrite transrec3_unfold empty a b c;
  refine If_P (empty = empty) a _ (eq_refl empty)
end;

// transrec3(succ(i), a, b, c) = b(i, transrec3(i, a, b, c))   (ZF.thy:59, simp)
opaque symbol transrec3_succ (i a : τ ι) (b c : τ ι → τ ι → τ ι) :
  π (transrec3 (succ i) a b c = b i (transrec3 i a b c)) ≔
begin
  assume i a b c;
  rewrite transrec3_unfold (succ i) a b c;
  rewrite If_not_P (succ i = empty) _ _ (succ_neq_0 i);
  rewrite If_not_P (Limit (succ i)) _ _ (not_succ_Limit i);
  rewrite pred_succ_eq i;
  rewrite beta (succ i) (λ x, transrec3 x a b c) i (succI1 i);
  reflexivity
end;

// Limit(i) → transrec3(i, a, b, c) = c(i, λj∈i. transrec3(j, a, b, c))
//                                                        (ZF.thy:62, force)
opaque symbol transrec3_Limit (i a : τ ι) (b c : τ ι → τ ι → τ ι) :
  π (Limit i) →
  π (transrec3 i a b c = c i (Lambda i (λ j, transrec3 j a b c))) ≔
begin
  assume i a b c hLim;
  rewrite transrec3_unfold i a b c;
  rewrite If_not_P (i = empty) _ _ (Limit_nonzero i hLim);
  rewrite If_P (Limit i) _ _ hLim;
  refine feq (c i) _;
  refine lam_cong i i (λ y, fapply (Lambda i (λ x, transrec3 x a b c)) y)
    (λ j, transrec3 j a b c) (eq_refl i) _;
  assume y hy;
  refine beta i (λ x, transrec3 x a b c) y hy
end;

// ===========================================================================
// iterates — F^n(x) (ZF.thy consts+primrec; transparent per the primrec
// exception) and iterates_omega — F^ω(x) (ZF.thy keyword-definition).
// ===========================================================================

symbol iterates (F : τ ι → τ ι) (n x : τ ι) : τ ι ≔ rec n x (λ _ r, F r);

// F^0(x) = x
opaque symbol iterates_0 (F : τ ι → τ ι) (x : τ ι) :
  π (iterates F empty x = x) ≔
begin
  assume F x;
  refine rec_0 x (λ _ r, F r)
end;

// F^succ(n)(x) = F(F^n(x))
opaque symbol iterates_succ (F : τ ι → τ ι) (n x : τ ι) :
  π (iterates F (succ n) x = F (iterates F n x)) ≔
begin
  assume F n x;
  refine rec_succ n x (λ _ r, F r)
end;

// F^ω(x) = ⋃n∈nat. F^n(x)
constant symbol iterates_omega (F : τ ι → τ ι) (x : τ ι) : τ ι;
constant symbol iterates_omega_def (F : τ ι → τ ι) (x : τ ι) :
  π (iterates_omega F x = Union (RepFun omega (λ n, iterates F n x)));

// ⟦n∈nat; F(x) = x⟧ ⟹ F^n (x) = x
opaque symbol iterates_triv (F : τ ι → τ ι) (n x : τ ι) :
  π (n ∈ omega) → π (F x = x) → π (iterates F n x = x) ≔
begin
  assume F n x hn hFx;
  refine nat_induct (λ m, iterates F m x = x) (iterates_0 F x) _ n hn;
  assume m hm hIH;
  refine eq_trans (iterates_succ F m x) (eq_trans (feq F hIH) hFx)
end;

// ⟦n ∈ nat; a ∈ A; ⋀x. x ∈ A ⟹ F(x) ∈ A⟧ ⟹ F^n (a) ∈ A
opaque symbol iterates_type (F : τ ι → τ ι) (n a A : τ ι) :
  π (n ∈ omega) → π (a ∈ A) → (Π (x : τ ι), π (x ∈ A) → π (F x ∈ A)) →
  π (iterates F n a ∈ A) ≔
begin
  assume F n a A hn ha hF;
  refine nat_induct (λ m, iterates F m a ∈ A)
    (ind_eq (iterates_0 F a) (λ w, w ∈ A) ha) _ n hn;
  assume m hm hIH;
  refine ind_eq (iterates_succ F m a) (λ w, w ∈ A) (hF (iterates F m a) hIH)
end;

// F(x) = x ⟹ F^ω (x) = x
opaque symbol iterates_omega_triv (F : τ ι → τ ι) (x : τ ι) :
  π (F x = x) → π (iterates_omega F x = x) ≔
begin
  assume F x hFx;
  rewrite iterates_omega_def;
  refine equality_iffI (Union (RepFun omega (λ n, iterates F n x))) x _;
  assume z;
  apply ∧ᵢ
  { assume hz;
    refine ∃ₑ (UnionE z (RepFun omega (λ n, iterates F n x)) hz) _;
    assume S hS;
    refine ∃ₑ (∧ₑ₁ (RepFun_iff S omega (λ n, iterates F n x)) (∧ₑ₁ hS)) _;
    assume n hn;
    have hSx : π (S = x)
      { refine eq_trans (∧ₑ₂ hn) (iterates_triv F n x (∧ₑ₁ hn) hFx) };
    refine ind_eq (eq_sym hSx) (λ w, z ∈ w) (∧ₑ₂ hS) }
  { assume hz;
    refine UnionI z x (RepFun omega (λ n, iterates F n x)) hz _;
    refine ind_eq (eq_sym (iterates_0 F x)) (λ w, w ∈ RepFun omega (λ n, iterates F n x))
      (RepFunI empty omega (λ n, iterates F n x) nat_0I) }
end;

// ⟦n∈nat; ⋀i. Ord(i) ⟹ Ord(F(i)); Ord(x)⟧ ⟹ Ord(F^n (x))
opaque symbol Ord_iterates (F : τ ι → τ ι) (n x : τ ι) :
  π (n ∈ omega) → (Π (i : τ ι), π (Ord i) → π (Ord (F i))) → π (Ord x) →
  π (Ord (iterates F n x)) ≔
begin
  assume F n x hn hF hx;
  refine nat_induct (λ m, Ord (iterates F m x))
    (ind_eq (iterates_0 F x) (λ w, Ord w) hx) _ n hn;
  assume m hm hIH;
  refine ind_eq (iterates_succ F m x) (λ w, Ord w) (hF (iterates F m x) hIH)
end;

// n ∈ nat ⟹ F(F^n (x)) = F^n (F(x))
opaque symbol iterates_commute (F : τ ι → τ ι) (n x : τ ι) :
  π (n ∈ omega) → π (F (iterates F n x) = iterates F n (F x)) ≔
begin
  assume F n x hn;
  refine nat_induct (λ m, F (iterates F m x) = iterates F m (F x)) _ _ n hn
  { refine eq_trans (feq F (iterates_0 F x)) (eq_sym (iterates_0 F (F x))) }
  { assume m hm hIH;
    refine eq_trans (feq F (iterates_succ F m x)) _;
    refine eq_trans (feq F hIH) (eq_sym (iterates_succ F m (F x))) }
end;
