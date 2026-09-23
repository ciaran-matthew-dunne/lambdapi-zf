// Bool_ZF: Booleans in Zermelo-Fraenkel Set Theory
//
// Isabelle source: Bool.thy
// ZF booleans: 1 = {0} = succ(0), bool = {0, 1}
// cond(b, c, d) = if b=1 then c else d
//
// Encoding notes:
//  * `1`/`2` are Isabelle abbreviations → transparent `one`/`two`.
//  * `bool`, `cond`, `or`, `bool_of_o` are Isabelle definitions → declared
//    constant + `_def` axiom whose RHS is Isabelle's body verbatim.
//  * `not`, `and`, `xor` are Isabelle definitions too, but stay transparent
//    `≔` (with Isabelle's body verbatim): Bin.lp's port-internal helpers
//    (`and_0`/`and_1`/`xor_0`/`xor_1_0`/`xor_1_1`, all private) rely on their
//    δ-unfolding to `cond`, and Bin.lp is outside this module.
//  * `bool_set` is a port-internal alias of `bool`, kept because downstream
//    modules (Bin, Nat_ZF, QUniv) name the set that way.

require open ZF.ZF_Base ZF.upair ZF.pair;

// ---------------------------------------------------------------------------
// Abbreviations 1 and 2
// ---------------------------------------------------------------------------

// 1 ≡ succ(0)
symbol one : τ ι ≔ succ empty;

// 2 ≡ succ(1)
symbol two : τ ι ≔ succ one;

// ---------------------------------------------------------------------------
// Definitions
// ---------------------------------------------------------------------------

// bool ≡ {0,1}   ({a,b} is cons(a,{b}); {b} is cons(b,0) = singleton b)
// The census reads Bool.thy's three name-less `definition "…"` commands
// (bool, cond, not) as one fact called "definition":
// isa: definition
constant symbol bool : τ ι;
constant symbol bool_def : π (bool = cons empty (singleton one));

// Port-internal alias (see header).
symbol bool_set : τ ι ≔ bool;

// cond(b,c,d) ≡ if(b=1,c,d)
constant symbol cond (b c d : τ ι) : τ ι;
constant symbol cond_def (b c d : τ ι) : π (cond b c d = If (b = one) c d);

// not(b) ≡ cond(b,0,1)
constant symbol not (b : τ ι) : τ ι;
constant symbol not_def (b : τ ι) : π (not b = cond b empty one);

// a and b ≡ cond(a,b,0)
constant symbol and (a b : τ ι) : τ ι;
constant symbol and_def (a b : τ ι) : π (and a b = cond a b empty);

// a or b ≡ cond(a,1,b)
constant symbol or (a b : τ ι) : τ ι;
constant symbol or_def (a b : τ ι) : π (or a b = cond a one b);

// a xor b ≡ cond(a,not(b),b)
constant symbol xor (a b : τ ι) : τ ι;
constant symbol xor_def (a b : τ ι) : π (xor a b = cond a (not b) b);

// ---------------------------------------------------------------------------
// Membership in bool
// ---------------------------------------------------------------------------

// {0} = 1
opaque symbol singleton_0 : π (singleton empty = one) ≔
begin
  refine equality_iffI (singleton empty) one _;
  assume x;
  apply ∧ᵢ
  { assume hx;
    have hx0 : π (x = empty) { refine ∧ₑ₁ (singleton_iff x empty) hx };
    rewrite hx0;
    refine succI1 empty }
  { assume hx;
    refine ∨ₑ (∧ₑ₁ (succ_iff x empty) hx) _ _
    { assume hx0; rewrite hx0; refine singletonI empty }
    { assume hxe; refine ⊥ₑ (not_mem_empty x hxe) } }
end;

// bool membership: x ∈ bool ⟷ x = 0 ∨ x = 1   (port-internal)
opaque symbol bool_iff (x : τ ι) :
  π ((x ∈ bool) ⇔ (x = empty ∨ x = one)) ≔
begin
  assume x;
  rewrite bool_def;
  apply ∧ᵢ
  { assume hx;
    refine ∨ₑ (∧ₑ₁ (cons_iff x empty (singleton one)) hx) _ _
    { assume h0; refine ∨ᵢ₁ h0 }
    { assume h1; refine ∨ᵢ₂ (∧ₑ₁ (singleton_iff x one) h1) } }
  { assume hx;
    refine ∨ₑ hx _ _
    { assume h0; rewrite h0; refine consI1 empty (singleton one) }
    { assume h1; rewrite h1;
      refine consI2 one empty (singleton one) (singletonI one) } }
end;

// 1 ∈ bool
opaque symbol bool_1I : π (one ∈ bool) ≔
begin
  refine ∧ₑ₂ (bool_iff one) (∨ᵢ₂ (eq_refl one))
end;

// 0 ∈ bool
opaque symbol bool_0I : π (empty ∈ bool) ≔
begin
  refine ∧ₑ₂ (bool_iff empty) (∨ᵢ₁ (eq_refl empty))
end;

// 0 ∈ bool   (port-internal name, used downstream)
opaque symbol zero_in_bool : π (empty ∈ bool_set) ≔
begin
  refine bool_0I
end;

// 1 ∈ bool   (port-internal name, used downstream)
opaque symbol one_in_bool : π (one ∈ bool_set) ≔
begin
  refine bool_1I
end;

// 1 ≠ 0
opaque symbol one_not_0 : π (one ≠ empty) ≔
begin
  refine succ_not_0 empty
end;

// 0 ≠ 1   (port-internal, used downstream)
opaque symbol zero_ne_one : π (empty ≠ one) ≔
begin
  assume heq;
  refine one_not_0 (eq_sym heq)
end;

// 1=0 ⟹ R    (one_not_0 [THEN notE])
opaque symbol one_neq_0 (R : Prop) : π (one = empty) → π R ≔
begin
  assume R h;
  refine ⊥ₑ (one_not_0 h)
end;

// ⟦c ∈ bool; c=1 ⟹ P; c=0 ⟹ P⟧ ⟹ P
opaque symbol boolE (c : τ ι) (P : Prop) :
  π (c ∈ bool) → (π (c = one) → π P) → (π (c = empty) → π P) → π P ≔
begin
  assume c P hc h1 h0;
  refine ∨ₑ (∧ₑ₁ (bool_iff c) hc) h0 h1
end;

// ---------------------------------------------------------------------------
// cond
// ---------------------------------------------------------------------------

// cond(1,c,d) = c   (1 means true)
opaque symbol cond_1 (c d : τ ι) : π (cond one c d = c) ≔
begin
  assume c d;
  rewrite cond_def;
  refine if_P (one = one) c d (eq_refl one)
end;

// cond(0,c,d) = d   (0 means false)
opaque symbol cond_0 (c d : τ ι) : π (cond empty c d = d) ≔
begin
  assume c d;
  rewrite cond_def;
  refine if_not_P (empty = one) c d zero_ne_one
end;

// ⟦b ∈ bool; c ∈ A(1); d ∈ A(0)⟧ ⟹ cond(b,c,d) ∈ A(b)
opaque symbol cond_type (b c d : τ ι) (A : τ ι → τ ι) :
  π (b ∈ bool) → π (c ∈ A one) → π (d ∈ A empty) → π (cond b c d ∈ A b) ≔
begin
  assume b c d A hb hc hd;
  refine boolE b (cond b c d ∈ A b) hb _ _
  { assume h1; rewrite h1; rewrite cond_1; refine hc }
  { assume h0; rewrite h0; rewrite cond_0; refine hd }
end;

// ⟦b ∈ bool; c ∈ A; d ∈ A⟧ ⟹ cond(b,c,d) ∈ A
opaque symbol cond_simple_type (b c d A : τ ι) :
  π (b ∈ bool) → π (c ∈ A) → π (d ∈ A) → π (cond b c d ∈ A) ≔
begin
  assume b c d A hb hc hd;
  refine cond_type b c d (λ _, A) hb hc hd
end;

// ⟦⋀b. j(b) ≡ cond(b,c,d)⟧ ⟹ j(1) = c
opaque symbol def_cond_1 (j : τ ι → τ ι) (c d : τ ι) :
  (Π (b : τ ι), π (j b = cond b c d)) → π (j one = c) ≔
begin
  assume j c d hj;
  rewrite hj one;
  refine cond_1 c d
end;

// ⟦⋀b. j(b) ≡ cond(b,c,d)⟧ ⟹ j(0) = d
opaque symbol def_cond_0 (j : τ ι → τ ι) (c d : τ ι) :
  (Π (b : τ ι), π (j b = cond b c d)) → π (j empty = d) ≔
begin
  assume j c d hj;
  rewrite hj empty;
  refine cond_0 c d
end;

// not(1) = 0     (not_def [THEN def_cond_1])
opaque symbol not_1 : π (not one = empty) ≔
begin
  refine def_cond_1 not empty one (λ b, not_def b)
end;

// not(0) = 1     (not_def [THEN def_cond_0])
opaque symbol not_0 : π (not empty = one) ≔
begin
  refine def_cond_0 not empty one (λ b, not_def b)
end;

// 1 and b = b    (and_def [THEN def_cond_1])
opaque symbol and_1 (b : τ ι) : π (and one b = b) ≔
begin
  assume b;
  refine def_cond_1 (λ a, and a b) b empty (λ a, and_def a b)
end;

// 0 and b = 0    (and_def [THEN def_cond_0])
opaque symbol and_0 (b : τ ι) : π (and empty b = empty) ≔
begin
  assume b;
  refine def_cond_0 (λ a, and a b) b empty (λ a, and_def a b)
end;

// 1 or b = 1     (or_def [THEN def_cond_1])
opaque symbol or_1 (b : τ ι) : π (or one b = one) ≔
begin
  assume b;
  refine def_cond_1 (λ a, or a b) one b (λ a, or_def a b)
end;

// 0 or b = b     (or_def [THEN def_cond_0])
opaque symbol or_0 (b : τ ι) : π (or empty b = b) ≔
begin
  assume b;
  refine def_cond_0 (λ a, or a b) one b (λ a, or_def a b)
end;

// 1 xor b = not(b)   (xor_def [THEN def_cond_1])
opaque symbol xor_1 (b : τ ι) : π (xor one b = not b) ≔
begin
  assume b;
  refine def_cond_1 (λ a, xor a b) (not b) b (λ a, xor_def a b)
end;

// 0 xor b = b        (xor_def [THEN def_cond_0])
opaque symbol xor_0 (b : τ ι) : π (xor empty b = b) ≔
begin
  assume b;
  refine def_cond_0 (λ a, xor a b) (not b) b (λ a, xor_def a b)
end;

// a ∈ bool ⟹ not(a) ∈ bool
opaque symbol not_type (a : τ ι) : π (a ∈ bool) → π (not a ∈ bool) ≔
begin
  assume a ha;
  rewrite not_def;
  refine cond_simple_type a empty one bool ha bool_0I bool_1I
end;

// ⟦a ∈ bool; b ∈ bool⟧ ⟹ a and b ∈ bool
opaque symbol and_type (a b : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (and a b ∈ bool) ≔
begin
  assume a b ha hb;
  rewrite and_def;
  refine cond_simple_type a b empty bool ha hb bool_0I
end;

// ⟦a ∈ bool; b ∈ bool⟧ ⟹ a or b ∈ bool
opaque symbol or_type (a b : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (or a b ∈ bool) ≔
begin
  assume a b ha hb;
  rewrite or_def;
  refine cond_simple_type a one b bool ha bool_1I hb
end;

// ⟦a ∈ bool; b ∈ bool⟧ ⟹ a xor b ∈ bool
opaque symbol xor_type (a b : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (xor a b ∈ bool) ≔
begin
  assume a b ha hb;
  rewrite xor_def;
  refine cond_simple_type a (not b) b bool ha (not_type b hb) hb
end;

// ---------------------------------------------------------------------------
// Laws about 'not'
// ---------------------------------------------------------------------------

// a ∈ bool ⟹ not(not(a)) = a
opaque symbol not_not (a : τ ι) : π (a ∈ bool) → π (not (not a) = a) ≔
begin
  assume a ha;
  refine boolE a (not (not a) = a) ha _ _
  { assume h; rewrite h; rewrite not_1; rewrite not_0; reflexivity }
  { assume h; rewrite h; rewrite not_0; rewrite not_1; reflexivity }
end;

// a ∈ bool ⟹ not(a and b) = not(a) or not(b)
opaque symbol not_and (a b : τ ι) :
  π (a ∈ bool) → π (not (and a b) = or (not a) (not b)) ≔
begin
  assume a b ha;
  refine boolE a (not (and a b) = or (not a) (not b)) ha _ _
  { assume h; rewrite h; rewrite and_1; rewrite not_1; rewrite or_0;
    reflexivity }
  { assume h; rewrite h; rewrite and_0; rewrite not_0; rewrite or_1;
    reflexivity }
end;

// a ∈ bool ⟹ not(a or b) = not(a) and not(b)
opaque symbol not_or (a b : τ ι) :
  π (a ∈ bool) → π (not (or a b) = and (not a) (not b)) ≔
begin
  assume a b ha;
  refine boolE a (not (or a b) = and (not a) (not b)) ha _ _
  { assume h; rewrite h; rewrite or_1; rewrite not_1; rewrite and_0;
    reflexivity }
  { assume h; rewrite h; rewrite or_0; rewrite not_0; rewrite and_1;
    reflexivity }
end;

// ---------------------------------------------------------------------------
// Laws about 'and'
// ---------------------------------------------------------------------------

// a ∈ bool ⟹ a and a = a
opaque symbol and_absorb (a : τ ι) : π (a ∈ bool) → π (and a a = a) ≔
begin
  assume a ha;
  refine boolE a (and a a = a) ha _ _
  { assume h; rewrite h; refine and_1 one }
  { assume h; rewrite h; refine and_0 empty }
end;

// ⟦a ∈ bool; b ∈ bool⟧ ⟹ a and b = b and a
opaque symbol and_commute (a b : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (and a b = and b a) ≔
begin
  assume a b ha hb;
  refine boolE a (and a b = and b a) ha _ _
  { assume h; rewrite h;
    refine boolE b (and one b = and b one) hb _ _
    { assume h'; rewrite h'; reflexivity }
    { assume h'; rewrite h'; rewrite and_1; rewrite and_0; reflexivity } }
  { assume h; rewrite h;
    refine boolE b (and empty b = and b empty) hb _ _
    { assume h'; rewrite h'; rewrite and_1; rewrite and_0; reflexivity }
    { assume h'; rewrite h'; reflexivity } }
end;

// a ∈ bool ⟹ (a and b) and c = a and (b and c)
opaque symbol and_assoc (a b c : τ ι) :
  π (a ∈ bool) → π (and (and a b) c = and a (and b c)) ≔
begin
  assume a b c ha;
  refine boolE a (and (and a b) c = and a (and b c)) ha _ _
  { assume h; rewrite h; rewrite and_1; rewrite and_1; reflexivity }
  { assume h; rewrite h; rewrite and_0; rewrite and_0; rewrite and_0;
    reflexivity }
end;

// ⟦a,b,c ∈ bool⟧ ⟹ (a or b) and c = (a and c) or (b and c)
opaque symbol and_or_distrib (a b c : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (c ∈ bool) →
  π (and (or a b) c = or (and a c) (and b c)) ≔
begin
  assume a b c ha hb hc;
  refine boolE a (and (or a b) c = or (and a c) (and b c)) ha _ _
  { assume h; rewrite h; rewrite or_1; rewrite and_1;
    refine boolE c (c = or c (and b c)) hc _ _
    { assume h'; rewrite h'; rewrite or_1; reflexivity }
    { assume h'; rewrite h'; rewrite or_0;
      refine boolE b (empty = and b empty) hb _ _
      { assume h''; rewrite h''; rewrite and_1; reflexivity }
      { assume h''; rewrite h''; rewrite and_0; reflexivity } } }
  { assume h; rewrite h; rewrite or_0; rewrite and_0; rewrite or_0;
    reflexivity }
end;

// ---------------------------------------------------------------------------
// Laws about 'or'
// ---------------------------------------------------------------------------

// a ∈ bool ⟹ a or a = a
opaque symbol or_absorb (a : τ ι) : π (a ∈ bool) → π (or a a = a) ≔
begin
  assume a ha;
  refine boolE a (or a a = a) ha _ _
  { assume h; rewrite h; refine or_1 one }
  { assume h; rewrite h; refine or_0 empty }
end;

// ⟦a ∈ bool; b ∈ bool⟧ ⟹ a or b = b or a
opaque symbol or_commute (a b : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (or a b = or b a) ≔
begin
  assume a b ha hb;
  refine boolE a (or a b = or b a) ha _ _
  { assume h; rewrite h;
    refine boolE b (or one b = or b one) hb _ _
    { assume h'; rewrite h'; reflexivity }
    { assume h'; rewrite h'; rewrite or_1; rewrite or_0; reflexivity } }
  { assume h; rewrite h;
    refine boolE b (or empty b = or b empty) hb _ _
    { assume h'; rewrite h'; rewrite or_1; rewrite or_0; reflexivity }
    { assume h'; rewrite h'; reflexivity } }
end;

// a ∈ bool ⟹ (a or b) or c = a or (b or c)
opaque symbol or_assoc (a b c : τ ι) :
  π (a ∈ bool) → π (or (or a b) c = or a (or b c)) ≔
begin
  assume a b c ha;
  refine boolE a (or (or a b) c = or a (or b c)) ha _ _
  { assume h; rewrite h; rewrite or_1; rewrite or_1; rewrite or_1;
    reflexivity }
  { assume h; rewrite h; rewrite or_0; rewrite or_0; reflexivity }
end;

// ⟦a,b,c ∈ bool⟧ ⟹ (a and b) or c = (a or c) and (b or c)
opaque symbol or_and_distrib (a b c : τ ι) :
  π (a ∈ bool) → π (b ∈ bool) → π (c ∈ bool) →
  π (or (and a b) c = and (or a c) (or b c)) ≔
begin
  assume a b c ha hb hc;
  refine boolE a (or (and a b) c = and (or a c) (or b c)) ha _ _
  { assume h; rewrite h; rewrite and_1; rewrite or_1; rewrite and_1;
    reflexivity }
  { assume h; rewrite h; rewrite and_0; rewrite or_0;
    refine boolE c (c = and c (or b c)) hc _ _
    { assume h'; rewrite h'; rewrite and_1;
      refine boolE b (one = or b one) hb _ _
      { assume h''; rewrite h''; rewrite or_1; reflexivity }
      { assume h''; rewrite h''; rewrite or_0; reflexivity } }
    { assume h'; rewrite h'; rewrite and_0; reflexivity } }
end;

// ---------------------------------------------------------------------------
// bool_of_o
// ---------------------------------------------------------------------------

// bool_of_o(P) ≡ (if P then 1 else 0)
constant symbol bool_of_o (P : Prop) : τ ι;
constant symbol bool_of_o_def (P : Prop) : π (bool_of_o P = If P one empty);

// bool_of_o(True) = 1
// isa: @158
opaque symbol bool_of_o_True : π (bool_of_o ⊤ = one) ≔
begin
  rewrite bool_of_o_def;
  refine if_P ⊤ one empty ⊤ᵢ
end;

// bool_of_o(False) = 0
// isa: @161
opaque symbol bool_of_o_False : π (bool_of_o ⊥ = empty) ≔
begin
  rewrite bool_of_o_def;
  refine if_not_P ⊥ one empty (λ h, h)
end;

// bool_of_o(P) ∈ bool
// isa: @164
opaque symbol bool_of_o_type (P : Prop) : π (bool_of_o P ∈ bool) ≔
begin
  assume P;
  rewrite bool_of_o_def;
  refine ∨ₑ (em P) _ _
  { assume hP; rewrite (if_P P one empty hP); refine bool_1I }
  { assume hnP; rewrite (if_not_P P one empty hnP); refine bool_0I }
end;

// (bool_of_o(P) = 1) ⟷ P
// isa: @167
opaque symbol bool_of_o_eq_1_iff (P : Prop) : π ((bool_of_o P = one) ⇔ P) ≔
begin
  assume P;
  rewrite bool_of_o_def;
  apply ∧ᵢ
  { assume h;
    refine ∨ₑ (em P) _ _
    { assume hP; refine hP }
    { assume hnP;
      have h0 : π (empty = one)
        { rewrite left (if_not_P P one empty hnP); refine h };
      refine ⊥ₑ (zero_ne_one h0) } }
  { assume hP; refine if_P P one empty hP }
end;

// (bool_of_o(P) = 0) ⟷ ¬P
// isa: @170
opaque symbol bool_of_o_eq_0_iff (P : Prop) : π ((bool_of_o P = empty) ⇔ ¬ P) ≔
begin
  assume P;
  rewrite bool_of_o_def;
  apply ∧ᵢ
  { assume h hP;
    have h1 : π (one = empty)
      { rewrite left (if_P P one empty hP); refine h };
    refine one_not_0 h1 }
  { assume hnP; refine if_not_P P one empty hnP }
end;

// ---------------------------------------------------------------------------
// bool is not empty   (port-internal)
// ---------------------------------------------------------------------------

opaque symbol bool_not_empty : π (bool_set ≠ empty) ≔
begin
  refine ne_empty bool_set empty zero_in_bool
end;
