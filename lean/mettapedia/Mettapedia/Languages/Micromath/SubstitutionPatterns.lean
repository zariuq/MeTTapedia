module

public import Mettapedia.Languages.Micromath.Kernel

/-!
# Four-premise substitution patterns

The repeated variables of each pattern express the equalities tested by
the corresponding guard. These results concern claims and substitutions.
They make no assumptions about a store or an execution engine.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Micromath

/-- A 9-variable pattern-matching substitution witness for the MeTTa / MM2 / C CMR engine rule
`(rule sub1 ((EQ $x $t $u $w) (EQ $u1 $u $a $b) (EQ $w1 $w $a $b) (EQ $x1 $x $a $b)) (EQ $x1 $t $u1 $w1))`. -/
structure Sub1PatternSubst where
  x  : Symbol
  t  : Symbol
  u  : Symbol
  w  : Symbol
  u1 : Symbol
  w1 : Symbol
  x1 : Symbol
  a  : Symbol
  b  : Symbol
  deriving DecidableEq, Repr

/-- Instantiating the 4 LHS pattern atoms of `sub1` under `σ : Sub1PatternSubst`. -/
def Sub1PatternSubst.lhs (σ : Sub1PatternSubst) : Claim × Claim × Claim × Claim :=
  (⟨σ.x, σ.t, σ.u, σ.w⟩,
   ⟨σ.u1, σ.u, σ.a, σ.b⟩,
   ⟨σ.w1, σ.w, σ.a, σ.b⟩,
   ⟨σ.x1, σ.x, σ.a, σ.b⟩)

/-- Instantiating the RHS conclusion atom of `sub1` under `σ : Sub1PatternSubst`. -/
def Sub1PatternSubst.rhs (σ : Sub1PatternSubst) : Claim :=
  ⟨σ.x1, σ.t, σ.u1, σ.w1⟩

/-- Algebraic repeated-pattern instantiation equivalence for `sub1`:
A 4-tuple of Micromath claims `(main, left, right, result)` matches the repeated-variable
MeTTa / MM2 / C CMR engine pattern `Sub1PatternSubst.lhs σ` with conclusion `σ.rhs = conclusion`
if and only if `Micromath.substitute1? main left right result = some conclusion`.
This statement does not run a collection matcher or prove that an authored
module permits repeated references to one stored premise. -/
theorem micromath_sub1_pattern_iff_guard (main left right result conclusion : Claim) :
    (∃ σ : Sub1PatternSubst,
      σ.lhs = (main, left, right, result) ∧ σ.rhs = conclusion) ↔
    substitute1? main left right result = some conclusion := by
  constructor
  · rintro ⟨σ, hLhs, hRhs⟩
    unfold Sub1PatternSubst.lhs at hLhs
    unfold Sub1PatternSubst.rhs at hRhs
    rcases Prod.mk.inj hLhs with ⟨hMain, hRest1⟩
    rcases Prod.mk.inj hRest1 with ⟨hLeft, hRest2⟩
    rcases Prod.mk.inj hRest2 with ⟨hRight, hResult⟩
    cases hMain
    cases hLeft
    cases hRight
    cases hResult
    cases hRhs
    unfold substitute1? Substitute1Guard
    simp
  · intro hSub
    unfold substitute1? at hSub
    split at hSub
    next hGuard =>
      cases Option.some.inj hSub
      rcases hGuard with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨main.out, main.f, main.x, main.y, left.out, right.out, result.out, left.x, left.y⟩, ?_, rfl⟩
      unfold Sub1PatternSubst.lhs
      rcases main with ⟨mOut, mF, mX, mY⟩
      rcases left with ⟨lOut, lF, lX, lY⟩
      rcases right with ⟨rOut, rF, rX, rY⟩
      rcases result with ⟨zOut, zF, zX, zY⟩
      simp only at h1 h2 h3 h4 h5 h6 h7
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      rfl
    next hNo =>
      contradiction

/-- Soundness of the repeated-variable `sub1` pattern.
Whenever a 9-variable pattern substitution `σ` matches four valid claims `(main, left, right, result)`,
the instantiated conclusion `σ.rhs` holds under the same interpretation. -/
theorem micromath_sub1_pattern_sound {D : Type} (interpret : Assignment D)
    (main left right result : Claim) (σ : Sub1PatternSubst)
    (hMatch : σ.lhs = (main, left, right, result))
    (hMain : Holds interpret main) (hLeft : Holds interpret left)
    (hRight : Holds interpret right) (hResult : Holds interpret result) :
    Holds interpret σ.rhs := by
  have hSub : substitute1? main left right result = some σ.rhs :=
    (micromath_sub1_pattern_iff_guard main left right result σ.rhs).mp ⟨σ, hMatch, rfl⟩
  exact substitute1_holds interpret main left right result σ.rhs hMain hLeft hRight hResult hSub

/-- A 9-variable pattern-matching substitution witness for the MeTTa / MM2 / C CMR engine rule
`(rule sub2 ((EQ $x $t $u $w) (EQ $u1 $u $a $b) (EQ $w1 $w $a $b) (EQ $x1 $t $u1 $w1)) (EQ $x1 $x $a $b))`. -/
structure Sub2PatternSubst where
  x  : Symbol
  t  : Symbol
  u  : Symbol
  w  : Symbol
  u1 : Symbol
  w1 : Symbol
  x1 : Symbol
  a  : Symbol
  b  : Symbol
  deriving DecidableEq, Repr

/-- Instantiating the 4 LHS pattern atoms of `sub2` under `σ : Sub2PatternSubst`. -/
def Sub2PatternSubst.lhs (σ : Sub2PatternSubst) : Claim × Claim × Claim × Claim :=
  (⟨σ.x, σ.t, σ.u, σ.w⟩,
   ⟨σ.u1, σ.u, σ.a, σ.b⟩,
   ⟨σ.w1, σ.w, σ.a, σ.b⟩,
   ⟨σ.x1, σ.t, σ.u1, σ.w1⟩)

/-- Instantiating the RHS conclusion atom of `sub2` under `σ : Sub2PatternSubst`. -/
def Sub2PatternSubst.rhs (σ : Sub2PatternSubst) : Claim :=
  ⟨σ.x1, σ.x, σ.a, σ.b⟩

/-- Exact Injection & Pattern-Matching Equivalence for `sub2`:
A 4-tuple of Micromath claims `(main, left, right, result)` matches the repeated-variable
MeTTa / MM2 / C CMR engine pattern `Sub2PatternSubst.lhs σ` with conclusion `σ.rhs = conclusion`
if and only if `Micromath.substitute2? main left right result = some conclusion`. -/
theorem micromath_sub2_pattern_iff_guard (main left right result conclusion : Claim) :
    (∃ σ : Sub2PatternSubst,
      σ.lhs = (main, left, right, result) ∧ σ.rhs = conclusion) ↔
    substitute2? main left right result = some conclusion := by
  constructor
  · rintro ⟨σ, hLhs, hRhs⟩
    unfold Sub2PatternSubst.lhs at hLhs
    unfold Sub2PatternSubst.rhs at hRhs
    rcases Prod.mk.inj hLhs with ⟨hMain, hRest1⟩
    rcases Prod.mk.inj hRest1 with ⟨hLeft, hRest2⟩
    rcases Prod.mk.inj hRest2 with ⟨hRight, hResult⟩
    cases hMain
    cases hLeft
    cases hRight
    cases hResult
    cases hRhs
    unfold substitute2? Substitute2Guard
    simp
  · intro hSub
    unfold substitute2? at hSub
    split at hSub
    next hGuard =>
      cases Option.some.inj hSub
      rcases hGuard with ⟨h1, h2, h3, h4, h5, h6, h7⟩
      refine ⟨⟨main.out, main.f, main.x, main.y, left.out, right.out, result.out, left.x, left.y⟩, ?_, rfl⟩
      unfold Sub2PatternSubst.lhs
      rcases main with ⟨mOut, mF, mX, mY⟩
      rcases left with ⟨lOut, lF, lX, lY⟩
      rcases right with ⟨rOut, rF, rX, rY⟩
      rcases result with ⟨zOut, zF, zX, zY⟩
      simp only at h1 h2 h3 h4 h5 h6 h7
      subst h1; subst h2; subst h3; subst h4; subst h5; subst h6; subst h7
      rfl
    next hNo =>
      contradiction

/-- Soundness of the repeated-variable `sub2` pattern.
Whenever a 9-variable pattern substitution `σ` matches four valid claims `(main, left, right, result)`,
the instantiated conclusion `σ.rhs` holds under the same interpretation. -/
theorem micromath_sub2_pattern_sound {D : Type} (interpret : Assignment D)
    (main left right result : Claim) (σ : Sub2PatternSubst)
    (hMatch : σ.lhs = (main, left, right, result))
    (hMain : Holds interpret main) (hLeft : Holds interpret left)
    (hRight : Holds interpret right) (hResult : Holds interpret result) :
    Holds interpret σ.rhs := by
  have hSub : substitute2? main left right result = some σ.rhs :=
    (micromath_sub2_pattern_iff_guard main left right result σ.rhs).mp ⟨σ, hMatch, rfl⟩
  exact substitute2_holds interpret main left right result σ.rhs hMain hLeft hRight hResult hSub

/-- Tagged claim/data representation. The tags separate the represented
cases; no capability admission, native space ownership or trusted ingress
protocol is established by this datatype. -/
inductive MmAtom where
  | eqClaim (out f x y : Symbol)
  | userData (head : String) (args : List Symbol)
  deriving DecidableEq, Repr

/-- Canonical encoding of a Micromath `Claim` into `MmAtom`. -/
def encodeClaimAtom (c : Claim) : MmAtom :=
  .eqClaim c.out c.f c.x c.y

/-- Readback / decoding of an `MmAtom` into `Option Claim`.
Ordinary `userData` atoms (even if `head = "EQ"`) decode to `none`. A host
must separately prove who is allowed to construct or publish `eqClaim`. -/
def decodeClaimAtom : MmAtom → Option Claim
  | .eqClaim out f x y => some ⟨out, f, x, y⟩
  | .userData _ _      => none

/-- Exact Readback Left-Inverse Theorem (`decodeClaimAtom ∘ encodeClaimAtom = some`). -/
theorem decodeClaimAtom_encodeClaimAtom (c : Claim) :
    decodeClaimAtom (encodeClaimAtom c) = some c := by
  cases c
  rfl

/-- Injective Encoding Theorem for Micromath claims into `MmAtom`. -/
theorem encodeClaimAtom_injective (c1 c2 : Claim)
    (h : encodeClaimAtom c1 = encodeClaimAtom c2) :
    c1 = c2 := by
  have hDec := congrArg decodeClaimAtom h
  rw [decodeClaimAtom_encodeClaimAtom, decodeClaimAtom_encodeClaimAtom] at hDec
  exact Option.some.inj hDec

/-- Tag-separation control: ordinary `userData "EQ" [out, f, x, y]` does not
decode as a claim. This is not a native authority-separation theorem. -/
theorem userData_eq_never_decodes_as_claim (args : List Symbol) :
    decodeClaimAtom (.userData "EQ" args) = none := by
  rfl

/-- Conservative-extension freshness guard for Micromath's `mm_new_def` (`(fresh def x1 (t u w))`):
The newly defined symbol `x1` must equal `nextFresh`, and `t, u, w` must all be strictly older
symbols (`< nextFresh`), preventing circular self-definitions `x1 = t(x1, w)`. -/
def NewDefFreshGuard (nextFresh x1 t u w : Symbol) : Bool :=
  decide (x1 = nextFresh ∧ t < nextFresh ∧ u < nextFresh ∧ w < nextFresh)

/-- Negative Control (Freshness / Non-Circularity of `mm_new_def`):
Any attempt to reference the newly defined symbol `x1` inside its own defining body
(`u = x1` or `w = x1` or `t = x1`) is rejected by `NewDefFreshGuard`. -/
theorem newDefFreshGuard_rejects_self_reference (nextFresh t w : Symbol) :
    NewDefFreshGuard nextFresh nextFresh t nextFresh w = false := by
  unfold NewDefFreshGuard
  simp

end Mettapedia.Languages.Micromath
