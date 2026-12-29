module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Arithmetic
public import Mettapedia.Languages.Lean.Spec.LiteralAdmission
public import Mettapedia.Languages.Lean.Spec.LiteralIteration
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# What a literal computation can return

The numeric part of the authored logic may return different digit terms for the same answer. The conversion judgment must be independent of that choice.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Mettapedia.Languages.Lean

namespace NumericAnswers

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Facts)
open Arithmetic
open Spec.NatLitArith (NatOp litE boolLit app2)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Γ : List (Ty H V)}
  {a b d : T B Γ digits} {m n : Nat}

/-- Leading zeros are allowed. A single term still has at most
one value. -/
theorem single (left : Written a m) (right : Written a n) : m = n := by
  induction left generalizing n with
  | zero => cases right; rfl
  | even _ ih =>
    cases right with
    | even tail => rw [ih tail]
  | odd _ ih =>
    cases right with
    | odd tail => rw [ih tail]

variable (X : Places V) (M : Places B.Names) [DecidableEq V]
  (C : GuardedPremises.Interpretation B) {A : ClosedJudgment Judged B → Prop}
  {hs : Facts Judged B Γ} (lines : ∀ j, A j → ¬ AboutNumbers j) (clean : ∀ h ∈ hs, ¬ AboutNumbers h)

section
include X M lines clean

theorem computes {o : Operation} (left : Written a m) (right : Written b n)
    (answer : Arithmetic.Derives C A hs (Statement.gives o a b d).judgment) :
    Written d (o.apply m n) :=
  answered_of_derives X M C lines clean (x := .gives o a b d) answer m n left right

theorem less (left : Written a m) (right : Written b n)
    (answer : Arithmetic.Derives C A hs (Statement.less a b).judgment) : m < n :=
  answered_of_derives X M C lines clean (x := .less a b) answer m n left right

/-- The order test asks for a difference. It need not have been
supplied as a canonical numeral. Evaluate an arbitrary digit
substitution in the proof of the sum. -/
theorem at_most (left : Written a m) (right : Written b n)
    (sum : Arithmetic.Derives C A hs (Statement.sum a d b).judgment) : m ≤ n := by
  obtain ⟨x,rfl⟩ := exists_spelled X M a
  obtain ⟨y,rfl⟩ := exists_spelled X M b
  obtain ⟨z,rfl⟩ := exists_spelled X M d
  have pure := (Arithmetic.derives_iff X M C (quiet_lines lines) clean (.sum x z y)).mp sum
  let value := fun _ : Rest B Γ => 0
  have eq : y.value value = x.value value + z.value value := holds_of_derived value pure
  rw [(written_spelled.mp left).value_eq value,(written_spelled.mp right).value_eq value] at eq
  omega

theorem by_value {o : Operation} (left : Written a m) (right : Written b n)
    (answer : Arithmetic.Derives C A hs (Statement.gives o a b d).judgment) (result : Nat) :
    Written d result ↔ result = o.apply m n := by
  have seen := computes X M C lines clean left right answer
  exact ⟨fun h => single h seen,fun eq => eq.symm ▸ seen⟩

theorem canonical_result (o : Operation) (m n result : Nat) :
    Arithmetic.Derives C A hs (Statement.gives o (numeral m) (numeral n) (numeral result)).judgment ↔
      result = o.apply m n :=
  Arithmetic.derives_iff_holds X M C lines clean (.gives o m n result)

theorem canonical_le (m n : Nat) :
    (∃ x, Arithmetic.Derives C A hs (Statement.sum (numeral m) x (numeral n)).judgment) ↔ m ≤ n := by
  constructor
  · rintro ⟨x,seen⟩
    exact at_most X M C lines clean (written_numeral m) (written_numeral n) seen
  · intro le
    exact ⟨numeral (n - m),(derives_iff_holds X M C lines clean (.sum m (n - m) n)).mpr
      (show n = m + (n - m) by omega)⟩

end


/-- The arithmetic premises of Computes and the four comparison
cases, at the operations covered by the structural literal family. -/
inductive Numeric : NatOp → Operation → Prop
  | plus : Numeric .add .add
  | minus : Numeric .sub .sub
  | times : Numeric .mul .mul
  | power : Numeric .pow .pow
  | shift : Numeric .shiftLeft .shiftLeft

inductive ResultFor (C : GuardedPremises.Interpretation B) (A : ClosedJudgment Judged B → Prop)
    (hs : Facts Judged B Γ) :
    NatOp → T B Γ digits → T B Γ digits → Spec.Expr → Prop
  | number {op : NatOp} {f : Operation} {a b c : T B Γ digits} {k : Nat} : Numeric op f →
      Arithmetic.Derives C A hs (Statement.gives f a b c).judgment →
      Written c k → ResultFor C A hs op a b (litE k)
  | equal {a : T B Γ digits} : ResultFor C A hs .beq a a (boolLit true)
  | smaller {a b : T B Γ digits} : Arithmetic.Derives C A hs (Statement.less a b).judgment →
      ResultFor C A hs .beq a b (boolLit false)
  | larger {a b : T B Γ digits} : Arithmetic.Derives C A hs (Statement.less b a).judgment →
      ResultFor C A hs .beq a b (boolLit false)
  | le {a b d : T B Γ digits} : Arithmetic.Derives C A hs (Statement.sum a d b).judgment →
      ResultFor C A hs .ble a b (boolLit true)
  | gt {a b : T B Γ digits} : Arithmetic.Derives C A hs (Statement.less b a).judgment →
      ResultFor C A hs .ble a b (boolLit false)

variable {op : NatOp} {result : Spec.Expr}

section
include X M lines clean

theorem value (left : Written a m) (right : Written b n)
    (answered : ResultFor C A hs op a b result) : result = op.eval m n := by
  cases answered with
  | number which derived out =>
    rw [single out (computes X M C lines clean left right derived)]
    cases which <;> rfl
  | equal =>
    have eq := single left right
    subst n
    exact congrArg boolLit (show true = (m == m) from (beq_self_eq_true _).symm)
  | smaller h =>
    have ne := Nat.ne_of_lt (less X M C lines clean left right h)
    exact congrArg boolLit (show false = (m == n) from (beq_eq_false_iff_ne.mpr ne).symm)
  | larger h =>
    have ne := Nat.ne_of_gt (less X M C lines clean right left h)
    exact congrArg boolLit (show false = (m == n) from (beq_eq_false_iff_ne.mpr ne).symm)
  | le h =>
    exact congrArg boolLit (Nat.ble_eq.mpr (at_most X M C lines clean left right h)).symm
  | gt h =>
    have ne := Nat.not_le_of_lt (less X M C lines clean right left h)
    exact congrArg boolLit (Bool.eq_false_iff.mpr (fun z => ne (Nat.ble_eq.mp z))).symm

theorem exact_result (m n : Nat) :
    ResultFor C A hs op (numeral m) (numeral n) result ↔ result = op.eval m n := by
  refine ⟨value X M C lines clean (written_numeral _) (written_numeral _),?_⟩
  rintro rfl
  have num (o : NatOp) (f : Operation) (allowed : Numeric o f) :
      ResultFor C A hs o (numeral m) (numeral n) (litE (f.apply m n)) :=
    .number allowed ((canonical_result X M C lines clean f m n _).mpr rfl) (written_numeral _)
  have lower (x y : Nat) (lt : x < y) : Arithmetic.Derives C A hs
      (Statement.less (numeral x) (numeral y)).judgment :=
    (derives_iff_holds X M C lines clean (.less x y)).mpr lt
  cases op with
  | add => exact num _ _ .plus
  | sub => exact num _ _ .minus
  | mul => exact num _ _ .times
  | pow => exact num _ _ .power
  | shiftLeft => exact num _ _ .shift
  | beq =>
    change ResultFor _ _ _ _ _ _ (boolLit (m == n))
    rcases Nat.lt_trichotomy m n with lo|eq|hi
    · rw [beq_eq_false_iff_ne.mpr lo.ne]
      exact .smaller (lower _ _ lo)
    · subst n
      rw [beq_self_eq_true]
      exact .equal
    · rw [beq_eq_false_iff_ne.mpr hi.ne']
      exact .larger (lower _ _ hi)
  | ble =>
    change ResultFor _ _ _ _ _ _ (boolLit (Nat.ble m n))
    by_cases h : m ≤ n
    · rw [Nat.ble_eq.mpr h]
      obtain ⟨d,sum⟩ := (canonical_le X M C lines clean m n).mpr h
      exact .le sum
    · rw [Bool.eq_false_iff.mpr (show ¬ Nat.ble m n = true from fun eq => h (Nat.ble_eq.mp eq))]
      exact .gt (lower _ _ (Nat.lt_of_not_ge h))
end


open Spec (Env Equation EnvClosed LocalDecl TypedDefEq)
open _root_.Lean (DefinitionSafety)
open Spec.NatLitArith (natE)
variable {E E' : Env} {eqs eqs' : Equation → Prop} {eqL : List Equation} {fuel U : Nat}
  {s : DefinitionSafety} {Δ : List LocalDecl}

section
include X M lines clean

/-- Only the original equations can license the arithmetic shortcut.
The receiving context may have grown since they were checked. -/
theorem licensed (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (validated : Spec.LiteralAdmission.check E eqL fuel op)
    (growth : E.LE E') (kept : ∀ df, eqs df → eqs' df)
    (left : Written a m) (right : Written b n)
    (answered : ResultFor C A hs op a b result) :
    TypedDefEq true .strictNeverZero E' eqs' U s Δ
      (app2 op.name (litE m) (litE n)) result (.const op.ty []) := by
  have original := Spec.LiteralAdmission.checked closed allowed validated
  have current := Spec.LiteralAdmission.transport original growth kept
  rw [value X M C lines clean left right answered]
  exact Spec.LiteralAdmission.reuse current U s Δ m n

/-- A second application of the same interface to the binary right
shift. Here the supporting entry is a finite sequence of divisions
including a verified fixed point. -/
theorem shift_right {path : List Nat} {k : Nat} {x y : Spec.Expr}
    (closed : EnvClosed E eqs) (allowed : ∀ df ∈ eqL, eqs df)
    (admission : Spec.LiteralIteration.check E eqL fuel
      (Spec.LiteralIteration.claims `Nat.shiftRight `Nat.div 2 m path) = .ok ())
    (halves : Spec.LiteralIteration.halving m path = true)
    (growth : E.LE E') (kept : ∀ df, eqs df → eqs' df)
    (inputX : TypedDefEq true .strictNeverZero E' eqs' U s Δ x (litE m) natE)
    (inputY : TypedDefEq true .strictNeverZero E' eqs' U s Δ y (litE n) natE)
    (left : Written a m) (right : Written b n)
    (answered : Arithmetic.Derives C A hs (Statement.gives .shiftRight a b d).judgment)
    (out : Written d k) :
    TypedDefEq true .strictNeverZero E' eqs' U s Δ
      (app2 `Nat.shiftRight x y) (litE k) natE := by
  have same : k = m >>> n := single out (computes X M C lines clean left right answered)
  rw [same,← Spec.LiteralIteration.halving_value halves n]
  exact Spec.LiteralIteration.later closed allowed admission growth kept inputX inputY

theorem bad_difference :
    ¬ ResultFor C A hs .ble (numeral 7) (numeral 4) (boolLit true) := by
  intro wrong
  have eq := value X M C lines clean (written_numeral 7) (written_numeral 4) wrong
  change boolLit true = boolLit false at eq
  simp [boolLit] at eq

theorem one_times_zero :
    ResultFor C A hs .mul (numeral 1) (numeral 0) (litE 0) ∧
    ¬ ResultFor C A hs .mul (numeral 1) (numeral 0) (litE 1) := by
  constructor
  · exact (exact_result X M C lines clean 1 0).mpr rfl
  · intro wrong
    cases (exact_result X M C lines clean 1 0).mp wrong

end

end NumericAnswers
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
