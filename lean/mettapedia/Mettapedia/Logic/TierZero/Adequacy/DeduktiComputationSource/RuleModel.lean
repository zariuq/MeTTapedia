module

public import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
public meta import Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.Claims
import all Init.Data.Repr

/-!
# The judgments of Dedukti's kernel about terms of the calculus
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues

open Mettapedia.GSLT
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Ctx lift subst0)
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (TreeValues)
open Mettapedia.GSLT.Dedukti (Theory Conv ConvApplied PatternFact RuleForm RuleTypingLaws RigidHead underBinder
  consAssignment)
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

variable {told used : Theory} {static : String → Prop} (L : RuleTypingLaws told used static) (name : Nat → String)

include L in
/-- What is defined in the smaller theory is closed too. -/
theorem closed (s : Stage) : (s.theory told used).ClosedBodies :=
  match s with
  | ⟨_, true⟩ => fun n t body => L.closed n t (L.contained.body n t body)
  | ⟨_, false⟩ => L.closed

/-! ## Places -/

/-- The move to a place behind `n` more variables. -/
def raisedBy (n : Nat) : Nat → LF.Term := fun i => .var (i + n)

theorem inst_raisedBy (n : Nat) (t : LF.Term) :
    Dedukti.inst Dedukti.raised (Dedukti.inst (raisedBy n) t) = Dedukti.inst (raisedBy (n + 1)) t :=
  (Dedukti.inst_inst _ _ t).trans (congrArg (Dedukti.inst · t) (funext fun i => Dedukti.inst_var _ (i + n)))

/-- **The second place is behind some more variables.** What is compared strictly there is compared strictly here. -/
def Later (s s' : Stage) (κ : Nat → LF.Term) : Prop :=
  ∃ Ξ : Ctx, s'.context = Ξ ++ s.context ∧ κ = raisedBy Ξ.length ∧ (s'.strict = true → s.strict = true)

theorem later_andThen {s s' s'' : Stage} {κ κ' : Nat → LF.Term} :
    Later s s' κ → Later s' s'' κ' → Later s s'' fun i => Dedukti.inst κ' (κ i) := by
  rintro ⟨Ξ, here, rfl, strict⟩ ⟨Ξ', there, rfl, strict'⟩
  refine ⟨Ξ' ++ Ξ, there.trans (by rw [here, List.append_assoc]), funext fun i => ?_, strict ∘ strict'⟩
  refine (Dedukti.inst_var _ (i + Ξ.length)).trans (congrArg LF.Term.var ?_)
  rw [List.length_append]
  omega

/-- What `told` makes convertible is convertible at every place. -/
theorem Later.same {s s' : Stage} {κ : Nat → LF.Term} (after : Later s s' κ) {t u : LF.Term}
    (same : Same L s t u) : Same L s' (Dedukti.inst κ t) (Dedukti.inst κ u) := by
  obtain ⟨_, _, _, strict⟩ := after
  have moved := Conv.instantiate (closed L s) κ 0 same
  match s, s', strict with
  | ⟨_, true⟩, ⟨_, true⟩, _ | ⟨_, false⟩, ⟨_, false⟩, _ => exact moved
  | ⟨_, true⟩, ⟨_, false⟩, _ => exact moved.mono L.contained
  | ⟨_, false⟩, ⟨_, true⟩, strict => exact nomatch strict rfl

/-- A type is kept behind more variables. -/
theorem ty_raised {Δ : Ctx} {t A : LF.Term} (typed : L.Ty Δ t A) : ∀ Ξ : Ctx,
    L.Ty (Ξ ++ Δ) (Dedukti.inst (raisedBy Ξ.length) t) (Dedukti.inst (raisedBy Ξ.length) A)
  | [] => by
      rw [show raisedBy ([] : Ctx).length = LF.Term.var from rfl, Dedukti.inst_self, Dedukti.inst_self]
      exact typed
  | D :: Ξ => by
      have next := L.rename (.insert D (Ξ ++ Δ)) (ty_raised typed Ξ)
      rw [inst_raisedBy, inst_raisedBy] at next
      exact next

theorem Later.ty {s s' : Stage} {κ : Nat → LF.Term} (after : Later s s' κ) {t A : LF.Term}
    (typed : L.Ty s.context t A) : L.Ty s'.context (Dedukti.inst κ t) (Dedukti.inst κ A) := by
  obtain ⟨Ξ, there, rfl, _⟩ := after
  rw [there]
  exact ty_raised L typed Ξ

/-! ## The model -/

/-- The sort `Universe` in numbers. -/
def universeCode : SortCode := .former 1 []

/-- What a tree with this head says at a place. -/
def meaningOf (s : Stage) : HeadCode → List (Nat × Value) → Prop
  | .judgment i _, fields => Said L s i (fields.map (·.2))
  | _, _ => False

/-- **The judgments of the page about the values of trees.** An expression of the sort `Universe` stands for a sort of
the calculus. -/
def model : SequentValues where
  toTreeValues := values name
  Fits q v := q = universeCode → ∃ s, v.here.term = .srt s
  Stage := Stage
  Later := Later
  meaning := meaningOf L
  stay := .var
  andThen κ κ' := fun i => Dedukti.inst κ' (κ i)
  fits_act κ {_ v} fits same := by
    obtain ⟨s, sort⟩ := fits same
    exact ⟨s, congrArg (Dedukti.inst κ) sort⟩
  act_stay := Value.move_self
  act_andThen κ κ' v := (Value.move_move κ' κ v).symm
  later_stay s := ⟨[], rfl, rfl, id⟩
  later_andThen := later_andThen

/-- The values below a new variable. -/
abbrev fresh (ν : Nat → Value) : Nat → Value :=
  TreeValues.consValue ⟨{ term := .var 0 }, {}⟩ fun i => (ν i).move Dedukti.raised

/-- All operations and moves keep conversion. -/
theorem kept (s : Stage) : (values name).Kept fun v w => Same L s v.here.term w.here.term where
  newest := .refl _
  act κ _ _ same := Conv.instantiate (closed L s) κ 0 same
  combine h fields fields' related := by
    cases h with
    | operation i _ => exact operationValue_related i related
    | _ => exact .refl _

/-- The judgments of the page are followed by the equation. -/
theorem judgments_count : kernel.judgments.length = 45 := by kernel_reflexivity

/-- **The equation says that two terms are convertible.** -/
def equations : (model L name).EquationsAt kernel.judgments.length where
  same s v w := Same L s v.here.term w.here.term
  meaning_iff s sorts l r := by
    rw [judgments_count]
    exact Iff.rfl
  refl _ _ := .refl _
  symm same := .symm _ _ same
  trans same next := .trans _ _ _ same next
  kept := kept L name
  enter s := ⟨⟨.srt .type :: s.context, s.strict⟩, ⟨[.srt .type], rfl, rfl, id⟩, fun _ _ same => same⟩

end Mettapedia.Logic.TierZero.Adequacy.DeduktiComputationSource.RuleValues
