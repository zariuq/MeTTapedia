module

public import Mettapedia.OSLF.Syntax.RhoScopedComputedReadings
public import Mettapedia.OSLF.Syntax.RhoScopedFiniteSuccessors

/-!
# Executable least partners and residuals on the original rho quotient

The name substituted into the input body is the quotation of the actual
payload. The surrounding parallel inventory is retained once. The receiver
and channel may be open, and the continuation may refer to both the
received name and ambient variables.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.RhoScopedSearch

open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls
open RhoSchema.IntrinsicEncoding RhoIntrinsicReadback RhoCanonicalNamePairs
open RhoIntrinsicCanonicalBag RhoScopedConstructorInventory
open RhoScopedReactionReadout RhoScopedParallelEvents RhoScopedParallelInventory
open MeTTaIL.Syntax

variable {Γ Δ : Ctx sig}

open RhoScopedParallelContexts RhoScopedParallelReactiveSystem
open Mettapedia.GSLT.RedexRelativeCongruence

local instance (Γ : Ctx sig) : DecidableEq (Process Γ) :=
  equationClassDecision Γ Srt.pr

local instance (Γ : Ctx sig) : DecidableEq (Name Γ) :=
  equationClassDecision Γ Srt.nm

attribute [local instance] readingEq

open RhoScopedInstanceReadout

/-- Eliminate exactly the new binder. Projection uses quotiented binding
substitution in both operands, with no choice of representatives. -/
def contract : Reading Γ → Process Γ
  | .communication _ payload continuation => instQ continuation (quote payload)
  | .reflection payload => payload

theorem inst_receive (n : Name Γ) (c : Process (Srt.nm :: Γ)) :
    instQ c n = receive n c := by
  induction n using Quotient.inductionOn with
  | _ n =>
    induction c using Quotient.inductionOn with
    | _ c =>
      have e : extend n = receiveRaw n := by funext s v; cases v <;> rfl
      change project (bind (extend n) c) = _
      rw [e]
      exact (receive_project n c).symm

theorem contract_eq (r : Reading Γ) : contract r = r.target := by
  cases r with
  | communication => exact inst_receive _ _
  | reflection => rfl

/-- Multiset subtraction needs equality only of canonical prime patterns. -/
def difference (x y : Process Γ) : Process Γ := write (read x - read y)

theorem difference_irrel (x y : Process Γ) (d : DecidableEq (Prime Γ)) :
    difference x y = (letI := d; write (read x - read y)) := by
  exact congrArg (fun dec : DecidableEq (Prime Γ) =>
    letI := dec; write (read x - read y)) (Subsingleton.elim _ d)

def required (x : Process Γ) (r : Reading Γ) : Process Γ := difference r.source x

theorem required_eq (x : Process Γ) (r : Reading Γ) :
    required x r = RhoScopedFiniteSuccessors.missing x r :=
  difference_irrel _ _ (Classical.decEq _)

def result (x : Process Γ) (r : Reading Γ) : Process Γ :=
  join (contract r) (difference x r.source)

theorem result_eq (x : Process Γ) (r : Reading Γ) :
    result x r = RhoScopedFiniteSuccessors.outcome x r :=
  congrArg₂ join (contract_eq _) (difference_irrel _ _ (Classical.decEq _))

variable (permit : SourceRule → Bool)

def enabled (first extra : Process Γ) : List (Reading Γ) :=
  (readings permit (join first extra)).filter fun r => equationClassTest (required first r) extra

theorem enabled_nodup (first extra : Process Γ) : (enabled permit first extra).Nodup :=
  (readings_nodup permit _).filter _

theorem enabled_iff (first extra : Process Γ) (r : Reading Γ) :
    r ∈ enabled permit first extra ↔
      r ∈ RhoScopedFiniteSuccessors.enabledReadings (allows permit) first extra := by
  simp only [enabled, List.mem_filter, readings_iff, equationClassTest_true_iff, required_eq,
    RhoScopedFiniteSuccessors.enabledReadings, Finset.mem_filter,
    RhoScopedFiniteReactions.mem_catalogue]

theorem enabled_exact (first extra : Process Γ) (r : Reading Γ) :
    r ∈ enabled permit first extra ↔
      allows permit r.rule ∧ required first r = extra := by
  constructor
  · intro h
    obtain ⟨hl, hm⟩ := List.mem_filter.mp h
    exact ⟨((readings_iff permit _ _).mp hl).2, (equationClassTest_true_iff _ _).mp hm⟩
  · rintro ⟨ok, eq⟩
    let root := realize (allows permit) r ok
    have readout : rootReading root = r := rootReading_realize _ _ _
    have least : extra = leastLabel first root := by
      rw [← RhoScopedFiniteSuccessors.root_missing, readout, ← required_eq, eq]
    have incl := RhoScopedFiniteSuccessors.root_included first extra root least
    rw [← rootReading_source, readout] at incl
    exact List.mem_filter.mpr ⟨(readings_iff _ _ _).mpr ⟨incl, ok⟩,
      (equationClassTest_true_iff _ _).mpr eq⟩

/-- Distinct target classes. Consult enabled instead to retain different
communication and reflection readings producing the same target. -/
def successors (first extra : Process Γ) : List (Process Γ) :=
  ((enabled permit first extra).map (result first)).dedup

theorem successors_nodup (first extra : Process Γ) : (successors permit first extra).Nodup :=
  List.nodup_dedup _

theorem successors_iff (first extra second : Process Γ) :
    second ∈ successors permit first extra ↔
      ActIPO (reactionRules sourceRules (allows permit))
        (arrow extra) (arrow first) (arrow second) := by
  simp only [← RhoScopedFiniteSuccessors.mem_successors_iff,
    RhoScopedFiniteSuccessors.successors, Finset.mem_image, successors,
    List.mem_dedup, List.mem_map]
  exact exists_congr fun r => and_congr (enabled_iff permit _ _ _)
    (by rw [result_eq])

theorem step_iff (first second : Process Γ) :
    second ∈ successors permit first (zero Γ) ↔
      RhoScopedParallelEvents.Step (rules := sourceRules) (admitted := allows permit) first second :=
  (successors_iff permit _ _ _).trans (step_iff_actIPO_identity first second).symm

def allRules : SourceRule → Bool := fun _ => true

/-- At the empty scope and unit partner the direct comparison reaches the
independently authored COMM, reflection and parallel closure relation. -/
theorem closed_iff (t u : Term sig [] Srt.pr) :
    project u ∈ successors allRules (project t) (zero []) ↔ ParallelStepModE t u := by
  rw [step_iff, RhoScopedParallelSourceAdequacy.parallelStepModE_iff_event]
  have eq : allows allRules = withReflection := by
    funext r
    exact propext (iff_true_intro rfl)
  rw [eq]

end Mettapedia.OSLF.Binding.RhoScopedSearch

