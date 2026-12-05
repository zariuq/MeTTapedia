module

public import Mettapedia.Languages.Lean.ModuleManifest.ExportSupport
public import Mathlib.Logic.Relation
public import Init.Data.List.FinRange

/-!
# Leaf-first detection of pending builds

The dependency relation is the relation for the selected observer. Targets
can distinguish a logical interface, a private artifact, and executable
metadata by taking the target type to include the observed phase.
-/

public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier

open _root_.Relation (ReflTransGen)

variable {Target : Type*}

/-- A target has pending work when it reaches a recorded input mismatch. -/
def Pending (depends : Target → Target → Prop) (mismatch : Target → Prop)
    (target : Target) : Prop :=
  ∃ input, ReflTransGen depends target input ∧ mismatch input

/-- A target with a local mismatch can be checked once its own dependencies
are fresh. -/
def Ready (depends : Target → Target → Prop) (mismatch : Target → Prop)
    (target : Target) : Prop :=
  mismatch target ∧ ∀ {input}, depends target input → ¬ Pending depends mismatch input

theorem pending_iff_local_or_dependency
    {depends : Target → Target → Prop} {mismatch : Target → Prop} {target : Target} :
    Pending depends mismatch target ↔
      mismatch target ∨ ∃ input, depends target input ∧ Pending depends mismatch input := by
  constructor
  · rintro ⟨endpoint, path, changed⟩
    rcases path.cases_head with rfl | ⟨first, edge, rest⟩
    · exact .inl changed
    · exact .inr ⟨first, edge, endpoint, rest, changed⟩
  · rintro (changed | ⟨first, edge, endpoint, rest, changed⟩)
    · exact ⟨target, .refl, changed⟩
    · exact ⟨endpoint, (ReflTransGen.single edge).trans rest, changed⟩

theorem pending_iff_reaches_ready
    {depends : Target → Target → Prop} {mismatch : Target → Prop}
    (ordered : WellFounded fun input target => depends target input) (target : Target) :
    Pending depends mismatch target ↔
      ∃ input, ReflTransGen depends target input ∧ Ready depends mismatch input := by
  refine ⟨?_, ?_⟩
  · classical
    induction target using ordered.induction with
    | h target ih =>
      intro pending
      by_cases children : ∃ input, depends target input ∧ Pending depends mismatch input
      · obtain ⟨first, edge, dirty⟩ := children
        obtain ⟨input, route, ready⟩ := ih first edge dirty
        exact ⟨input, (ReflTransGen.single edge).trans route, ready⟩
      · have localMismatch := (pending_iff_local_or_dependency.mp pending).resolve_right children
        exact ⟨target, .refl, localMismatch, fun edge dirty => children ⟨_, edge, dirty⟩⟩
  · rintro ⟨input, route, ready⟩
    exact ⟨input, route, ready.1⟩

open ExportSupport (Headers Enabled Descends)

/-- Project the catalogue occurrences enabled for this build observer to
the dependency relation used to detect pending work. -/
def ObservedImport (header : Headers) (enabled : Enabled) (target input : Lean.Name) : Prop :=
  ∃ (position : Nat) (entry : Lean.Import),
    enabled target position = true ∧ (header target)[position]? = some entry ∧ entry.module = input

theorem pending_iff_reaches_ready_import
    {header : Headers} {rank : Lean.Name → Nat} (ordered : Descends header rank)
    (enabled : Enabled) (mismatch : Lean.Name → Prop) (target : Lean.Name) :
    Pending (ObservedImport header enabled) mismatch target ↔
      ∃ input, ReflTransGen (ObservedImport header enabled) target input ∧
        Ready (ObservedImport header enabled) mismatch input := by
  apply pending_iff_reaches_ready
  apply Subrelation.wf (r := InvImage (· < ·) rank) _ (InvImage.wf rank Nat.lt_wfRel.wf)
  rintro input source ⟨index, entry, _, found, rfl⟩
  exact ordered source index entry found

namespace RankedCut

/-- A retained target is unchanged and reads only retained targets. An
invalidated target either has a mismatch or reads a smaller-ranked invalidated
target. The ranks witness paths to changes even in a cyclic dependency graph. -/
structure Valid (depends : Target → Target → Prop) (mismatch : Target → Prop)
    (ranks : Target → Option Nat) : Prop where
  retained : ∀ target, ranks target = none →
    ¬ mismatch target ∧ ∀ input, depends target input → ranks input = none
  invalidated : ∀ target rank, ranks target = some rank → mismatch target ∨
    ∃ input lower, depends target input ∧ ranks input = some lower ∧ lower < rank

private theorem Valid.pending_of_rank {depends : Target → Target → Prop}
    {mismatch : Target → Prop} {ranks : Target → Option Nat}
    (valid : Valid depends mismatch ranks) (target : Target) (rank : Nat)
    (ranked : ranks target = some rank) : Pending depends mismatch target := by
  induction rank using Nat.strongRecOn generalizing target with
  | _ rank ih =>
      rcases valid.invalidated target rank ranked with localMismatch | ⟨input, lower, edge, found, less⟩
      · exact ⟨target, .refl, localMismatch⟩
      · obtain ⟨origin, path, changed⟩ := ih lower less input found
        exact ⟨origin, (ReflTransGen.single edge).trans path, changed⟩

private theorem Valid.retained_along {depends : Target → Target → Prop}
    {mismatch : Target → Prop} {ranks : Target → Option Nat}
    (valid : Valid depends mismatch ranks) {target input : Target}
    (path : ReflTransGen depends target input) (retained : ranks target = none) :
    ranks input = none := by
  induction path with
  | refl => exact retained
  | tail _ edge ih => exact (valid.retained _ ih).2 _ edge

theorem Valid.invalidated_iff_pending {depends : Target → Target → Prop}
    {mismatch : Target → Prop} {ranks : Target → Option Nat}
    (valid : Valid depends mismatch ranks) (target : Target) :
    (ranks target).isSome = true ↔ Pending depends mismatch target := by
  constructor
  · intro marked
    cases found : ranks target with
    | none => simp [found] at marked
    | some rank => exact valid.pending_of_rank target rank found
  · rintro ⟨origin, path, mismatchAtOrigin⟩
    cases found : ranks target with
    | some => rfl
    | none =>
        exact ((valid.retained origin (valid.retained_along path found)).1 mismatchAtOrigin).elim

private def checkNode {n : Nat} (inputs : Fin n → List (Fin n)) (mismatch : Fin n → Bool)
    (ranks : Fin n → Option Nat) (target : Fin n) : Bool :=
  match ranks target with
  | none => !mismatch target && (inputs target).all fun input => (ranks input).isNone
  | some rank => mismatch target || (inputs target).any fun input =>
      match ranks input with
      | none => false
      | some lower => decide (lower < rank)

/-- Check one local condition per target and inspect its immediate inputs. -/
def check {n : Nat} (inputs : Fin n → List (Fin n)) (mismatch : Fin n → Bool)
    (ranks : Fin n → Option Nat) : Bool :=
  (List.finRange n).all (checkNode inputs mismatch ranks)

theorem check_iff_valid {n : Nat} {inputs : Fin n → List (Fin n)} {mismatch : Fin n → Bool}
    {ranks : Fin n → Option Nat} :
    check inputs mismatch ranks = true ↔ Valid (fun target input => input ∈ inputs target)
      (fun target => mismatch target = true) ranks := by
  constructor
  · intro checked
    have localChecks : (List.finRange n).all (checkNode inputs mismatch ranks) = true := checked
    have atTarget (target : Fin n) : checkNode inputs mismatch ranks target = true :=
      List.all_eq_true.mp localChecks target (List.mem_finRange target)
    constructor
    · intro target retained
      have conditions := atTarget target
      rw [checkNode, retained] at conditions
      obtain ⟨unchanged, inputsRetained⟩ := Bool.and_eq_true_iff.mp conditions
      refine ⟨fun changed => by simp [changed] at unchanged, ?_⟩
      intro input edge
      have isNone := List.all_eq_true.mp inputsRetained input edge
      cases found : ranks input with
      | none => rfl
      | some lower => simp [found] at isNone
    · intro target rank ranked
      have conditions := atTarget target
      rw [checkNode, ranked] at conditions
      rcases Bool.or_eq_true_iff.mp conditions with changed | lowerInput
      · exact .inl changed
      · obtain ⟨input, edge, checkLower⟩ := List.any_eq_true.mp lowerInput
        cases found : ranks input with
        | none => simp [found] at checkLower
        | some lower => exact .inr ⟨input, lower, edge, found, by simpa [found] using checkLower⟩
  · intro valid
    unfold check
    apply List.all_eq_true.mpr
    intro target _
    cases found : ranks target with
    | none =>
        obtain ⟨unchanged, inputsRetained⟩ := valid.retained target found
        rw [checkNode, found]
        refine Bool.and_eq_true_iff.mpr ⟨by simpa using unchanged, List.all_eq_true.mpr ?_⟩
        intro input edge
        simp [inputsRetained input edge]
    | some rank =>
        rw [checkNode, found]
        apply Bool.or_eq_true_iff.mpr
        rcases valid.invalidated target rank found with changed | ⟨input, lower, edge, ranked, less⟩
        · exact .inl changed
        · exact .inr (List.any_eq_true.mpr ⟨input, edge, by simp [ranked, less]⟩)

/-- Successful checking recovers the exact reverse closure of mismatches. -/
theorem checked_exact {n : Nat} {inputs : Fin n → List (Fin n)} {mismatch : Fin n → Bool}
    {ranks : Fin n → Option Nat} (checked : check inputs mismatch ranks = true) (target : Fin n) :
    (ranks target).isSome = true ↔
      Pending (fun source input => input ∈ inputs source) (fun input => mismatch input = true) target :=
  (check_iff_valid.mp checked).invalidated_iff_pending target

namespace Controls

private def inputs (target : Fin 3) : List (Fin 3) := if target = 0 then [1, 2] else []
private def changed (target : Fin 3) : Bool := target == 1
private def ranks (target : Fin 3) : Option Nat := if target = 0 then some 1 else if target = 1 then some 0 else none

example : check inputs changed ranks = true := by decide

example : check inputs changed (fun target => if target = 1 then some 0 else none) = false := by decide

example : check (fun target : Fin 1 => [target]) (fun _ => false) (fun _ => some 0) = false := by decide

end Controls
end RankedCut

namespace Controls

private def reads (consumer input : Bool) : Prop := consumer = true ∧ input = false
private def recorded (target : Bool) : Nat := if target then 2 else 1
private def observed (target : Bool) : Nat := if target then 3 else 2
private def mismatch (target : Bool) : Prop := recorded target ≠ observed target

example : Ready reads mismatch false := by
  refine ⟨by unfold mismatch recorded observed; decide, ?_⟩
  intro input edge
  exact False.elim (Bool.noConfusion edge.1)

example : Pending reads mismatch true ∧ ¬ Ready reads mismatch true := by
  constructor
  · exact ⟨true, .refl, by unfold mismatch recorded observed; decide⟩
  · intro ready
    exact ready.2 ⟨rfl, rfl⟩ ⟨false, .refl, by unfold mismatch recorded observed; decide⟩

end Controls

#print axioms pending_iff_reaches_ready
#print axioms pending_iff_reaches_ready_import
#print axioms RankedCut.checked_exact

end Mettapedia.Languages.Lean.ModuleManifest.BuildFrontier
