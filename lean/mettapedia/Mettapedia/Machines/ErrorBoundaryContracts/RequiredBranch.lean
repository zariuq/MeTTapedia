module

public import Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes

/-!
# Required inputs versus alternative witnesses

A map promises a result for every input position. Its continuation
therefore depends on each element's result. This differs from a search
whose alternatives independently produce whole witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes

open RunContracts.ScopedOutcome (Outcome)
open OrderedProtocol.Completion

variable {A B E : Type*}

/-- Strict traversal. A list value is assembled only when each position
provides its own value; a failing position does not disappear. -/
def mapAll (each : A → Alternatives B E) : List A → Alternatives (List B) E
  | [] => [.value []]
  | head :: tail => depend (each head) fun a =>
      depend (mapAll each tail) fun b => [.value (a :: b)]

theorem mapAll_values_cons (each : A → Alternatives B E) (head : A) (tail : List A) :
    values (mapAll each (head :: tail)) =
      (values (each head)).flatMap fun headValue => (values (mapAll each tail)).map (headValue :: ·) := by
  rw [mapAll, depend_values]
  apply List.flatMap_congr
  intro headValue _
  rw [depend_values]
  simp [values, Outcome.value?]
  exact (List.flatMap_map (headValue :: ·) (fun xs : List B => [xs]) _).symm.trans
    (List.flatMap_singleton' _)

theorem missing_input_blocks_values (each : A → Alternatives B E) {missing : A}
    (failed : values (each missing) = []) (inputs : List A) (required : missing ∈ inputs) :
    values (mapAll each inputs) = [] := by
  induction inputs with
  | nil => exact (List.not_mem_nil required).elim
  | cons head tail ih =>
    rw [mapAll_values_cons]
    rcases List.mem_cons.mp required with same | inTail
    · subst head
      simp [failed]
    · simp [ih inTail]

/-- The earlier positions each return a value. The required diagnostic is
then the sole result, independently of the uninspected later positions. -/
theorem mapAll_first_fault (each : A → Alternatives B E) (before after : List A)
    (bad : A) (diagnostic : E)
    (earlier : ∀ input ∈ before, ∃ output, each input = [.value output])
    (failed : each bad = [.raised diagnostic]) :
    mapAll each (before ++ bad :: after) = [.raised diagnostic] := by
  induction before with
  | nil => simp [mapAll, failed]
  | cons head tail ih =>
    obtain ⟨value, ready⟩ := earlier head List.mem_cons_self
    have tailReady : ∀ input ∈ tail, ∃ output, each input = [.value output] :=
      fun input member => earlier input (List.mem_cons_of_mem _ member)
    simp [mapAll, ready, ih tailReady]

theorem adding_error_preserves_successes (left right : Alternatives A E) (error : E)
    (found : (left ++ right).any Outcome.isValue = true) :
    publish (left ++ .raised error :: right) = publish (left ++ right) := by
  have still : (left ++ .raised error :: right).any Outcome.isValue = true := by
    simpa [Outcome.isValue] using found
  unfold publish SuccessPriorityRel.select
  simp only [Bool.not_not]
  rw [if_pos still, if_pos found]
  simp only [List.filter_append, List.filter_cons, Outcome.isValue, Bool.false_eq_true, if_false]

/-- The opposite completed policy, used only to test whether stopping on
a successful prefix would give enough information for that policy. -/
def prioritizeErrors (raw : Alternatives A E) : Alternatives A E :=
  SuccessPriorityRel.select Outcome.isValue raw

theorem a_late_error_changes_error_priority (seen : Alternatives A E) (error : E)
    (clean : ∀ item ∈ seen, item.isValue = true) :
    prioritizeErrors seen = seen ∧ prioritizeErrors (seen ++ [.raised error]) = [.raised error] := by
  constructor
  · exact (SuccessPriorityRel.selects Outcome.isValue seen).functional (.allErrors clean)
  · have noErrors : seen.filter (fun item => !item.isValue) = [] :=
      List.filter_eq_nil_iff.mpr fun item member => by simp [clean item member]
    have errorFound : (seen ++ [(Outcome.raised error : Outcome A E)]).any (fun item => !item.isValue) = true := by
      simp [Outcome.isValue]
    unfold prioritizeErrors SuccessPriorityRel.select
    rw [if_pos errorFound, List.filter_append, noErrors, List.nil_append]
    rfl

/-- No procedure which sees only the completed prefix of values can
certify error-priority publication of all its possible extensions. This
does not prohibit early failure after actually observing an error. -/
theorem a_clean_successful_prefix_cannot_decide_error_priority (seen : Alternatives A E)
    (error : E) (clean : ∀ item ∈ seen, item.isValue = true) :
    ¬ ∃ output : Alternatives A E, ∀ suffix, output = prioritizeErrors (seen ++ suffix) := by
  rintro ⟨output, exactFor⟩
  obtain ⟨base, withError⟩ := a_late_error_changes_error_priority seen error clean
  have short : output = seen := by simpa [base] using exactFor []
  have long : output = [.raised error] := (exactFor [.raised error]).trans withError
  have member : Outcome.raised error ∈ seen := by rw [← short, long]; simp
  exact Bool.false_ne_true (clean _ member)

namespace Examples

def divideFive (input : Nat) : Alternatives Nat String :=
  if input = 0 then [.raised "DivisionByZero"] else [.value (5 / input)]

theorem required_zero_is_an_error_even_under_selection :
    (publish (mapAll divideFive [1, 0, 5])).take 2 = [.raised "DivisionByZero"] := by decide +kernel

theorem all_required_values_keep_positions :
    mapAll divideFive [1, 5, 1] = [.value [5, 1, 5]] := by decide +kernel

theorem optional_zero_does_not_veto_other_numbers :
    (publish (depend [.value 1, .value 0, .value 5] divideFive)).take 2 = [.value 5, .value 1] := by
  decide +kernel

end Examples

end Mettapedia.Machines.ErrorBoundaryContracts.BranchOutcomes
