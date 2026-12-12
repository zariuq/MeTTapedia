module

public import Mettapedia.Machines.StoreAndDemand.FirstAnswer
public import Mettapedia.Machines.HEProducerCompletion

/-!
# First-answer demand with provisional error values

Use the ordinary first-answer cursor. An error-valued offer is progress,
carrying the actual reached producer state and, at most, the earliest
error. Only exhaustion makes that error a result. A raised fault and an
interruption are terminal replies of their own.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.StoreAndDemand.PreferredFirstAnswer

open Mettapedia.Machines.Cursor
open FirstAnswer

variable {Value Fault State : Type}

def step (next : State → Reply Value Fault × State) (isError : Value → Bool)
    (cursor : State × Option Value) : Reply Value Fault × (State × Option Value) :=
  let (reply, reached) := next cursor.1
  match reply with
  | .progress => (.progress, reached, cursor.2)
  | .answer value =>
    if isError value then (.progress, reached, cursor.2.or (some value))
    else (.answer value, reached, none)
  | .exhausted =>
    match cursor.2 with
    | none => (.exhausted, reached, none)
    | some saved => (.answer saved, reached, none)
  | .raised why => (.raised why, reached, none)
  | .interrupted => (.interrupted, reached, none)

/-- The actual requests before the preferred answer. Progress and
error-valued offers can both change the source state. -/
inductive Prefix (next : State → Reply Value Fault × State) (isError : Value → Bool) :
    State → Nat → List Value → State → Prop where
  | nil (s : State) : Prefix next isError s 0 [] s
  | waited {s t u : State} {n : Nat} {errors : List Value}
      (seen : next s = (.progress, t)) (tail : Prefix next isError t n errors u) :
      Prefix next isError s (n + 1) errors u
  | error {s t u : State} {n : Nat} {v : Value} {errors : List Value}
      (seen : next s = (.answer v, t)) (failed : isError v = true)
      (tail : Prefix next isError t n errors u) :
      Prefix next isError s (n + 1) (v :: errors) u

variable {next : State → Reply Value Fault × State} {isError : Value → Bool}

theorem Prefix.errors {s t : State} {n : Nat} {rows : List Value}
    (ran : Prefix next isError s n rows t) : ∀ v ∈ rows, isError v = true := by
  induction ran with
  | nil => intro _ h; cases h
  | waited _ _ ih => exact ih
  | error _ failed _ ih =>
    intro v h
    rcases List.mem_cons.mp h with rfl | other
    · exact failed
    · exact ih v other

theorem Prefix.lift {s t : State} {n : Nat} {errors : List Value}
    (ran : Prefix next isError s n errors t) (saved : Option Value) :
    Progress (step next isError) (s, saved) n (t, saved.or errors.head?) := by
  induction ran generalizing saved with
  | nil s => cases saved <;> exact .nil _
  | waited seen _ ih => exact .step (by simp [step, seen]) (ih saved)
  | @error s r t n v tail seen failed _ ih =>
    have first : step next isError (s, saved) = (.progress, r, saved.or (some v)) := by
      simp [step, seen, failed]
    have run := ih (saved.or (some v))
    exact .step first (by cases saved <;> exact run)

private theorem raw_progress {s t : State × Option Value}
    (observed : step next isError s = (.progress, t)) :
    (next s.1 = (.progress, t.1) ∧ t.2 = s.2) ∨
      ∃ v, next s.1 = (.answer v, t.1) ∧ isError v = true ∧ t.2 = s.2.or (some v) := by
  rcases s with ⟨before,saved⟩
  rcases raw : next before with ⟨reply,reached⟩
  cases reply with
  | progress =>
    left
    have same : (reached,saved) = t := by simpa [step,raw] using observed
    subst t
    exact ⟨rfl,rfl⟩
  | answer v =>
    cases failed : isError v with
    | false => simp [step,raw,failed] at observed
    | true =>
      right
      have same : (reached,saved.or (some v)) = t := by simpa [step,raw,failed] using observed
      subst t
      exact ⟨v,rfl,failed,rfl⟩
  | exhausted => cases saved <;> simp [step,raw] at observed
  | raised _ | interrupted => simp [step,raw] at observed

theorem prefix_from_progress {s t : State × Option Value} {n : Nat}
    (ran : Progress (step next isError) s n t) :
    ∃ rows, Prefix next isError s.1 n rows t.1 ∧ t.2 = s.2.or rows.head? := by
  induction ran with
  | nil state => exact ⟨[], .nil _, by cases state.2 <;> rfl⟩
  | @step before middle after count observed _ ih =>
    obtain ⟨rows,rest,saved⟩ := ih
    rcases raw_progress observed with ⟨finished,kept⟩ | ⟨v,seen,failed,kept⟩
    · exact ⟨rows, .waited finished rest, saved.trans (congrArg (·.or rows.head?) kept)⟩
    · refine ⟨v::rows, .error seen failed rest, ?_⟩
      rw [saved,kept]
      cases before.2 <;> rfl

private theorem raw_answer {s t : State × Option Value} {v : Value}
    (observed : step next isError s = (.answer v, t)) :
    (next s.1 = (.answer v, t.1) ∧ isError v = false) ∨
      (next s.1 = (.exhausted, t.1) ∧ s.2 = some v) := by
  rcases s with ⟨before,saved⟩
  rcases t with ⟨after,pending⟩
  rcases raw : next before with ⟨reply,reached⟩
  cases reply with
  | answer offered =>
    cases failed : isError offered with
    | true => simp [step,raw,failed] at observed
    | false =>
      simp [step,raw,failed] at observed
      obtain ⟨rfl,rfl,_⟩ := observed
      exact .inl ⟨rfl,failed⟩
  | exhausted =>
    cases saved with
    | none => simp [step,raw] at observed
    | some fallback =>
      simp [step,raw] at observed
      obtain ⟨rfl,rfl,_⟩ := observed
      exact .inr ⟨rfl,rfl⟩
  | progress | raised _ | interrupted => simp [step,raw] at observed

/-- Conversely, a successful cursor result requires an actual first
successful request after a prefix of progress and error-valued offers. -/
theorem observed_success_has_prefix {s after : State} {v : Value} {fuel spent : Nat}
    (observed : advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) fuel
      (start (step next isError) (s, none)) =
      (spent, .done ⟨(), .answer v, (after, none)⟩)) (success : isError v = false) :
    ∃ ready n errors, Prefix next isError s n errors ready ∧
      next ready = (.answer v, after) ∧ spent = n + 1 := by
  obtain ⟨ready,n,past,entered,cost⟩ := progress_of_answer _ fuel observed
  obtain ⟨rows,whole,saved⟩ := prefix_from_progress past
  rcases raw_answer entered with ⟨hit,_⟩ | ⟨_,fallback⟩
  · exact ⟨ready.1,n,rows,whole,hit,cost⟩
  · rw [saved] at fallback
    cases rows with
    | nil => cases fallback
    | cons first rest =>
      have eq : first = v := Option.some.inj fallback
      have failed := whole.errors first (.head _)
      rw [eq,success] at failed
      cases failed

theorem observed_error_requires_exhaustion {s after : State} {v : Value} {fuel spent : Nat}
    (observed : advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) fuel
      (start (step next isError) (s, none)) =
      (spent, .done ⟨(), .answer v, (after, none)⟩)) (failed : isError v = true) :
    ∃ ready n errors, Prefix next isError s n (v::errors) ready ∧
      next ready = (.exhausted, after) ∧ spent = n + 1 := by
  obtain ⟨ready,n,past,entered,cost⟩ := progress_of_answer _ fuel observed
  obtain ⟨rows,whole,saved⟩ := prefix_from_progress past
  rcases raw_answer entered with ⟨_,success⟩ | ⟨ended,fallback⟩
  · rw [failed] at success
    cases success
  · rw [saved] at fallback
    cases rows with
    | nil => cases fallback
    | cons first rest =>
      have eq : first = v := Option.some.inj fallback
      subst first
      exact ⟨ready.1,n,rest,whole,ended,cost⟩

theorem after_prefix_success {s ready after : State} {n : Nat} {rows : List Value} {v : Value}
    (ran : Prefix next isError s n rows ready) (seen : next ready = (.answer v, after))
    (success : isError v = false) :
    advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) (n + 2)
      (start (step next isError) (s, none)) =
      (n + 1, .done ⟨(), .answer v, (after, none)⟩) := by
  apply first_after_progress _ (ran.lift none)
  simp [step,seen,success]

theorem after_prefix_exhaustion {s ready after : State} {n : Nat} {first : Value} {rest : List Value}
    (ran : Prefix next isError s n (first::rest) ready) (seen : next ready = (.exhausted, after)) :
    advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) (n + 2)
      (start (step next isError) (s, none)) =
      (n + 1, .done ⟨(), .answer first, (after, none)⟩) := by
  apply first_after_progress _ (ran.lift none)
  simp [step,seen]

private theorem all_observed_errors {s ready : State} {n : Nat} {rows : List Value}
    (ran : Prefix next isError s n rows ready) :
    rows.any (fun row => !isError row) = false := by
  cases found : rows.any (fun row => !isError row) with
  | false => rfl
  | true =>
    obtain ⟨v,h,no⟩ := List.any_eq_true.mp found
    simp [ran.errors v h] at no

/-- The answer witnessed at the cut agrees with the independent completion
oracle for every possible extension. The proof does not run that suffix. -/
theorem completed_extension_head {s ready : State} {n : Nat} {rows : List Value} {v : Value}
    (ran : Prefix next isError s n rows ready) (success : isError v = false) (later : List Value) :
    (HEProducerCompletion.reference isError true (rows ++ v :: later)).head? = some v := by
  have picked : (rows ++ v :: later).any (fun row => !isError row) = true :=
    List.any_eq_true.mpr ⟨v, List.mem_append_right _ (.head _), by simp [success]⟩
  have skip := (HEProducerCompletion.no_success_filters isError rows (all_observed_errors ran)).1
  simp only [HEProducerCompletion.reference,picked,Bool.and_true,ite_true,List.filter_append,skip,
    List.nil_append,List.filter_cons,success,Bool.not_false,List.head?_cons]

theorem all_error_word_is_unchanged {s ready : State} {n : Nat} {rows : List Value}
    (ran : Prefix next isError s n rows ready) :
    HEProducerCompletion.reference isError true rows = rows := by
  simp [HEProducerCompletion.reference,all_observed_errors ran]

theorem first_error_pauses {s t : State} {v : Value}
    (seen : next s = (.answer v, t)) (failed : isError v = true) :
    advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) 1
      (start (step next isError) (s, none)) =
      (1, .paused (start (step next isError) (t, some v))) := by
  rw [advance_start, show step next isError (s, none) = (.progress, t, some v) by
    simp [step,seen,failed]]
  rfl

theorem interruption_is_not_fallback {s t : State} (saved : Option Value)
    (seen : next s = (.interrupted, t)) :
    advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) 2
      (start (step next isError) (s, saved)) =
      (1, .done ⟨(), .interrupted, (t, none)⟩) :=
  FirstAnswer.interruption_is_not_exhaustion _ _ _ (by simp [step,seen])

theorem raised_is_not_fallback {s t : State} {why : Fault} (saved : Option Value)
    (seen : next s = (.raised why, t)) :
    advance (provider (step next isError)) (client Value Fault) (fun _ _ => 1) 2
      (start (step next isError) (s, saved)) =
      (1, .done ⟨(), .raised why, (t, none)⟩) := by
  rw [advance_start, show step next isError (s, saved) = (.raised why, t, none) by simp [step,seen]]
  rfl

namespace Controls

abbrev Sample := Except Nat Nat

def isFailure : Sample → Bool
  | .error _ => true
  | .ok _ => false

def pull : List Sample → Reply Sample Empty × List Sample
  | [] => (.exhausted, [])
  | first :: rest => (.answer first, rest)

theorem two_errors_return_the_first_only_after_exhaustion :
    advance (provider (step pull isFailure)) (client Sample Empty) (fun _ _ => 1) 4
      (start (step pull isFailure) ([.error 17,.error 23],none)) =
      (3, .done ⟨(), .answer (.error 17), ([], none)⟩) := by
  exact after_prefix_exhaustion
    (.error rfl rfl (.error rfl rfl (.nil []))) rfl

end Controls

end Mettapedia.Machines.StoreAndDemand.PreferredFirstAnswer
