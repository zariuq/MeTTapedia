module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# First witness in an adaptive depth-first traversal

Expanding a task can read a snapshot. Its returned children are placed before
the saved siblings. Rejecting a path records its diagnostic and continues;
finding a witness returns immediately. An unavailable expansion or exhausted
inspection allowance does not refute a pending path.

The source relation is over the actual expansions. It requires evidence only
through the winning leaf, or through the whole frontier for exhaustion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DepthFirstQuery

open ReadOnlyQuery

variable {Task Diagnostic Witness Key Reply Thread : Type}

inductive Expansion (Task Diagnostic Witness : Type) where
  | children (work : List Task)
  | rejected (reason : Diagnostic)
  | accepted (witness : Witness)
  | unavailable

inductive Decision (Diagnostic Witness : Type) where
  | selected (witness : Witness)
  | exhausted (diagnostics : List Diagnostic)

def Decision.prepend (reason : Diagnostic) : Decision Diagnostic Witness → Decision Diagnostic Witness
  | .selected witness => .selected witness
  | .exhausted later => .exhausted (reason :: later)

inductive Result (Diagnostic Witness : Type) where
  | decided (answer : Decision Diagnostic Witness)
  | paused
  | unavailable

def Result.prepend (reason : Diagnostic) : Result Diagnostic Witness → Result Diagnostic Witness
  | .decided answer => .decided (answer.prepend reason)
  | .paused => .paused
  | .unavailable => .unavailable

abbrev Inspector (Task Diagnostic Witness Key Reply Thread : Type) :=
  Thread → Task → Program Key Reply (Expansion Task Diagnostic Witness × Thread)

def seek (inspect : Inspector Task Diagnostic Witness Key Reply Thread) :
    Nat → Thread → List Task → Program Key Reply (Result Diagnostic Witness × Thread)
  | _, thread, [] => .pure (.decided (.exhausted []), thread)
  | 0, thread, _ :: _ => .pure (.paused, thread)
  | fuel + 1, thread, current :: saved =>
    bind (inspect thread current) fun
      | (.children new, reached) => seek inspect fuel reached (new ++ saved)
      | (.rejected reason, reached) =>
        map (fun (later, final) => (later.prepend reason, final)) (seek inspect fuel reached saved)
      | (.accepted witness, reached) => .pure (.decided (.selected witness), reached)
      | (.unavailable, reached) => .pure (.unavailable, reached)

inductive First (inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread) :
    Thread → List Task → Decision Diagnostic Witness → Thread → Prop where
  | nil {thread} : First inspect thread [] (.exhausted []) thread
  | branch {thread reached final current saved new decision} :
      inspect thread current = (.children new, reached) → First inspect reached (new ++ saved) decision final →
      First inspect thread (current :: saved) decision final
  | reject {thread reached final current saved reason decision} :
      inspect thread current = (.rejected reason, reached) → First inspect reached saved decision final →
      First inspect thread (current :: saved) (decision.prepend reason) final
  | accept {thread reached current saved witness} :
      inspect thread current = (.accepted witness, reached) →
      First inspect thread (current :: saved) (.selected witness) reached

theorem First.unique {inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread}
    {thread final final' : Thread} {work : List Task} {answer answer' : Decision Diagnostic Witness}
    (first : First inspect thread work answer final) (second : First inspect thread work answer' final') :
    answer = answer' ∧ final = final' := by
  induction first generalizing answer' final' with
  | nil => cases second; exact ⟨rfl, rfl⟩
  | branch opens _ ih =>
    cases second with
    | branch also later =>
      have same := opens.symm.trans also
      simp only [Prod.mk.injEq, Expansion.children.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ih later
    | reject fails _ => rw [opens] at fails; cases fails
    | accept accepts => rw [opens] at accepts; cases accepts
  | reject fails _ ih =>
    cases second with
    | branch opens _ => rw [fails] at opens; cases opens
    | reject also later =>
      have same := fails.symm.trans also
      simp only [Prod.mk.injEq, Expansion.rejected.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      obtain ⟨rfl, rfl⟩ := ih later
      exact ⟨rfl, rfl⟩
    | accept accepts => rw [fails] at accepts; cases accepts
  | accept accepts =>
    cases second with
    | branch opens _ => rw [accepts] at opens; cases opens
    | reject fails _ => rw [accepts] at fails; cases fails
    | accept also =>
      have same := accepts.symm.trans also
      simp only [Prod.mk.injEq, Expansion.accepted.injEq] at same
      obtain ⟨rfl, rfl⟩ := same
      exact ⟨rfl, rfl⟩

theorem reflect (store : Key → Reply) (inspect : Inspector Task Diagnostic Witness Key Reply Thread)
    (fuel : Nat) (thread : Thread) (work : List Task) {answer : Decision Diagnostic Witness} {final : Thread}
    (observed : (run store (seek inspect fuel thread work)).answer = (.decided answer, final)) :
    First (fun thread task => (run store (inspect thread task)).answer) thread work answer final := by
  induction fuel generalizing thread work answer final with
  | zero =>
    cases work with
    | nil => cases observed; exact .nil
    | cons current saved => cases observed
  | succ fuel ih =>
    cases work with
    | nil => cases observed; exact .nil
    | cons current saved =>
      simp only [seek, run_bind] at observed
      cases action : (run store (inspect thread current)).answer with
      | mk observedAction reached =>
        cases observedAction with
        | children new =>
          exact .branch action (ih _ _ (by simpa only [action] using observed))
        | accepted witness =>
          simp only [action, run, Prod.mk.injEq, Result.decided.injEq] at observed
          obtain ⟨rfl, rfl⟩ := observed
          exact .accept action
        | rejected reason =>
          simp only [action, run_map] at observed
          cases later : (run store (seek inspect fuel reached saved)).answer with
          | mk result finished =>
            cases result with
            | paused => simp [later, Result.prepend] at observed
            | unavailable => simp [later, Result.prepend] at observed
            | decided rest =>
              simp only [later, Result.prepend, Prod.mk.injEq, Result.decided.injEq] at observed
              obtain ⟨rfl, rfl⟩ := observed
              exact .reject action (ih _ _ later)
        | unavailable => simp [action, run] at observed

theorem realize (store : Key → Reply) (inspect : Inspector Task Diagnostic Witness Key Reply Thread)
    {thread final : Thread} {work : List Task} {answer : Decision Diagnostic Witness}
    (witness : First (fun thread task => (run store (inspect thread task)).answer) thread work answer final) :
    ∃ fuel, (run store (seek inspect fuel thread work)).answer = (.decided answer, final) := by
  induction witness with
  | nil => exact ⟨0, rfl⟩
  | branch expands _ later =>
    obtain ⟨fuel, later⟩ := later
    exact ⟨fuel + 1, by simp only [seek, run_bind, expands, later]⟩
  | reject fails _ later =>
    obtain ⟨fuel, later⟩ := later
    exact ⟨fuel + 1, by simp only [seek, run_bind, fails, run_map, later, Result.prepend]⟩
  | accept accepted => exact ⟨1, by simp only [seek, run_bind, accepted, run]⟩

theorem accepts_without_saved_reads (store : Key → Reply)
    (inspect : Inspector Task Diagnostic Witness Key Reply Thread) (fuel : Nat) (thread reached : Thread)
    (current : Task) (saved : List Task) (witness : Witness)
    (accepted : (run store (inspect thread current)).answer = (.accepted witness, reached)) :
    run store (seek inspect (fuel + 1) thread (current :: saved)) =
      ⟨(.decided (.selected witness), reached), (run store (inspect thread current)).reads⟩ := by
  simp only [seek, run_bind, accepted, run, List.append_nil]

private theorem prepend_selected (result : Result Diagnostic Witness) (reason : Diagnostic)
    (witness : Witness) (equal : result.prepend reason = .decided (.selected witness)) :
    result = .decided (.selected witness) := by
  cases result with
  | paused | unavailable => cases equal
  | decided answer =>
    cases answer with
    | exhausted _ => cases equal
    | selected _ => exact equal

/-- A finite successful prefix does not sample any later saved task. Both
the inspection certificate and the reached thread are independent of that
pending work, even if some earlier child paths failed. -/
theorem selected_ignores_saved_suffix (store : Key → Reply)
    (inspect : Inspector Task Diagnostic Witness Key Reply Thread)
    (fuel : Nat) (thread : Thread) (work saved : List Task) (witness : Witness)
    (selected : (run store (seek inspect fuel thread work)).answer.1 = .decided (.selected witness)) :
    run store (seek inspect fuel thread (work ++ saved)) = run store (seek inspect fuel thread work) := by
  induction fuel generalizing thread work with
  | zero => cases work <;> cases selected
  | succ fuel ih =>
    cases work with
    | nil => cases selected
    | cons current rest =>
      simp only [List.cons_append, seek, run_bind] at selected ⊢
      cases event : (run store (inspect thread current)).answer with
      | mk action reached =>
        cases action with
        | accepted _ => rfl
        | unavailable => simp [event, run] at selected
        | children new =>
          simp only [event] at selected ⊢
          rw [← List.append_assoc, ih _ _ selected]
        | rejected reason =>
          simp only [event, run_map] at selected ⊢
          rw [ih _ _ (prepend_selected _ reason witness selected)]

/-- The complete ordered route, useful when an independent finite
enumeration exists. It is not a premise of the prefix theorem. -/
inductive Complete (inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread) :
    Thread → List Task → List (Diagnostic ⊕ Witness) → Thread → Prop where
  | nil {thread} : Complete inspect thread [] [] thread
  | branch {thread reached final current saved new answers} :
      inspect thread current = (.children new, reached) → Complete inspect reached (new ++ saved) answers final →
      Complete inspect thread (current :: saved) answers final
  | reject {thread reached final current saved reason later} :
      inspect thread current = (.rejected reason, reached) → Complete inspect reached saved later final →
      Complete inspect thread (current :: saved) (.inl reason :: later) final
  | accept {thread reached final current saved witness later} :
      inspect thread current = (.accepted witness, reached) → Complete inspect reached saved later final →
      Complete inspect thread (current :: saved) (.inr witness :: later) final

theorem Complete.append {inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread}
    {thread middle final : Thread} {first second : List Task} {before after : List (Diagnostic ⊕ Witness)}
    (completed : Complete inspect thread first before middle)
    (later : Complete inspect middle second after final) :
    Complete inspect thread (first ++ second) (before ++ after) final := by
  induction completed with
  | nil => exact later
  | @branch start reached finish current saved new answers opens _ ih =>
    apply Complete.branch (new := new) opens
    change Complete inspect reached (new ++ (saved ++ second)) (answers ++ after) _
    rw [← List.append_assoc]
    exact ih later
  | reject fails _ ih => exact .reject fails (ih later)
  | accept found _ ih => exact .accept found (ih later)

def firstDecision : List (Diagnostic ⊕ Witness) → Decision Diagnostic Witness
  | [] => .exhausted []
  | .inl reason :: saved => (firstDecision saved).prepend reason
  | .inr witness :: _ => .selected witness

theorem Complete.first {inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread} {thread final work answers}
    (closed : Complete inspect thread work answers final) :
    ∃ reached, First inspect thread work (firstDecision answers) reached := by
  induction closed with
  | nil => exact ⟨_, .nil⟩
  | branch opens _ later => obtain ⟨reached, later⟩ := later; exact ⟨reached, .branch opens later⟩
  | reject fails _ later => obtain ⟨reached, later⟩ := later; exact ⟨reached, .reject fails later⟩
  | accept accepted _ _ => exact ⟨_, .accept accepted⟩

/-- Extending a prefix with already certified sibling work never makes
that sibling a premise for success in the prefix. -/
theorem Complete.selectBefore {inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread}
    {thread final : Thread} {work : List Task} {answers : List (Diagnostic ⊕ Witness)}
    (closed : Complete inspect thread work answers final) (saved : List Task) (witness : Witness)
    (chosen : firstDecision answers = .selected witness) :
    ∃ reached, First inspect thread (work ++ saved) (.selected witness) reached := by
  induction closed with
  | nil => cases chosen
  | @branch start next finish current old new answers opens _ ih =>
    obtain ⟨reached, found⟩ := ih chosen
    refine ⟨reached, First.branch (new := new) opens ?_⟩
    change First inspect next (new ++ (old ++ saved)) (.selected witness) reached
    rw [← List.append_assoc]
    exact found
  | @reject start next finish current old reason later fails _ ih =>
    cases decision : firstDecision later with
    | exhausted _ => simp [firstDecision, decision, Decision.prepend] at chosen
    | selected win =>
      have same : win = witness := by simpa [firstDecision, decision, Decision.prepend] using chosen
      subst win
      obtain ⟨reached, found⟩ := ih decision
      exact ⟨reached, .reject fails found⟩
  | accept accepted _ _ =>
    simp only [firstDecision, Decision.selected.injEq] at chosen
    subst witness
    exact ⟨_, .accept accepted⟩

def addFailures (reasons : List Diagnostic) (result : Decision Diagnostic Witness) : Decision Diagnostic Witness :=
  match result with
  | .selected witness => .selected witness
  | .exhausted later => .exhausted (reasons ++ later)

theorem Complete.resumeAfterFailures {inspect : Thread → Task → Expansion Task Diagnostic Witness × Thread}
    {thread middle final : Thread} {first saved : List Task} {answers : List (Diagnostic ⊕ Witness)}
    (closed : Complete inspect thread first answers middle) (reasons : List Diagnostic)
    (failed : answers = reasons.map Sum.inl) {decision : Decision Diagnostic Witness}
    (later : First inspect middle saved decision final) :
    First inspect thread (first ++ saved) (addFailures reasons decision) final := by
  induction closed generalizing reasons with
  | nil =>
    cases reasons with
    | nil => cases decision <;> exact later
    | cons reason rest => simp at failed
  | @branch start next finish current old new answers opens _ ih =>
    apply First.branch (new := new) opens
    change First inspect next (new ++ (old ++ saved)) (addFailures reasons decision) final
    rw [← List.append_assoc]
    exact ih reasons failed later
  | reject rejects _ ih =>
    cases reasons with
    | nil => simp at failed
    | cons first rest =>
      simp only [List.map_cons, List.cons.injEq, Sum.inl.injEq] at failed
      obtain ⟨rfl, remainder⟩ := failed
      have suffix := ih rest remainder later
      cases decision <;> exact .reject rejects suffix
  | accept _ _ _ =>
    cases reasons <;> simp at failed

theorem finite_prefix_exact (store : Key → Reply) (inspect : Inspector Task Diagnostic Witness Key Reply Thread)
    (thread final : Thread) (work : List Task) (answer : Decision Diagnostic Witness) :
    (∃ fuel, (run store (seek inspect fuel thread work)).answer = (.decided answer, final)) ↔
      First (fun thread task => (run store (inspect thread task)).answer) thread work answer final :=
  ⟨fun ⟨fuel, observed⟩ => reflect store inspect fuel thread work observed, realize store inspect⟩

#print axioms finite_prefix_exact
#print axioms First.unique
#print axioms accepts_without_saved_reads
#print axioms selected_ignores_saved_suffix
#print axioms Complete.first
#print axioms Complete.selectBefore
#print axioms Complete.resumeAfterFailures

end Mettapedia.Machines.DepthFirstQuery
