module

public import Mettapedia.GSLT.Dynamics.ConjunctiveBindingJoin

/-! A bounded depth-first reader of a captured conjunction. A frame keeps the
bindings established by the earlier factors and the remaining occurrences of
the current factor. A suspended reader preserves the ordered witness stream. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.ConjunctiveJoinCursor

open ConjunctiveRegionProvenance GenericJoinRegions ConjunctiveRowMatching

variable {n : Nat} {Value Id : Type} [DecidableEq Value]

structure Frame (n : Nat) (Value Id : Type) where
  before : Environment n Value
  factors : List (Factor (Fin n) Value Id)
  reversePremises : List Id

abbrev Answer (n : Nat) (Value Id : Type) := Environment n Value × List Id
abbrev Frontier (n : Nat) (Value Id : Type) := List (Frame n Value Id)

def Frame.answers (frame : Frame n Value Id) : List (Answer n Value Id) :=
  (ConjunctiveBindingJoin.run frame.before frame.factors).map fun (after, premises) =>
    (after, frame.reversePremises.reverse ++ premises)

def answers (frontier : Frontier n Value Id) : List (Answer n Value Id) :=
  frontier.flatMap Frame.answers

def begin (before : Environment n Value) (factors : List (Factor (Fin n) Value Id)) :
    Frontier n Value Id :=
  [⟨before, factors, []⟩]

theorem begin_answers (before : Environment n Value) (factors : List (Factor (Fin n) Value Id)) :
    answers (begin before factors) = ConjunctiveBindingJoin.run before factors := by
  simp [answers, begin, Frame.answers]

/-- Consume one candidate or finish one exhausted scan. A last-factor
success delivers its witness in the same step. -/
def step : Frontier n Value Id → Option (Option (Answer n Value Id) × Frontier n Value Id)
  | [] => none
  | ⟨before, [], reversePremises⟩ :: rest => some (some (before, reversePremises.reverse), rest)
  | ⟨before, factor :: factors, reversePremises⟩ :: rest =>
    match factor.rows with
    | [] => some (none, rest)
    | row :: remaining =>
      let siblings := ⟨before, { factor with rows := remaining } :: factors, reversePremises⟩ :: rest
      match bindFactor before factor row with
      | none => some (none, siblings)
      | some after =>
        let premises := row.1 :: reversePremises
        match factors with
        | [] => some (some (after, premises.reverse), siblings)
        | next :: later => some (none, ⟨after, next :: later, premises⟩ :: siblings)

theorem step_none_iff (frontier : Frontier n Value Id) :
    step frontier = none ↔ frontier = [] := by
  cases frontier with
  | nil => simp [step]
  | cons frame rest =>
    obtain ⟨before, factors, premises⟩ := frame
    cases factors with
    | nil => simp [step]
    | cons factor tail =>
      obtain ⟨arity, pattern, rows⟩ := factor
      cases rows with
      | nil => simp [step]
      | cons row more =>
        cases matched : bindFactor before ⟨arity, pattern, row :: more⟩ row <;>
          cases tail <;> simp [step, matched]

theorem step_answers {frontier next : Frontier n Value Id} {found : Option (Answer n Value Id)}
    (ran : step frontier = some (found, next)) :
    answers frontier = found.toList ++ answers next := by
  cases frontier with
  | nil => simp [step] at ran
  | cons frame rest =>
    obtain ⟨before, factors, premises⟩ := frame
    cases factors with
    | nil =>
      cases ran
      simp [answers, Frame.answers, ConjunctiveBindingJoin.run]
    | cons factor tail =>
      obtain ⟨arity, pattern, rows⟩ := factor
      cases rows with
      | nil =>
        cases ran
        simp [answers, Frame.answers, ConjunctiveBindingJoin.run]
      | cons row more =>
        cases matched : bindFactor before ⟨arity, pattern, row :: more⟩ row <;>
          cases tail <;>
          simp only [step, matched, Option.some.injEq, Prod.mk.injEq] at ran <;>
          obtain ⟨rfl, rfl⟩ := ran <;>
          change bindValues before (List.ofFn pattern) (List.ofFn row.2) = _ at matched <;>
          simp [answers, Frame.answers, ConjunctiveBindingJoin.run, bindFactor, matched,
            List.map_append, List.append_assoc]

def advance : Nat → Frontier n Value Id → List (Answer n Value Id) × Frontier n Value Id
  | 0, frontier => ([], frontier)
  | fuel + 1, frontier =>
    match step frontier with
    | none => ([], frontier)
    | some (found, next) =>
      let (delivered, final) := advance fuel next
      (found.toList ++ delivered, final)

theorem advance_answers (fuel : Nat) (frontier : Frontier n Value Id) :
    answers frontier = (advance fuel frontier).1 ++ answers (advance fuel frontier).2 := by
  induction fuel generalizing frontier with
  | zero => simp [advance]
  | succ fuel ih =>
    cases taken : step frontier with
    | none => simp [advance, taken]
    | some transition =>
      obtain ⟨found, next⟩ := transition
      simp only [advance, taken, List.append_assoc]
      rw [← ih next]
      exact step_answers taken

theorem advance_add (first second : Nat) (frontier : Frontier n Value Id) :
    advance (first + second) frontier =
      let (produced, pending) := advance first frontier
      let (more, final) := advance second pending
      (produced ++ more, final) := by
  induction first generalizing frontier with
  | zero => simp [advance]
  | succ first ih =>
    rw [Nat.succ_add]
    cases taken : step frontier with
    | none =>
      have empty := (step_none_iff frontier).mp taken
      subst frontier
      cases second <;> simp [advance, step]
    | some transition =>
      obtain ⟨found, next⟩ := transition
      simp [advance, taken, ih next, List.append_assoc]

/-- Count every candidate and every end-of-scan step in the largest possible
depth-first traversal of the supplied factors. Failed matches can skip work. -/
def workBound : List (Factor (Fin n) Value Id) → Nat
  | [] => 1
  | factor :: rest => (workBound rest + 1) * factor.rows.length + 1

def work (frontier : Frontier n Value Id) : Nat :=
  (frontier.map fun frame => workBound frame.factors).sum

theorem step_work {frontier next : Frontier n Value Id} {found : Option (Answer n Value Id)}
    (ran : step frontier = some (found, next)) : work next < work frontier := by
  cases frontier with
  | nil => simp [step] at ran
  | cons frame rest =>
    obtain ⟨before, factors, premises⟩ := frame
    cases factors with
    | nil =>
      cases ran
      simp [work, workBound]
    | cons factor tail =>
      obtain ⟨arity, pattern, rows⟩ := factor
      cases rows with
      | nil =>
        cases ran
        simp [work, workBound]
      | cons row more =>
        cases matched : bindFactor before ⟨arity, pattern, row :: more⟩ row <;>
          cases tail <;>
          simp only [step, matched, Option.some.injEq, Prod.mk.injEq] at ran <;>
          obtain ⟨rfl, rfl⟩ := ran <;>
          simp only [work, workBound, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ] <;>
          omega

theorem advance_done (fuel : Nat) (frontier : Frontier n Value Id) (enough : work frontier ≤ fuel) :
    (advance fuel frontier).2 = [] := by
  induction fuel generalizing frontier with
  | zero =>
    cases taken : step frontier with
    | none => simpa [advance] using (step_none_iff frontier).mp taken
    | some transition =>
      obtain ⟨found, next⟩ := transition
      have smaller := step_work taken
      omega
  | succ fuel ih =>
    cases taken : step frontier with
    | none => simpa [advance, taken] using (step_none_iff frontier).mp taken
    | some transition =>
      obtain ⟨found, next⟩ := transition
      have smaller := step_work taken
      simpa [advance, taken] using ih next (by omega)

theorem finish (frontier : Frontier n Value Id) :
    advance (work frontier) frontier = (answers frontier, []) := by
  have drained := advance_done (work frontier) frontier (Nat.le_refl _)
  apply Prod.ext
  · simpa [drained, answers] using (advance_answers (work frontier) frontier).symm
  · exact drained

def mentionsName (name : Fin n) : Cell (Fin n) Value → Bool
  | .constant _ => false
  | .variable target => decide (name = target)

private theorem bind_cell_domain {before after : Environment n Value}
    {cell : Cell (Fin n) Value} {value : Value} (bound : bindCell before cell value = some after)
    (name : Fin n) : (after name).isSome = ((before name).isSome || mentionsName name cell) := by
  cases cell with
  | constant expected =>
    simp only [bindCell] at bound
    split at bound
    · cases bound; simp [mentionsName]
    · cases bound
  | «variable» target =>
    cases previous : before target with
    | none =>
      simp only [bindCell, previous] at bound
      cases bound
      by_cases same : name = target
      · subst name; simp [mentionsName]
      · simp [mentionsName, same]
    | some seen =>
      simp only [bindCell, previous] at bound
      split at bound
      · cases bound
        by_cases same : name = target
        · subst name; simp [mentionsName, previous]
        · simp [mentionsName, same]
      · cases bound

/-- Every successful match has the same bound-name domain after each
prefix of its written cells. Inserting a name on its first appearance can
therefore assign the same projection slot on every successful branch. -/
theorem bind_values_domain {before after : Environment n Value}
    {cells : List (Cell (Fin n) Value)} {values : List Value}
    (bound : bindValues before cells values = some after) (name : Fin n) :
    (after name).isSome = ((before name).isSome || cells.any (mentionsName name)) := by
  induction cells generalizing before values with
  | nil =>
    cases values <;> cases bound
    simp
  | cons cell cells ih =>
    cases values with
    | nil => cases bound
    | cons value values =>
      obtain ⟨mid, first, rest⟩ := Option.bind_eq_some_iff.mp bound
      rw [ih rest, bind_cell_domain first, List.any_cons, Bool.or_assoc]

namespace Controls

open ConjunctiveBindingJoin.Controls

def twoReads : List (Factor (Fin 1) Nat Nat) := [duplicate, duplicate]

example : ((advance 1 (begin (fun _ => none) twoReads)).1).map Prod.snd = [] := by
  decide +kernel

example :
    let (delivered, pending) := advance 3 (begin (fun _ => none) twoReads)
    (delivered ++ (advance 20 pending).1).map Prod.snd = [[10, 10], [10, 11], [11, 10], [11, 11]] := by
  decide +kernel

example : ((advance 20 (begin (fun _ => some 8) twoReads)).1).map Prod.snd = [] := by
  decide +kernel

end Controls

end Mettapedia.GSLT.Dynamics.ConjunctiveJoinCursor
