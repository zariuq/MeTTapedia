module

public import Mettapedia.Tools.Formats.GSLT.ClauseSchedule

/-! # Checking a compiled schedule against its authored clauses -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule



structure Checked (source : List Clause) (compiled : List Clause) : Prop where
  labels : (compiled.map (·.label)).Perm (source.map (·.label))
  exact : ∀ body ∈ compiled, Qualified body ∧
    ∃ written ∈ source, body.label = written.label ∧ body.shape = written.shape

def matchBodies (source : List Clause) : (compiled : List Clause) →
    Except String (PLift (∀ body ∈ compiled, Qualified body ∧
      ∃ written ∈ source, body.label = written.label ∧ body.shape = written.shape))
  | [] => pure ⟨by simp⟩
  | body :: rest => do
    let accepted ← qualify body
    match h : source.find? (·.label == body.label) with
    | none => throw "compiled clause has no authored origin"
    | some written => do
      if agreed : body.shape = written.shape then
        let next ← matchBodies source rest
        pure ⟨by
          intro member present
          rcases List.mem_cons.mp present with same | inRest
          · subst member
            have sameLabel := List.find?_some (p := fun item : Clause => item.label == body.label) h
            exact ⟨accepted.down,written,List.mem_of_find?_eq_some h,
              (beq_iff_eq.mp sameLabel).symm,agreed⟩
          · exact next.down member inRest⟩
      else throw s!"{body.label}: compiled operand or premise differs from its authored origin"

structure Verified (paper schedule : String) where
  source : List Clause
  compiled : List Clause
  authored : authoredPlans paper = .ok source
  read : readSchedule schedule = .ok compiled
  checked : Checked source compiled

def compare (source compiled : List Clause) : Except String (PLift (Checked source compiled)) := do
  if labels : (compiled.map (·.label)).Perm (source.map (·.label)) then
    let exact ← matchBodies source compiled
    pure ⟨⟨labels,exact.down⟩⟩
  else throw "compiled schedule omits or repeats an authored clause"

def verify (paper schedule : String) : Except String (Verified paper schedule) := do
  match authored : authoredPlans paper, read : readSchedule schedule with
  | .error reason, _ | _, .error reason => throw reason
  | .ok source,.ok compiled => do
    let checked ← compare source compiled
    pure ⟨source,compiled,authored,read,checked.down⟩

end Mettapedia.GSLT.Compilation.PrivateCalls.Execution.ClauseSchedule
