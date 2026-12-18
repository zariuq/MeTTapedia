module

public import Mettapedia.OSLF.MeTTaIL.ReferenceStep
public import Mettapedia.OSLF.MeTTaIL.MatchSpec
import Mettapedia.OSLF.MeTTaIL.DeclaredMatching

/-!
# Solving a request and replaying its answer

An unknown first mentioned by a premise can be given before making the
call, or recovered from its recorded result afterwards. These operations
agree on the entire environment, including its order. A proposal may
contain bindings for other variables, but only the missing inputs enter
the call. Recovery cannot replace a binding of the parent.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ScopedInputs

open Mettapedia.OSLF.MeTTaIL Syntax Match MatchSpec ReferenceStep

variable {bs more final : Bindings} {x : String} {v : Pattern}

theorem lookup_iff : bs.lookup x = some v ↔ bs.find? (·.1 == x) = some (x, v) := by
  unfold Bindings.lookup
  constructor
  · intro h
    obtain ⟨⟨y, p⟩, found, rfl⟩ := Option.map_eq_some_iff.mp h
    have first := List.find?_some found
    have name : y = x := beq_iff_eq.mp first
    subst y
    exact found
  · intro h
    rw [h]
    rfl

theorem keep (h : mergeBindings bs more = some final) (found : bs.lookup x = some v) :
    final.lookup x = some v :=
  lookup_iff.mpr (mergeBindings_subsumed_left h (lookup_iff.mp found))

theorem take (h : mergeBindings bs more = some final) (found : more.lookup x = some v) :
    final.lookup x = some v :=
  lookup_iff.mpr (mergeBindings_subsumed_right h (lookup_iff.mp found))

/-- The order and multiplicity of the selected inputs can be read back
after merging, even if a proposal contains unrelated bindings. -/
theorem additions_lookup {names : List String} {proposal extra : Bindings}
    (selected : Inputs.additions names proposal = some extra) (member : x ∈ names) :
    ∃ value, proposal.lookup x = some value ∧ extra.lookup x = some value := by
  induction names generalizing extra with
  | nil => cases member
  | cons n rest ih =>
    simp only [Inputs.additions, List.mapM_cons] at selected
    obtain ⟨_, first, restFound⟩ := Option.bind_eq_some_iff.mp selected
    obtain ⟨p, read, rfl⟩ := Option.map_eq_some_iff.mp first
    obtain ⟨tail, tailFound, eq⟩ := Option.bind_eq_some_iff.mp restFound
    change some ((n, p) :: tail) = some extra at eq
    cases Option.some.inj eq
    by_cases same : n = x
    · subst n
      exact ⟨p, read, by simp [Bindings.lookup]⟩
    · obtain ⟨q, h, h'⟩ := ih tailFound ((List.mem_cons.mp member).resolve_left (Ne.symm same))
      exact ⟨q, h, by simpa [Bindings.lookup, same] using h'⟩

theorem additions_congr {a b : Bindings} (names : List String)
    (same : ∀ n ∈ names, a.lookup n = b.lookup n) :
    Inputs.additions names a = Inputs.additions names b := by
  induction names with
  | nil => rfl
  | cons n rest ih =>
    have head := same n (by simp)
    have tail := ih fun y hy => same y (List.mem_cons_of_mem _ hy)
    unfold Inputs.additions at tail ⊢
    rw [List.mapM_cons, List.mapM_cons, head, tail]

/-- Every solution used to enter a child survives until that child's
output has been matched. Extra variables in the assignment are ignored. -/
theorem recover {proposal known matched : Bindings} {s : Pattern} {inputs : Inputs}
    (entered : inputs.enter? bs s proposal = some known)
    (continued : inputs.combine known matched = some final) :
    inputs.enter? bs s final = some known := by
  cases inputs with
  | literal => exact entered
  | schematic =>
    obtain ⟨extra, selected, merged⟩ := Option.bind_eq_some_iff.mp entered
    apply Option.bind_eq_some_iff.mpr
    refine ⟨extra, ?_, merged⟩
    have same : ∀ name ∈ Inputs.missing bs s, proposal.lookup name = final.lookup name := by
      intro name member
      obtain ⟨value, read, found⟩ := additions_lookup selected member
      have prior := take merged found
      rw [DeclaredInstantiation.lookup_of_mergeBindingsWith_eq_some continued,prior]
      exact read
    rw [← additions_congr _ same, selected]

/-- The witness only needs the result bindings once. Entry can be
chosen independently of the child derivation and output match. -/
theorem solve_iff (inputs : Inputs) (sites : Frame) (bs : Bindings) (depth : Nat)
    (s subject : Pattern) (matched final : Bindings) :
    (∃ proposal known, inputs.enter? bs s proposal = some known ∧
       inputs.send sites known depth s = some subject ∧
       inputs.combine known matched = some final) ↔
    inputs.request? sites bs depth s final = some subject ∧
      inputs.resolve? bs s matched final = some final := by
  have request : inputs.request? sites bs depth s final =
      (inputs.enter? bs s final).bind (fun known => inputs.send sites known depth s) := by
    cases inputs <;> rfl
  have resolve : inputs.resolve? bs s matched final =
      (inputs.enter? bs s final).bind (fun known => inputs.combine known matched) := by
    cases inputs <;> rfl
  rw [request, resolve]
  constructor
  · rintro ⟨_, _, entered, built, continued⟩
    rw [recover entered continued, Option.bind_some]
    exact ⟨built, continued⟩
  · rintro ⟨built, continued⟩
    obtain ⟨known, entered, built⟩ := Option.bind_eq_some_iff.mp built
    rw [entered, Option.bind_some] at continued
    exact ⟨final, known, entered, built, continued⟩

#print axioms recover
#print axioms solve_iff

end Mettapedia.GSLT.Compilation.Correctness.ScopedInputs
