module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.SearchesThatAsk

/-!
# What has been shown need not be kept

The rules of a search may depend on all that the search has shown (`List α → Rules B α ε`). This is how
something outlasts the end of a branch: a clause that was added, the value of a global variable, the
answers that a collection has got. A machine does not keep such a history. It gives out what somebody is
to see, and of the rest it keeps what the rules will ask for: the clauses that are in force, a value, a
number.

**This is right whenever what the rules read of the history is a left fold of it.** Then each new thing
that is shown changes what is kept, and nothing else is needed (`Digest`).

## What is proved

* `digested_next`: the search that keeps the digest makes the same steps, one for one.
* **`digested_goes_on`**: so it goes on for the search with the whole history. Who sees what goes out sees
  the same in the same order and number, the same end and the same error, in the same number of steps.
* `digested_goes_on_while`: it is enough that the branches that occur read no more than what is kept, if
  every step keeps the fact from which this follows.

## What is assumed

Only that the rules read the history through the fold (`ReadsKept`). What goes out (`Digest.look`) may
be less than what is shown: things that only the rules want to know need not be seen by anybody.

Branches may ask whether anything waits (`SearchesThatAsk`). A question does not depend on what has been
shown, and shows nothing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

open Mettapedia.Machines.CreditSimulation

section Digests

variable {B : Type → Type} [Scoped B] {α ω H ε T S : Type}

/-- **How the past is kept.** `look`: what somebody outside sees of a thing that is shown, if anything.
`start`, `add`: what is kept of the past for the rules. -/
structure Digest (α ω H : Type) where
  look : α → Option ω
  start : H
  add : H → α → H

/-- What is kept after `found` has been shown. -/
def Digest.of (d : Digest α ω H) (found : List α) : H := found.foldl d.add d.start

/-- A search in progress that does not have its history: what has gone out, what is kept for the rules,
the branches that wait, and the error that stopped it. -/
structure Digested (T α β ω H ε : Type) where
  out : List ω
  kept : H
  pending : List (T × (α ⊕ β))
  raised : Option ε

/-- What a search with its whole history is, seen as one without. -/
def Digest.read (d : Digest α ω H) (x : Progress T α (B S) ε) : Digested T α (B S) ω H ε :=
  ⟨x.found.filterMap d.look, d.of x.found, x.pending, x.raised⟩

variable (N : Naming T S) (asks : Questions B)

/-- One move depends on the history only through the rules, and adds to it at the end. -/
theorem step_from (rules : List α → Rules B α ε) (found : List α)
    (pending : List (T × (α ⊕ B S))) (raised : Option ε) :
    step N rules ⟨found, pending, raised⟩ =
      ⟨found ++ (step N (fun _ => rules found) ⟨[], pending, raised⟩).found,
        (step N (fun _ => rules found) ⟨[], pending, raised⟩).pending,
        (step N (fun _ => rules found) ⟨[], pending, raised⟩).raised⟩ := by
  rcases pending with _ | ⟨⟨t, a | b⟩, rest⟩
  · simp [step]
  · simp [step]
  · simp only [step]
    cases rules found S b <;> simp [Naming.act]

/-- So does one step of a search that asks. -/
theorem askingStep_from (rules : List α → Rules B α ε) (found : List α)
    (pending : List (T × (α ⊕ B S))) (raised : Option ε) :
    askingStep N asks rules ⟨found, pending, raised⟩ =
      ⟨found ++ (askingStep N asks (fun _ => rules found) ⟨[], pending, raised⟩).found,
        (askingStep N asks (fun _ => rules found) ⟨[], pending, raised⟩).pending,
        (askingStep N asks (fun _ => rules found) ⟨[], pending, raised⟩).raised⟩ := by
  have moved := step_from N rules found pending raised
  rcases pending with _ | ⟨⟨t, a | b⟩, rest⟩
  · exact moved
  · exact moved
  · cases asked : asks.ask S b with
    | none =>
        simp only [askingStep, asked]
        exact moved
    | some q =>
        obtain ⟨s, yes, no⟩ := q
        simp only [askingStep, asked, List.append_nil]

/-- **The search that keeps the digest.** A step is a step of the search from no history at all, with the
rules for what is kept. What it shows goes out, and changes what is kept. -/
def digestedMachine (d : Digest α ω H) (rules : H → Rules B α ε) :
    Machine (Digested T α (B S) ω H ε) (List ω × Option ε) where
  next x :=
    match x.pending with
    | [] => none
    | _ :: _ =>
        let y := askingStep N asks (fun _ => rules x.kept) ⟨[], x.pending, x.raised⟩
        some ⟨x.out ++ y.found.filterMap d.look, y.found.foldl d.add x.kept, y.pending, y.raised⟩
  seen x := (x.out, x.raised)

/-- What somebody outside sees of a search with its whole history. -/
abbrev Digest.sees (d : Digest α ω H) (shown : List α × Option ε) : List ω × Option ε :=
  (shown.1.filterMap d.look, shown.2)

variable {N asks} {d : Digest α ω H} {rules : List α → Rules B α ε} {short : H → Rules B α ε}

variable (d rules short) in
/-- **The next branch reads of the history only what is kept**: its move is that of the rules for the
digest. -/
def ReadsKept (x : Progress T α (B S) ε) : Prop :=
  ∀ t b rest, x.pending = (t, .inr b) :: rest →
    rules x.found S b = short (d.of x.found) S b

/-- **Both searches make the same step.** -/
theorem digested_next {x : Progress T α (B S) ε} (reads : ReadsKept d rules short x) :
    (digestedMachine N asks d short).next (d.read x) =
      ((askingMachine N asks rules).next x).map d.read := by
  obtain ⟨found, pending, raised⟩ := x
  rcases pending with _ | ⟨⟨t, a | b⟩, rest⟩
  · rfl
  · change some _ = some (d.read (askingStep N asks rules ⟨found, (t, .inl a) :: rest, raised⟩))
    rw [askingStep_from N asks rules found]
    simp only [Digest.read, Digest.of, List.filterMap_append, List.foldl_append]
    rfl
  · change some _ = some (d.read (askingStep N asks rules ⟨found, (t, .inr b) :: rest, raised⟩))
    have same : askingStep N asks (fun _ => short (d.of found)) ⟨[], (t, .inr b) :: rest, raised⟩ =
        askingStep N asks (fun _ => rules found) ⟨[], (t, .inr b) :: rest, raised⟩ := by
      simp only [askingStep, step]
      rw [reads t b rest rfl]
    rw [askingStep_from N asks rules found, ← same]
    simp only [Digest.read, Digest.of, List.filterMap_append, List.foldl_append]

/-- **The search that keeps the digest goes on for the search with the whole history**, as long as each
branch reads of the history only what is kept. `Good` is a fact about the states that every step keeps,
from which this follows. -/
theorem digested_goes_on_while {Good : Progress T α (B S) ε → Prop}
    (kept : (askingMachine N asks rules).Keeps Good)
    (reads : ∀ {x}, Good x → ReadsKept d rules short x) {x : Progress T α (B S) ε} (good : Good x) :
    GoesOnFor (digestedMachine N asks d short) ((askingMachine N asks rules).watch d.sees) 1 0
      (d.read x) x := by
  have sim : Simulates (digestedMachine N asks d short)
      ((askingMachine N asks rules).watch d.sees) 1 fun k a y => k = 0 ∧ a = d.read y ∧ Good y := {
    seen := by
      rintro _ _ y ⟨-, rfl, -⟩
      rfl
    next := by
      rintro _ _ y a' ⟨rfl, rfl, good⟩ one
      rw [digested_next (reads good)] at one
      obtain ⟨y', next, rfl⟩ := Option.map_eq_some_iff.mp one
      exact ⟨1, y', 0, (Machine.run_one _ _).trans next, ⟨rfl, rfl, kept good next⟩, by omega⟩
    stop := by
      rintro _ _ y ⟨rfl, rfl, good⟩ stopped
      rw [digested_next (reads good)] at stopped
      exact ⟨0, y, rfl, Option.map_eq_none_iff.mp stopped, rfl⟩ }
  exact sim.goesOnFor ⟨rfl, rfl, good⟩

/-- So it is always, if the rules read the history only through the digest. -/
theorem digested_goes_on (reads : ∀ found, rules found = short (d.of found))
    (x : Progress T α (B S) ε) :
    GoesOnFor (digestedMachine N asks d short) ((askingMachine N asks rules).watch d.sees) 1 0
      (d.read x) x :=
  digested_goes_on_while (Good := fun _ => True) (fun _ _ _ _ => trivial)
    (fun {x} _ _ b _ _ => by rw [reads x.found]) trivial

end Digests

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

/-! ## Axioms -/

section Axioms

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Search.Commitment

#print axioms askingStep_from
#print axioms digested_next
#print axioms digested_goes_on_while
#print axioms digested_goes_on

end Axioms
