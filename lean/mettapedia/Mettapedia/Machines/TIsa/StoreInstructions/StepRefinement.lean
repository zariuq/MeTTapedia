module

public import Mettapedia.Machines.TIsa.StoreInstructions.FiringLoop
public import Mettapedia.Machines.TIsa.Derivation.StepAdequacy

/-!
# t-ISA execution refines the transform step

The firing loop of a program of rules compiles to one t-ISA program with store
instructions (`StoreInstructions.program`). Its run is read against the step
theory of the transform calculus, `RuleSyntax.step (frames A) ℕ (ext A)` at one
frame, through `Semantics.GroundStep`: an admitted firing whose result reads as
the next store.

For every substitution action `A` and every matcher with the laws of
`Semantics A M`, one invocation from a well-formed store ends in exactly one of
three ways:

* `FIRED`, with the store advanced by one step of the step theory and one unit
  paid;
* `REFUSED`, with the store unchanged and no step of the step theory possible
  from it;
* `EXHAUSTED`, with the store unchanged, a step still possible, and no unit
  left to pay for it.

Nothing in the statement fixes the term syntax: it holds for every
substitution action, including actions whose terms carry binders, as soon as a
matcher with these laws is supplied for them. The step it refines is the step
at one frame, whose opening is the identity.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TIsa.StoreInstructions

open SourceSyntax Derivation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting

universe u s v w

variable {T : Type u} {S : Type s} {V : Type v} {B : Type w}
variable [DecidableEq V] [Inhabited T] {A : SubstitutionAction T S} {M : Matcher T V B}

/-- **One invocation of the compiled t-ISA program is one step of the transform
calculus's step theory, or a verdict that none is possible, or a verdict that
none can be paid for.** -/
theorem program_refines_step (Sem : Semantics A M) (cap : BitVec 32) (P : List (Rule T))
    (st : State V B) (wf : st.store.WellFormed) (capped : st.store.occurrences.length ≤ cap.toNat)
    (funds : st.machine.spent.toNat ≤ st.machine.budget.toNat)
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted M r) :
    (∃ payload after, execute M st (program cap P) = .returned .completed payload after ∧
        Sem.GroundStep P st.store after.store ∧
        after.machine.spent = st.machine.spent + 1 ∧ after.machine.budget = st.machine.budget) ∨
    (∃ payload after, execute M st (program cap P) = .returned .refused payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        ∀ next, ¬ Sem.GroundStep P st.store next) ∨
    (∃ payload after, execute M st (program cap P) = .returned .exhausted payload after ∧
        after.store = st.store ∧ after.machine.spent = st.machine.spent ∧
        st.machine.budget.toNat ≤ st.machine.spent.toNat ∧
        ∃ next, Sem.GroundStep P st.store next) := by
  have fired := program_fires M cap P st capped funds small
  cases found : firings M P st.store with
  | nil =>
      rw [found] at fired
      obtain ⟨payload, after, flowing, unpaid⟩ := fired
      refine .inr (.inl ⟨payload, after, flowing, unpaid.store, unpaid.spent, ?_⟩)
      exact (Sem.firings_eq_nil_iff P st.store wf ranged).mp found
  | cons first rest =>
      rw [found] at fired
      have member : (first.1, first.2) ∈ firings M P st.store := by
        rw [found]
        exact List.mem_cons_self
      have step := Sem.groundStep_publish P wf member
      rcases fired with ⟨_, payload, after, flowing, published⟩ | ⟨broke, payload, after, flowing, unpaid⟩
      · refine .inl ⟨payload, after, flowing, ?_, published.spent, published.budget⟩
        rw [published.store]
        exact step
      · exact .inr (.inr ⟨payload, after, flowing, unpaid.store, unpaid.spent, broke, _, step⟩)

/-- **Determinacy against the step theory**: when a step of the step theory is
possible from the store and a unit is left, the compiled program fires, and
the store it publishes is one step away. -/
theorem program_fires_when_step (Sem : Semantics A M) (cap : BitVec 32) (P : List (Rule T))
    (st : State V B) (wf : st.store.WellFormed) (capped : st.store.occurrences.length ≤ cap.toNat)
    (paying : st.machine.spent.toNat < st.machine.budget.toNat)
    (small : ∀ r ∈ P, r.body.take.length + r.body.read.length ≤ 8)
    (ranged : ∀ r ∈ P, RangeRestricted M r) {next : Store V} (possible : Sem.GroundStep P st.store next) :
    ∃ payload after, execute M st (program cap P) = .returned .completed payload after ∧
      Sem.GroundStep P st.store after.store := by
  rcases program_refines_step Sem cap P st wf capped (Nat.le_of_lt paying) small ranged with
    ⟨payload, after, flowing, step, _⟩ | ⟨_, _, _, _, _, none⟩ | ⟨_, _, _, _, _, broke, _⟩
  · exact ⟨payload, after, flowing, step⟩
  · exact absurd possible (none next)
  · omega

end Mettapedia.Machines.TIsa.StoreInstructions
