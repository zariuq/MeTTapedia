module

public import Mettapedia.Machines.ForeignCall.Session

/-!
# A compiled pure region at a foreign boundary

The entry is a scoped node of `RegisterCode`. A bounded call can still
be in progress. Only a completed observation can supply the next job.
For a value it is a marked return. For an actual refusal the caller
supplies a closed expression for the language evaluator, which can
produce no answers, several answers, effects or a fault.

This use of a fallback is valid for a pure region. It is never applied
to a prefix of effectful calls. Those transfer by `handoff`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ForeignCall

open RegisterCode

variable {V Q W E L O P H : Type}

def onExit (otherwise : Term V Q) : Option V → Code V Q
  | none => lower 0 (fun _ => none) otherwise
  | some v => .returned v

theorem onExit_decode (otherwise : Term V Q) (v : Option V) :
    decode (onExit otherwise v) = v.elim otherwise Term.ready := by
  cases v with
  | none => exact lower_decode _ _ _
  | some => rfl

variable (S : Sem V L O P H) (calls : H → List V → Option V)
    (fuses : O → ℕ → Bool) {body : Node L O P H} {scope : Finset ℕ}
    {m dst next : ℕ} {regs source : Regs V}

/-- Even an early completed observation has the exact source answer.
In particular, an exhausted allowance alone cannot be used as evidence
that the region refused. -/
theorem region {fuel : ℕ} {observed : Option (Outcome V)}
    (scoping : Scoped S.toPatterns m scope body) (bound : ∀ i ∈ scope, i < m)
    (agree : ∀ i ∈ scope, regs i = source i) (fresh : m ≤ next)
    (settled : Retained.observe
      (MachineCore.runSlice (Retained.core S calls) fuel
        (.running (compile fuses body true dst next).1 regs)).1 = some observed) :
    Answers (eval S calls source body) observed := by
  have eq := Retained.observe_readback S calls _ _ settled
  rw [Retained.runSlice_readback] at eq
  rw [← eq]
  exact lower_answers S calls fuses scoping bound agree fresh

theorem transfer {fuel : ℕ} {observed : Option (Outcome V)}
    (scoping : Scoped S.toPatterns m scope body) (bound : ∀ i ∈ scope, i < m)
    (agree : ∀ i ∈ scope, regs i = source i) (fresh : m ≤ next)
    (settled : Retained.observe
      (MachineCore.runSlice (Retained.core S calls) fuel
        (.running (compile fuses body true dst next).1 regs)).1 = some observed)
    (host : Host V Q W E) (w : W) (otherwise : Term V Q) (frames : List (Frame V Q))
    (rest : List (Job V Q)) (history : List (Item V E)) (ticks : ℕ) :
    resume (Session.run (machine host) ticks
      ⟨w,⟨onExit otherwise (answer observed),frames⟩ :: rest,history⟩) =
    Session.run (Term.reduce host) ticks
      ⟨w,plug frames ((eval S calls source body).elim otherwise (Term.ready ∘ Prod.fst)) ::
        rest.map Job.readback,history⟩ := by
  have eq := (region S calls fuses scoping bound agree fresh settled).answer_eq
  rw [handoff,eq]
  simp only [resume,Session.map,List.map_cons,Job.readback,onExit_decode]
  cases eval S calls source body <;> rfl

end Mettapedia.Machines.ForeignCall
