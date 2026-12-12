module

public import Mettapedia.GSLT.Control.DispatchIsolation

/-! # Evaluation-context lowering of declared first-match groups

Root contractions are computed by ordered dispatch on the constructor.
The comparison relation is generated independently by the positive
shape-complement and premise rules, closed under the declared strict
positions. The theorem below observes successful term steps. Pending
and exhaustion are distinguished by the separate dispatch observation.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.FocusedDispatch
open Mettapedia.Machines.Refocusing
variable {V : TermView} [DecidableEq V.Con] {sig : SortedSignature V} {L Q : Type}

/-- Registrations for an evaluator specify the head, rather than a second
implementation of the matching algorithm. -/
structure Groups (sig : SortedSignature V) (L Q : Type) where
  byHead : V.Con → Option (List (Arm sig L Q V.Term))
  admit : V.Term → Bool

def resultList : Resolution L V.Term → List V.Term
  | .dispatched _ t => [t]
  | _ => []

def successors (g : Groups sig L Q) (answer : Q → Option V.Term) (t : V.Term) : List V.Term :=
  if g.admit t then
    match V.view t with
    | none => []
    | some (c,_) => match g.byHead c with
      | none => []
      | some arms => resultList (firstMatch answer arms t)
  else []

def Root (d : Declaration V) (g : Groups sig L Q) (answer : Q → Option V.Term) (t u : V.Term) : Prop :=
  g.admit t = true ∧ ∃ c ts arms label, V.view t = some (c,ts) ∧ g.byHead c = some arms ∧
    Lowered d (graph answer) arms t (.dispatched label u)

structure Qualified (d : Declaration V) (g : Groups sig L Q) (answer : Q → Option V.Term) : Prop where
  inputs : ∀ t, g.admit t = true → ∀ c ts arms, V.view t = some (c,ts) → g.byHead c = some arms →
    ConformsArgs (sig.values d) ((sig.values d).arguments c) ts
  arms : ∀ c arms, g.byHead c = some arms → ∀ arm ∈ arms, arm.Sound d answer c
  active : ∀ t, g.admit t = true → ∀ c ts arms, V.view t = some (c,ts) → g.byHead c = some arms → d.isValue t = false

omit [DecidableEq V.Con] in
private theorem mem_results {d : Resolution L V.Term} {u : V.Term} :
    u ∈ resultList d ↔ ∃ l, d = .dispatched l u := by
  cases d <;> simp [resultList,eq_comm]

variable {d : Declaration V} {g : Groups sig L Q} {answer : Q → Option V.Term}

theorem root_iff (qualified : Qualified d g answer) (t u : V.Term) :
    u ∈ successors g answer t ↔ Root d g answer t u := by
  by_cases eligible : g.admit t = true
  · constructor
    · intro member
      cases viewed : V.view t with
      | none => simp [successors,eligible,viewed] at member
      | some pair =>
        obtain ⟨c,ts⟩ := pair
        cases reg : g.byHead c with
        | none => simp [successors,eligible,viewed,reg] at member
        | some arms =>
          obtain ⟨l,found⟩ := mem_results.mp (show u ∈ resultList (firstMatch answer arms t) from
            by simpa [successors,eligible,viewed,reg] using member)
          exact ⟨eligible,c,ts,arms,l,viewed,reg,(lowered_iff d answer viewed (qualified.inputs _ eligible _ _ _ viewed reg)
            (qualified.arms _ _ reg)).mpr ⟨found,rfl⟩⟩
    · rintro ⟨_,c,ts,arms,l,viewed,reg,fired⟩
      have found := ((lowered_iff d answer viewed (qualified.inputs _ eligible _ _ _ viewed reg)
        (qualified.arms _ _ reg)).mp fired).1
      simp [successors,eligible,viewed,reg,found,resultList]

  · simp [successors,Root,eligible]

/-- Joint one-step adequacy for the elaborated evaluation positions and the
positive rule lowering of their root dispatch. -/
theorem source_step_iff (wf : d.WellFormed) (qualified : Qualified d g answer)
    (root : d.signature.Kind) (t u : V.Term) :
    u ∈ ((d.strategy wf (fun _ => [()]) (fun r _ => successors g answer r)).source (d.decompose root)).step t ↔
      Declaration.Lowered d (Root d g answer) t u := by
  have roots : ∀ r r', (r' ∈ Declaration.contracta (fun _ => [()]) (fun t _ => successors g answer t) r) ↔
      Root d g answer r r' := fun r r' => by simpa [Declaration.contracta] using root_iff qualified r r'
  have nonvalue : ∀ r r', r' ∈ Declaration.contracta (fun _ => [()]) (fun t _ => successors g answer t) r →
      d.isValue r = false := by
    intro r r' mem
    obtain ⟨eligible,c,ts,arms,_,v,reg,_⟩ := (roots r r').mp mem
    exact qualified.active _ eligible _ _ _ v reg
  rw [Declaration.source_step_iff wf root nonvalue]
  have equal := funext fun r => funext fun r' => propext (roots r r')
  rw [equal]

/-- Frame search and source search retain the same ordered frontier outcomes
for these dispatched term contractions at every fuel. -/
theorem refocused_outcomes (wf : d.WellFormed) (root : d.signature.Kind) (fuel : ℕ) (t : V.Term) :
    let strategy := d.strategy wf (fun _ => [()]) (fun r _ => successors g answer r)
    ((strategy.source (d.decompose root)).runFrontier fuel [t]).filterMap (strategy.sourceOutcome (d.decompose root)) =
      ((strategy.saturated (d.credits wf) root).runFrontier fuel (strategy.entry (d.credits wf) root t)).filterMap
        strategy.outcome :=
  d.outcomes wf _ _ root fuel t

end Mettapedia.GSLT.Control.FocusedDispatch
