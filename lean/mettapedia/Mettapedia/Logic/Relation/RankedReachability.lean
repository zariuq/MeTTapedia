module

public import Mathlib.Logic.Relation

namespace Mettapedia.Logic.Relation

/-- If each unsettled state admits a step of lower rank, a settled state is reachable. -/
public theorem reaches_of_rank {State : Type*} {step : State → State → Prop}
    {settled : State → Prop} [DecidablePred settled] (rank : State → Nat)
    (advance : ∀ s, ¬ settled s → ∃ t, step s t ∧ rank t < rank s)
    (source : State) : ∃ t, _root_.Relation.ReflTransGen step source t ∧ settled t := by
  induction atRank : rank source using Nat.strongRecOn generalizing source with
  | ind _ smaller =>
      by_cases done : settled source
      · exact ⟨source, .refl, done⟩
      · obtain ⟨next, moved, drops⟩ := advance source done
        obtain ⟨target, path, finished⟩ := smaller _ (atRank ▸ drops) next rfl
        exact ⟨target, path.head moved, finished⟩

/-- The rank may depend on a changing witness, provided that each selected step carries a valid
witness to the next state. The resulting path is in the original step relation. -/
public theorem reaches_with_witness_of_rank {State Witness : Type*} {step : State → State → Prop}
    {valid settled : State → Witness → Prop} (rank : State → Witness → Nat)
    (advance : ∀ s w, valid s w → ¬ settled s w →
      ∃ t v, step s t ∧ valid t v ∧ rank t v < rank s w)
    {source : State} {witness : Witness} (admitted : valid source witness) :
    ∃ t v, _root_.Relation.ReflTransGen step source t ∧ valid t v ∧ settled t v := by
  classical
  let Carrier := {p : State × Witness // valid p.1 p.2}
  let carriedStep (a b : Carrier) := step a.val.1 b.val.1
  obtain ⟨target, path, done⟩ := reaches_of_rank (step := carriedStep)
    (settled := fun a => settled a.val.1 a.val.2) (fun a => rank a.val.1 a.val.2)
    (fun a unsettled => by
      obtain ⟨t, v, moved, valid', drops⟩ := advance _ _ a.property unsettled
      exact ⟨⟨(t, v), valid'⟩, moved, drops⟩)
    ⟨(source, witness), admitted⟩
  exact ⟨target.val.1, target.val.2,
    _root_.Relation.ReflTransGen.lift (fun a : Carrier => a.val.1) (fun _ _ moved => moved) _ _ path,
    target.property, done⟩

end Mettapedia.Logic.Relation
