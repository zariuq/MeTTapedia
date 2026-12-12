module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedTransferFiring
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDispatch

/-! # Dispatch of one checked read, take and in-place make

The take may be at any port. Its source, retained read, proof of the local
edit and exact write grant determine the entire resulting state.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedPortDispatch
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open RulePositions (anywhere probe)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
abbrev E := Extensions.identity.{0,0,0,0} ground
variable {O : Type}

def proposal (src dst : Address O) : RuleDispatch.Proposal E O () () :=
  ⟨PUnit.unit,(),⟨[.site dst],[.site src],[.output dst]⟩,[],[]⟩

theorem dispatch_exact [DecidableEq O] (s : Store O) (src dst : Address O) (read old made updated : Tree)
    (k : EquationStore Tree) (valid : ground.Models (a := ()) (b := ()) () k)
    (fromLive : src.1 ∈ s.live) (toLive : dst.1 ∈ s.live) (apart : src ≠ dst)
    (observed : probe anywhere (s.label src.1) src.2 = some read)
    (previous : probe anywhere (s.label dst.1) dst.2 = some old) (edit : Edit (s.label dst.1) dst.2 made updated) :
    let before := Interchange.state () k s
    let clause := ScopedTransferFiring.clause read old made
    let after_ := Interchange.state () (k ++ [(old,old),(read,read)]) {s with label := Function.update s.label dst.1 updated}
    RuleDispatch.Admitted ground anywhere none before clause (proposal src dst) ∧
      ∀ can : Write O → Bool, RuleDispatch.issue? ground anywhere can before clause (proposal src dst) =
        if can (.put dst made) then some after_ else none := by
  intro before clause after_
  let e := ScopedTransferFiring.prepared src dst read old made
  obtain ⟨adm,info⟩ := ScopedTransferFiring.receipt_admitted s src dst read old made anywhere k valid
    fromLive toLive apart observed previous
  have stable := Interchange.stable_of_admitted ground anywhere k s e.event adm
  refine ⟨⟨⟨by simp [clause,ScopedTransferFiring.clause],.nil⟩,e.literals,adm,stable⟩,?_⟩
  intro can
  let out : Store O := {s with label := Function.update s.label dst.1 updated}
  let w := Write.put dst made
  have stage_eq : stage can s [w] = if can w then some out else none := by
    cases right : can w with
    | false => simp [stage,right]
    | true =>
      apply (batch_exact ..).mpr
      exact .cons right (.put toLive edit) .nil
  let f := RuleDispatch.event clause (proposal src dst) (Program.ofSet Set.univ)
    (Program.ofSetOccurrence (Set.mem_univ _))
  have placement : placed (proposal src dst).selection.taken clause.outputs (proposal src dst).selection.made = true := e.placement
  have writes : writes? (proposal src dst).selection (f.opened ground).produce = some [w] := e.plan
  have told : f.information ground (expose anywhere before) = k ++ [(old,old),(read,read)] := info
  unfold RuleDispatch.issue?
  simp only [placement,Bool.not_true,Bool.false_eq_true,ite_false]
  change ((writes? (proposal src dst).selection (f.opened ground).produce).bind (fun ws =>
    (stage can s ws).bind (fun next => some (Interchange.state () (f.information ground (expose anywhere before)) next)))) = _
  rw [writes,Option.bind_some,stage_eq,told]
  cases can w <;> rfl

end Mettapedia.GSLT.Compilation.EvaluationScopedPortDispatch
