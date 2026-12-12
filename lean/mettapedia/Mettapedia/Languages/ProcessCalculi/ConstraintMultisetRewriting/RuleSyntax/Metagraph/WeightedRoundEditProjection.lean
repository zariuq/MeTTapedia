module

public import Mettapedia.GSLT.Causality.SemiringFactDeltaTransport
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditStages

/-! # An edited rule inventory observed at one derivation layer
Evaluate the common, before and after inventories independently, from
their own seeds. Their fresh amounts are projections of the joint
increment even when scalar totals cannot be subtracted. These are
finite proof layers, not a way to resume yesterday's unchanged cursor
over a different rule inventory. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
open Mettapedia.GSLT.Causality.ResourceInteraction
open Deltas
variable {R K : Type*} [DecidableEq R] [CommSemiring K] (S : System R) (l : Layout S)

theorem edited_layers (es : List S.Entry) (old new : S.Entry → Bool) (seed : R → Change K)
    (w : S.Entry → K) (n : Nat) :
    let joined := after S l es seed (fun e => tag (old e) (new e) (w e)) n
    joined.project Change.common=after S l (es.filter (fun e => old e && new e)) (Change.common ∘ seed) w n ∧
    joined.project (Change.total false)=after S l (es.filter old) (Change.total false ∘ seed) w n ∧
    joined.project (Change.total true)=after S l (es.filter new) (Change.total true ∘ seed) w n := by
  dsimp only
  constructor
  · rw [map_after,← filtered_after]
    congr 2; funext e; cases a : old e <;> cases b : new e <;> simp [tag,a,b]
  constructor <;> rw [map_after,← filtered_after] <;> congr 2 <;> funext e <;>
    cases a : old e <;> cases b : new e <;> simp [tag,a,b]

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
