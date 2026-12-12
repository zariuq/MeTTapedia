module

public import Mettapedia.Logic.TierZero.ScopedFrames
public import Mettapedia.Logic.TierZero.WitnessGraph

/-! # Scoped proofs in the shared derivation graph

A vertex records a sequent, a local rule witness or import citation, ordered
parent addresses, and an arbitrary origin. Import vertices have no parents and
are checked against the selected library. The metagraph can carry any provenance
type. Only the finite derivation subgraph participates in proof replay.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Metagraph
open Mettapedia.Logic (RuleWitness)
open Mettapedia.Logic.TierZero.PresentationTransport
universe u v
variable {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]

def Licensed (lib : List (Sequent T)) (ps : List (Sequent T)) (c : Sequent T) : Prop :=
  ∃ witness, Frames.premises lib c witness = some ps

def interface (lib : List (Sequent T)) : RuleWitness.{u,u} (Licensed lib) where
  W := Frames.Source T.Rule
  isInstance w ps c := decide (Frames.premises lib c w = some ps)
  sound := fun w _ _ h => ⟨w,of_decide_eq_true h⟩
  complete := fun _ _ ⟨w,ok⟩ => ⟨w,decide_eq_true ok⟩

theorem licensed_iff (lib : List (Sequent T)) (s : Sequent T) :
    Mettapedia.Logic.Derives (Licensed lib) s ↔ Derives T lib s := by
  constructor
  · exact Mettapedia.Logic.Derives.least (Derives T lib)
      (fun _ _ ⟨_,check⟩ subs => Frames.of_premises check subs)
  · intro h
    induction h with
    | @imported x mem =>
      obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
      exact .node [] x ⟨.citation i,by simp [Frames.premises,hi]⟩ (by simp)
    | @localAt Γ i j found =>
      exact .node [] _ ⟨.inference (.localAt i),by simp [Frames.premises,presentation,found]⟩ (by simp)
    | @applyRule Γ r ps j hit _ ih =>
      refine .node (ps.map (under Γ)) _ ⟨.inference (.applyRule r),by simp [Frames.premises,presentation,hit]⟩ ?_
      intro p m
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp m
      exact ih q hq

theorem replay_iff (lib : List (Sequent T)) {Origin : Type v} (origin : Origin) (s : Sequent T) :
    (∃ (nodes : List (Mettapedia.Logic.DerivationGraph.Node (Sequent T) (Frames.Source T.Rule) Origin))
      (cache : Array (Sequent T)) (root : Nat),
      Mettapedia.Logic.DerivationGraph.replay (interface lib) nodes = some cache ∧ cache[root]? = some s)
      ↔ Derives T lib s :=
  (Mettapedia.Logic.DerivationGraph.derives_iff_checked_graph (interface lib) origin s).symm.trans
    (licensed_iff lib s)

/-- Transport to the common walk retains ordered and repeated parent addresses,
the witness, conclusion and every origin on restoration. -/
theorem faithful_layout {Origin : Type v} (lib : List (Sequent T)) (cache : Array (Sequent T))
    (nodes : List (Mettapedia.Logic.DerivationGraph.Node (Sequent T) (Frames.Source T.Rule) Origin))
    {walk} (encoded : encodeGraph (interface lib) cache nodes = some walk) :
    walk.map (fun n => (n.1,n.2.1.2,n.2.2)) =
      nodes.map (fun n => (n.witness,n.conclusion,n.parents.map Kid.node)) ∧
    restoreGraph (interface lib) walk (nodes.map (·.origin)) = some nodes :=
  ⟨encodeGraph_layout _ _ _ _ encoded,restore_encoded _ _ _ _ encoded⟩

end Mettapedia.Logic.TierZero.Scoped.Metagraph
