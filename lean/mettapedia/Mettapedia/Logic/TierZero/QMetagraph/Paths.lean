module

public import Mettapedia.Logic.TierZero.QMetagraph.Projection
public import Mettapedia.Logic.TierZero.QMetagraph.Views

/-!
# A finite run carried by a checked metagraph

The run may revisit a state. The proof of that run can always be carried
by a graph with acyclic premise ports, even if a search edge goes back
to its own vertex. The trace and the proof have different notions of time.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Execution
open Mettapedia.Logic MetagraphReplay

variable {X E K A H : Type} [DecidableEq X] [DecidableEq E] [DecidableEq K] [DecidableEq A]
    (step : X → E → X → Prop) [∀ x e y, Decidable (step x e y)]
    (world : K) (schema : Schema (Segment X E) (Piece X E) A)

/-- A finite derivation can use an arbitrary search neighborhood. This
specialization adds the alternative edge to occurrence zero everywhere,
including at zero itself. The nonempty graph keeps that cycle outside
the transitive premise relation. -/
theorem carries (x z : X) (log : List (Views.Item E H))
    (h : Views.scan step x log z) :
    ∃ (vs : List (Vertex K (Segment X E) (Piece X E) Unit A)) (cache : Array (Segment X E))
        (root : Nat) (head : Vertex K (Segment X E) (Piece X E) Unit A),
      replay (witness step) world schema #[] vs = some cache ∧
      cache[root]? = some ⟨x,Views.events log,z⟩ ∧
      vs[0]? = some head ∧ Port.alternative 0 ∈ head.ports ∧
      ∀ i, ¬ Relation.TransGen (Cites vs) i i := by
  obtain ⟨ns,out,i,accepted,found⟩ :=
    DerivationGraph.exists_replay_of_derives (witness step) ()
      ((Views.scan_derivation step log x z).mp h)
  let annotate := decorate world schema (fun _ : Unit => [0])
  have ok : replay (witness step) world schema #[] (ns.map annotate) = some out :=
    (decorated_replay (witness step) world schema #[] ns (fun _ => [0])).trans accepted
  cases ns with
  | nil =>
    have empty : out = #[] := (Option.some.inj accepted).symm
    subst out
    simp at found
  | cons n rest =>
    refine ⟨_,out,i,annotate n,ok,found,rfl,?_,no_premise_cycle _ _ _ ok⟩
    simp [annotate,decorate]

theorem scan_iff_replay (x z : X) (log : List (Views.Item E H)) :
    Views.scan step x log z ↔
      ∃ (vs : List (Vertex K (Segment X E) (Piece X E) Unit A)) (cache : Array (Segment X E))
        (root : Nat),
        replay (witness step) world schema #[] vs = some cache ∧
        cache[root]? = some ⟨x,Views.events log,z⟩ := by
  constructor
  · intro h
    obtain ⟨vs,c,i,_,ok,found,_⟩ := carries step world schema x z log h
    exact ⟨vs,c,i,ok,found⟩
  · rintro ⟨vs,c,i,h,found⟩
    have acceptedGraph := (projection_triangle (witness step) world schema #[] vs).symm.trans h
    obtain ⟨_,_,accepted⟩ := Option.bind_eq_some_iff.mp acceptedGraph
    exact (Views.scan_derivation step log x z).mpr
      (DerivationGraph.root_sound (witness step) accepted found)

end Mettapedia.Logic.TierZero.QMetagraph.Execution
