module

public import Mettapedia.Logic.TierZero.MetagraphReplay
public import Mettapedia.Logic.TierZero.QDag

/-!
# The acyclic part of a metagraph

The order certified by replay concerns *occurrences*. A judgment may be
derived twice. Only premise ports give edges in that order. Alternatives
may form arbitrary cycles, and annotations required by a theory are checked
before the projection can be used. The result composes with the existing
last-use allocation theorem.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph

open Mettapedia.Logic MetagraphReplay

variable {K J W O A : Type}

/-- From one occurrence to a cited premise. -/
def Cites (vs : List (Vertex K J W O A)) (i j : Nat) : Prop :=
  ∃ v, vs[i]? = some v ∧ j ∈ parents v.ports

theorem earlier_at {vs : List (Vertex K J W O A)} {n i j}
    (h : Earlier n vs) (edge : Cites vs i j) : j < n + i := by
  obtain ⟨v, atV, mem⟩ := edge
  induction vs generalizing n i with
  | nil => simp at atV
  | cons a vs ih =>
    cases i with
    | zero =>
      simp at atV
      subst v
      exact h.1 j mem
    | succ i =>
      have lt := ih (n := n+1) (i := i) h.2 (by simpa using atV)
      omega

variable {rules : List J → J → Prop} (w : RuleWitness.{0,0} rules)
    [DecidableEq K] [DecidableEq A] (world : K) (schema : Schema J w.W A)

/-- A finite replay from empty supplies a strict rank on the entire
transitive premise relation. Nothing about the search links is assumed. -/
theorem descent {vs : List (Vertex K J w.W O A)} {out i j}
    (ok : replay w world schema #[] vs = some out)
    (path : Relation.TransGen (Cites vs) i j) : j < i := by
  have early : Earlier 0 vs := earlier_of_replay w world schema ok
  have lt : ∀ {i j}, Cites vs i j → j < i := by
    intro x y e
    simpa using earlier_at early e
  induction path with
  | single h => exact lt h
  | tail _ h ih => exact Nat.lt_trans (lt h) ih

theorem no_premise_cycle {vs : List (Vertex K J w.W O A)} {out}
    (ok : replay w world schema #[] vs = some out) (i : Nat) :
    ¬ Relation.TransGen (Cites vs) i i :=
  fun p => Nat.lt_irrefl i (descent w world schema ok p)

/-- Insert or remove hints anywhere, preserving only the actual operands
of each inference and the selected world's required evidence. -/
def SameReading (x y : Vertex K J W O A) : Prop :=
  x.world = y.world ∧ x.erase = y.erase ∧ annotations x.ports = annotations y.ports

theorem same_replay {xs ys : List (Vertex K J w.W O A)}
    (same : List.Forall₂ SameReading xs ys) (cache : Array J) :
    replay w world schema cache xs = replay w world schema cache ys := by
  have common : project world schema xs = project world schema ys := by
    induction same with
    | nil => rfl
    | @cons x y _ _ h _ ih =>
      have hc : x.conclusion = y.conclusion := congrArg DerivationGraph.Node.conclusion h.2.1
      have hw : x.witness = y.witness := congrArg DerivationGraph.Node.witness h.2.1
      simp only [project, Vertex.licensed, h.1, h.2.2, hc, hw, h.2.1, ih]
      rfl
  rw [projection_triangle, projection_triangle, common]

theorem decorated_replay (cache : Array J) (ns : List (DerivationGraph.Node J w.W O))
    (hints : O → List Nat) :
    replay w world schema cache (ns.map (decorate world schema hints)) =
      DerivationGraph.replayFrom w cache ns := by
  rw [projection_triangle, project_decorate]
  rfl

/-- An accepted graph may contain a search self-loop at every occurrence
when the origin records its index. Such a port cannot supply a premise. -/
theorem self_hints (ns : List (DerivationGraph.Node J w.W Nat)) (out : Array J)
    (ok : DerivationGraph.replay w ns = some out) :
    let vs := ns.map (decorate world schema (fun i => [i]))
    replay w world schema #[] vs = some out ∧
      ∀ v ∈ vs, Port.alternative v.origin ∈ v.ports := by
  refine ⟨(decorated_replay w world schema _ _ _).trans ok,?_⟩
  intro v hv
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp hv
  simp [decorate]

/-- Checked projection followed by a dependency-closed slice and reusable
physical slots preserves the exact selected judgment. The projection is
partial, so a wrong theory or a missing annotation cannot be hidden by
selecting a root elsewhere. -/
theorem compact_iff {S : Type} [DecidableEq S] (kind : Nat → S)
    (vs : List (Vertex K J w.W O A)) (root : Nat) (claim : J) :
    (∃ cache, replay w world schema #[] vs = some cache ∧ cache[root]? = some claim) ↔
      ∃ ns, project world schema vs = some ns ∧
        ∃ (dst : List (DerivationGraph.Node J w.W O)) (k : Nat) (p : QDag.Layout.Placement w kind dst k),
        CheckedProofSlice.exportRoot w ns root = some (dst,k) ∧
        ∃ m u, QDag.Layout.run w QDag.Store.empty p.rows = some m ∧
          m.read (kind k,.take p.slot) = some (claim,u) := by
  rw [projection_triangle]
  cases h : project world schema vs with
  | none => simp
  | some ns =>
    simpa [DerivationGraph.replay] using QDag.Layout.slice_and_place w kind ns root claim

end Mettapedia.Logic.TierZero.QMetagraph
