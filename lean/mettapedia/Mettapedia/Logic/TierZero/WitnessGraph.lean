module

public import Mettapedia.Logic.TierZero.PresentationTransport
public import Mettapedia.Logic.DerivationGraph

/-!
# Faithful replay of named rule witnesses on the tier-zero walk

Elaboration copies the original witness, the claimed conclusion and every parent
index. It fills in the premise judgments from preceding *claims*, without calling
the source validator. The tier-zero walk checks the result independently. Its
entire result cache, including failure, agrees with witnessed graph replay.
Origins are provenance and do not enter either verdict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.PresentationTransport

universe u v
variable {J : Type u} {O : Type v} {rules : List J → J → Prop}

def encodeGraph (w : RuleWitness.{u,u} rules) (cache : Array J) :
    List (DerivationGraph.Node J w.W O) → Option (List (Node (ofWitness w)))
  | [] => some []
  | n :: ns => do
    let children ← DerivationGraph.lookupPremises cache n.parents
    let rest ← encodeGraph w (cache.push n.conclusion) ns
    return (n.witness, (children, n.conclusion), n.parents.map Kid.node) :: rest

private theorem cited_children [DecidableEq J] (w : RuleWitness.{u,u} rules) (cache : Array J)
    (indices : List Nat) (children : List J) (read : DerivationGraph.lookupPremises cache indices = some children) :
    discharge (P := ofWitness w) (lookup [] cache.toList) children (indices.map Kid.node) = true := by
  induction indices generalizing children with
  | nil => cases Option.some.inj read; rfl
  | cons i is ih =>
    cases h : cache[i]? with
    | none => simp [DerivationGraph.lookupPremises, h] at read
    | some j =>
      cases t : DerivationGraph.lookupPremises cache is with
      | none => simp [DerivationGraph.lookupPremises, h, t] at read
      | some js =>
        simp [DerivationGraph.lookupPremises, h, t, Option.bind] at read
        subst children
        change (decide (cache.toList[i]? = some j) && _) = true
        exact Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by simpa using h), ih js t⟩

theorem replay_encoded_graph [DecidableEq J] (w : RuleWitness.{u,u} rules) (cache : Array J)
    (nodes : List (DerivationGraph.Node J w.W O)) :
    (encodeGraph w cache nodes).bind (run (P := ofWitness w) [] cache.toList) =
      (DerivationGraph.replayFrom w cache nodes).map Array.toList := by
  induction nodes generalizing cache with
  | nil => rfl
  | cons n ns ih =>
    cases hp : DerivationGraph.lookupPremises cache n.parents with
    | none =>
      simp [encodeGraph, DerivationGraph.replayFrom, DerivationGraph.Node.replay, hp, Option.bind]
      rfl
    | some children =>
      have cited := cited_children w cache n.parents children hp
      cases ok : w.isInstance n.witness children n.conclusion with
      | false =>
        cases rest : encodeGraph w (cache.push n.conclusion) ns <;>
          simp [encodeGraph, hp, rest, Option.bind, run, ofWitness, ok, DerivationGraph.replayFrom, DerivationGraph.Node.replay]
      | true =>
        have inst : (ofWitness w).inst n.witness (children, n.conclusion) = some (children, n.conclusion) := by
          simp [ofWitness,ok]
        have later := ih (cache.push n.conclusion)
        cases rest : encodeGraph w (cache.push n.conclusion) ns <;>
          simp [encodeGraph, hp, rest, Option.bind, run, inst, ok, cited, DerivationGraph.replayFrom,
            DerivationGraph.Node.replay] at later ⊢ <;> exact later

/-- Erasing the elaborated premise labels recovers every source witness, conclusion and
ordered edge list. Origins are the only source field forgotten. -/
theorem encodeGraph_layout (w : RuleWitness.{u,u} rules) (cache : Array J)
    (nodes : List (DerivationGraph.Node J w.W O)) (code : List (Node (ofWitness w)))
    (encoded : encodeGraph w cache nodes = some code) :
    code.map (fun n => (n.1, n.2.1.2, n.2.2)) =
      nodes.map (fun n => (n.witness, n.conclusion, n.parents.map Kid.node)) := by
  induction nodes generalizing cache code with
  | nil => cases Option.some.inj encoded; rfl
  | cons n ns ih =>
    cases hp : DerivationGraph.lookupPremises cache n.parents with
    | none => simp [encodeGraph,hp] at encoded
    | some children =>
      cases rest : encodeGraph w (cache.push n.conclusion) ns with
      | none => simp [encodeGraph,hp,rest] at encoded
      | some tail =>
        simp [encodeGraph,hp,rest] at encoded
        subst code
        exact congrArg (List.cons _) (ih _ _ rest)

def parentIndex : Kid → Option Nat
  | .node i => some i
  | .hyp _ => none

private theorem parentIndices (ps : List Nat) :
    (ps.map Kid.node).mapM parentIndex = some ps := by
  induction ps with
  | nil => rfl
  | cons i ps ih => simp [List.mapM_cons, parentIndex, ih]

/-- Recover source records using their origins. An external hypothesis edge or a
different number of origins is outside the format of these source graphs. -/
def restoreGraph (w : RuleWitness.{u,u} rules) : List (Node (ofWitness w)) → List O →
    Option (List (DerivationGraph.Node J w.W O))
  | [], [] => some []
  | (tag,(_,j),kids) :: rest, o :: os =>
    match kids.mapM parentIndex, restoreGraph w rest os with
    | some ps, some ns => some (⟨j,tag,ps,o⟩ :: ns)
    | _, _ => none
  | _, _ => none

/-- Keeping provenance as a separate vector makes elaboration lossless on source
graphs. Provenance still takes no part in the acceptance calculation. -/
theorem restore_encoded (w : RuleWitness.{u,u} rules) (cache : Array J)
    (nodes : List (DerivationGraph.Node J w.W O)) (code : List (Node (ofWitness w)))
    (encoded : encodeGraph w cache nodes = some code) :
    restoreGraph w code (nodes.map (·.origin)) = some nodes := by
  induction nodes generalizing cache code with
  | nil => cases Option.some.inj encoded; rfl
  | cons n ns ih =>
    cases hp : DerivationGraph.lookupPremises cache n.parents with
    | none => simp [encodeGraph,hp] at encoded
    | some children =>
      cases rest : encodeGraph w (cache.push n.conclusion) ns with
      | none => simp [encodeGraph,hp,rest] at encoded
      | some tail =>
        simp [encodeGraph,hp,rest] at encoded
        subst code
        simp only [List.map_cons, restoreGraph]
        rw [parentIndices, ih _ _ rest]


end Mettapedia.Logic.TierZero.PresentationTransport
