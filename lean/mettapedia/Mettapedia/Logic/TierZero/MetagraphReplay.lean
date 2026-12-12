module

public import Mettapedia.Logic.TierZero.ScopedMetagraph

/-! # Checking a finite proof inside a theory-indexed metagraph

Only premise ports resolve into the chronological theorem cache. A selected
theory determines the annotations required by each inference. Search edges can
point forward or form cycles. They have no effect on a logical inference.
The streaming evaluator is compared with projection followed by ordinary
derivation-graph replay, including failure in any submitted row. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.MetagraphReplay
open Mettapedia.Logic

universe u v w a k
variable {J : Type u} {W : Type v} {O : Type w} {A : Type a} {K : Type k}

inductive Port (A : Type a) where
  | premise (address : Nat)
  | evidence (annotation : A)
  | alternative (address : Nat)
  deriving DecidableEq

structure Vertex (K : Type k) (J : Type u) (W : Type v) (O : Type w) (A : Type a) where
  world : K
  conclusion : J
  witness : W
  origin : O
  ports : List (Port A)

def parents (ps : List (Port A)) := ps.filterMap fun
  | .premise i => some i
  | _ => none

def annotations (ps : List (Port A)) := ps.filterMap fun
  | .evidence a => some a
  | _ => none

abbrev Node := DerivationGraph.Node
abbrev Schema (J : Type u) (W : Type v) (A : Type a) := W → J → List A

def Vertex.erase (v : Vertex K J W O A) : Node J W O :=
  ⟨v.conclusion, v.witness, parents v.ports, v.origin⟩

def Vertex.licensed [DecidableEq K] [DecidableEq A] (world : K) (schema : Schema J W A)
    (v : Vertex K J W O A) := decide (v.world = world ∧ annotations v.ports = schema v.witness v.conclusion)

def project [DecidableEq K] [DecidableEq A] (world : K) (schema : Schema J W A)
    : List (Vertex K J W O A) → Option (List (Node J W O))
  | [] => some []
  | v :: vs =>
    if v.licensed world schema then (project world schema vs).map (v.erase :: ·) else none

def decorate (world : K) (schema : Schema J W A) (search : O → List Nat)
    (n : Node J W O) : Vertex K J W O A :=
  ⟨world, n.conclusion, n.witness, n.origin,
    (schema n.witness n.conclusion).map Port.evidence ++
    n.parents.map Port.premise ++ (search n.origin).map Port.alternative⟩

private theorem decorated_parents (k : K) (s : Schema J W A) (f : O → List Nat) (n : Node J W O) :
    parents (decorate k s f n).ports = n.parents := by
  simp [parents, decorate, List.filterMap_map]

private theorem decorated_annotations (k : K) (s : Schema J W A) (f : O → List Nat) (n : Node J W O) :
    annotations (decorate k s f n).ports = s n.witness n.conclusion := by
  simp [annotations, decorate, List.filterMap_map]

theorem project_decorate [DecidableEq K] [DecidableEq A] (k : K) (s : Schema J W A)
    (f : O → List Nat) (ns : List (Node J W O)) :
    project k s (ns.map (decorate k s f)) = some ns := by
  induction ns with
  | nil => rfl
  | cons n ns ih =>
    have ok : (decorate k s f n).licensed k s = true := by
      exact decide_eq_true ⟨rfl,decorated_annotations k s f n⟩
    have row : (decorate k s f n).erase = n := by
      unfold Vertex.erase
      rw [decorated_parents]
      rfl
    simp only [List.map_cons, project, ok, ite_true, ih, Option.map_some, row]

def resolve (cache : Array J) : List (Port A) → Option (List J)
  | [] => some []
  | .premise i :: ps => do
    let j ← cache[i]?
    let js ← resolve cache ps
    return j :: js
  | .evidence _ :: ps | .alternative _ :: ps => resolve cache ps

theorem resolve_eq (c : Array J) (ps : List (Port A)) :
    resolve c ps = DerivationGraph.lookupPremises c (parents ps) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [resolve, parents, DerivationGraph.lookupPremises, ih, parents]

variable {rules : List J → J → Prop} (I : RuleWitness.{u,v} rules)
variable [DecidableEq K] [DecidableEq A] (world : K) (schema : Schema J I.W A)

def step (cache : Array J) (v : Vertex K J I.W O A) : Option (Array J) := do
  let facts ← resolve cache v.ports
  if I.isInstance v.witness facts v.conclusion then some (cache.push v.conclusion) else none

omit [DecidableEq K] [DecidableEq A] in
theorem step_eq (cache : Array J) (v : Vertex K J I.W O A) :
    step I cache v = v.erase.replay I cache := by
  unfold step Vertex.erase DerivationGraph.Node.replay
  rw [resolve_eq]

def replay : Array J → List (Vertex K J I.W O A) → Option (Array J)
  | cache, [] => some cache
  | cache, v :: vs =>
    if v.licensed world schema then (step I cache v).bind (replay · vs) else none

/-- Both routes give the entire same cache or the same refusal for every
submitted metagraph, including malformed disconnected components. -/
theorem projection_triangle (cache : Array J) (vs : List (Vertex K J I.W O A)) :
    replay I world schema cache vs =
      (project world schema vs).bind (DerivationGraph.replayFrom I cache) := by
  induction vs generalizing cache with
  | nil => rfl
  | cons v vs ih =>
    cases ok : v.licensed world schema with
    | false => simp [replay, project, ok]
    | true =>
      simp only [replay, project, ok, ite_true, step_eq]
      cases tail : project world schema vs <;>
        cases next : v.erase.replay I cache <;>
        simp_all [DerivationGraph.replayFrom, Option.bind, bind]

def Earlier : Nat → List (Vertex K J W O A) → Prop
  | _, [] => True
  | n, v :: vs => (∀ i ∈ parents v.ports, i < n) ∧ Earlier (n+1) vs

/-- Proof ports always descend in the chronological order. Search ports are
unrestricted, even when they connect two of the same proof vertices. -/
theorem earlier_of_replay {cache out : Array J} {vs : List (Vertex K J I.W O A)}
    (ok : replay I world schema cache vs = some out) : Earlier cache.size vs := by
  induction vs generalizing cache with
  | nil => trivial
  | cons v vs ih =>
    cases licensed : v.licensed world schema with
    | false => simp [replay, licensed] at ok
    | true =>
      simp only [replay, licensed, ite_true, step_eq] at ok
      obtain ⟨mid, stepOK, rest⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨ps, found, _, rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff ..).mp stepOK
      exact ⟨DerivationGraph.lookupPremises_indices_lt found, by simpa using ih rest⟩

section ScopedWalk
open PresentationTransport
variable {T : Scoped.Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]

/-- Running the scoped walk obtained from the proof projection agrees with
the streaming metagraph evaluator, including failure to resolve an address. -/
theorem scoped_walk (lib : List (Scoped.Sequent T)) (k : K)
    (s : Schema (Scoped.Sequent T) (Scoped.Metagraph.interface lib).W A)
    (c : Array (Scoped.Sequent T))
    (vs : List (Vertex K (Scoped.Sequent T) (Scoped.Metagraph.interface lib).W O A)) :
    let i := Scoped.Metagraph.interface lib
    ((project k s vs).bind (encodeGraph i c)).bind (run (P := ofWitness i) [] c.toList) =
      (replay i k s c vs).map Array.toList := by
  dsimp only
  rw [projection_triangle (Scoped.Metagraph.interface lib) k s c vs]
  cases h : project k s vs with
  | none => rfl
  | some ns => exact replay_encoded_graph (Scoped.Metagraph.interface lib) c ns

end ScopedWalk
end Mettapedia.Logic.TierZero.MetagraphReplay
