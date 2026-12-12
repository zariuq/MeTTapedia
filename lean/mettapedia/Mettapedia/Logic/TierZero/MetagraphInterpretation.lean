module

public import Mettapedia.Logic.TierZero.MetagraphReplay

/-! # Interpretations of witnessed metagraphs

Translation can act on theory keys, judgments, witnesses, origins and evidence.
Occurrence addresses have the same meaning on both routes. Reflection of
rejected graphs requires that wrong worlds and evidence cannot collapse, and
that the target rule checker reflects the submitted source witness. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.MetagraphReplay
open Mettapedia.Logic

structure Interpretation (K J W O A : Type*) (L H X P B : Type*) where
  world : K → L
  claim : J → H
  witness : W → X
  origin : O → P
  evidence : A → B

namespace Interpretation
variable {K J W O A L H X P B : Type*} (f : Interpretation K J W O A L H X P B)

def mapPort : Port A → Port B
  | .premise n => .premise n
  | .evidence a => .evidence (f.evidence a)
  | .alternative n => .alternative n

def mapVertex (v : Vertex K J W O A) : Vertex L H X P B :=
  ⟨f.world v.world,f.claim v.conclusion,f.witness v.witness,f.origin v.origin,v.ports.map f.mapPort⟩

def mapNode (n : Node J W O) : Node H X P :=
  ⟨f.claim n.conclusion,f.witness n.witness,n.parents,f.origin n.origin⟩

def comp {K' J' W' O' A' : Type*} (g : Interpretation L H X P B K' J' W' O' A') :
    Interpretation K J W O A K' J' W' O' A' :=
  ⟨g.world ∘ f.world,g.claim ∘ f.claim,g.witness ∘ f.witness,g.origin ∘ f.origin,g.evidence ∘ f.evidence⟩

theorem vertex_comp {K' J' W' O' A' : Type*} (g : Interpretation L H X P B K' J' W' O' A')
    (v : Vertex K J W O A) : (f.comp g).mapVertex v = g.mapVertex (f.mapVertex v) := by
  have onPort (a : Port A) : (f.comp g).mapPort a = g.mapPort (f.mapPort a) := by cases a <;> rfl
  simp [mapVertex,comp,List.map_map,Function.comp_def]
  intro a _; exact onPort a

theorem parents_map (ports : List (Port A)) : parents (ports.map f.mapPort) = parents ports := by
  induction ports with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [mapPort,parents,List.filterMap_map] at ih ⊢ <;> exact ih

theorem annotations_map (ports : List (Port A)) :
    annotations (ports.map f.mapPort) = (annotations ports).map f.evidence := by
  induction ports with
  | nil => rfl
  | cons p ps ih => cases p <;> simp [mapPort,annotations,List.filterMap_map] at ih ⊢ <;> exact ih

theorem erase_map (v : Vertex K J W O A) : (f.mapVertex v).erase = f.mapNode v.erase := by
  simp [mapVertex,Vertex.erase,mapNode,f.parents_map]

theorem lookup_map (c : Array J) (js : List Nat) :
    DerivationGraph.lookupPremises (c.map f.claim) js =
      (DerivationGraph.lookupPremises c js).map (List.map f.claim) := by
  induction js with
  | nil => rfl
  | cons i is ih =>
    cases h : c[i]? <;> cases t : DerivationGraph.lookupPremises c is <;>
      simp [DerivationGraph.lookupPremises,ih,h,t,Option.bind]

variable {r : List J → J → Prop} {q : List H → H → Prop}
variable (I : RuleWitness r) (Q : RuleWitness q)
variable (g : Interpretation K J I.W O A L H Q.W P B)
variable [DecidableEq K] [DecidableEq L] [DecidableEq A] [DecidableEq B]
variable (s : Schema J I.W A) (t : Schema H Q.W B)

abbrev Compatible := ∀ w j, t (g.witness w) (g.claim j) = (s w j).map g.evidence

theorem license_image (schema : Compatible I Q g s t) (k : K) (v : Vertex K J I.W O A)
    (ok : v.licensed k s = true) : (g.mapVertex v).licensed (g.world k) t = true := by
  obtain ⟨world,marks⟩ := of_decide_eq_true ok
  exact decide_eq_true ⟨congrArg _ world,by simp [mapVertex,g.annotations_map,marks,schema]⟩

theorem license_iff (schema : Compatible I Q g s t) (world : Function.Injective g.world)
    (marks : Function.Injective g.evidence) (k : K) (v : Vertex K J I.W O A) :
    (g.mapVertex v).licensed (g.world k) t = v.licensed k s := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro h
    obtain ⟨w,m⟩ := of_decide_eq_true h
    change annotations (v.ports.map g.mapPort) = t (g.witness v.witness) (g.claim v.conclusion) at m
    rw [g.annotations_map,schema] at m
    exact decide_eq_true ⟨world w,List.map_injective_iff.mpr marks m⟩
  · exact license_image I Q g s t schema k v

omit [DecidableEq K] [DecidableEq L] [DecidableEq A] [DecidableEq B] in
theorem node_image (rules : ∀ w ps j, I.isInstance w ps j = true →
    Q.isInstance (g.witness w) (ps.map g.claim) (g.claim j) = true)
    (rs : List (Node J I.W O)) (before after : Array J)
    (ok : DerivationGraph.replayFrom I before rs = some after) :
    DerivationGraph.replayFrom Q (before.map g.claim) (rs.map g.mapNode) = some (after.map g.claim) := by
  induction rs generalizing before with
  | nil => cases ok; rfl
  | cons n ns ih =>
    obtain ⟨_,head,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ps,found,checked,rfl⟩ := (DerivationGraph.Node.replay_eq_some_iff ..).mp head
    simpa [mapNode,DerivationGraph.replayFrom,DerivationGraph.Node.replay,g.lookup_map,found,
      rules _ _ _ checked,Option.bind] using ih (before.push n.conclusion) tail

/-- If the witness test is exact on its image, both paths give the same cache or
refusal, including malformed disconnected rows, duplicated citations and cycles. -/
theorem replay_square (schema : Compatible I Q g s t) (world : Function.Injective g.world)
    (marks : Function.Injective g.evidence)
    (rules : ∀ w ps j, Q.isInstance (g.witness w) (ps.map g.claim) (g.claim j) = I.isInstance w ps j)
    (k : K) (before : Array J) (vs : List (Vertex K J I.W O A)) :
    replay Q (g.world k) t (before.map g.claim) (vs.map g.mapVertex) =
      (replay I k s before vs).map (Array.map g.claim) := by
  induction vs generalizing before with
  | nil => rfl
  | cons v vs ih =>
    have gate := license_iff I Q g s t schema world marks k v
    cases checked : v.licensed k s with
    | false => simp [replay,gate,checked]
    | true =>
      simp only [List.map_cons,replay,gate,checked,↓reduceIte,step_eq,g.erase_map]
      cases found : DerivationGraph.lookupPremises before v.erase.parents with
      | none => simp [mapNode,DerivationGraph.Node.replay,g.lookup_map,found,Option.bind]
      | some ps =>
        change DerivationGraph.lookupPremises before (parents v.ports) = some ps at found
        cases valid : I.isInstance v.witness ps v.conclusion with
        | false =>
          simp [mapNode,Vertex.erase,DerivationGraph.Node.replay,g.lookup_map,found,rules,valid,Option.bind]
        | true =>
          simpa [mapNode,Vertex.erase,DerivationGraph.Node.replay,g.lookup_map,found,rules,valid,Option.bind]
            using ih (before.push v.conclusion)

end Interpretation
end Mettapedia.Logic.TierZero.MetagraphReplay
