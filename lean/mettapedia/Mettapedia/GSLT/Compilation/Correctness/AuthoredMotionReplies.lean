module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredMotionSites

/-!
# The child proofs of an operational observation

A movement can use one request several times. Read the actual ordered
children of its return tree. First come the choices supplied by the
caller, then the conversions. A local tuple from the ambient relation
has no child. Every other reply retains its exact input and output and
its own proof, even for equal requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.TypeTheory.JudgmentDerivation (Derivation)
open JudgmentCalls (Tree returns emit)
open JointDerivation (System Goal Reply)
open RelationReads (Use)

namespace JointDerivation.System

variable {C J I L : Type} (G : System C J I L)

private theorem emitted {S : TypeTheory.JudgmentDerivation.Signature.{0}}
    (A : JudgmentCalls.Layout S) {j : S.Judgment} (r : S.Rule j) (cs : List (Tree S)) :
    returns A j (.node j r cs) ↔
      ∃ ds : ∀ i, Derivation S (S.hypothesis r i),
        (List.ofFn fun i => emit A (ds (A.port r i))) = cs := by
  constructor
  · intro h
    obtain ⟨d,out,_⟩ := (JudgmentCalls.returns_iff _ _ _).mp h
    cases d with
    | node rule children =>
      rw [JudgmentCalls.emit_node] at out
      obtain ⟨_,same,shape⟩ := Tree.node.inj out
      obtain rfl := eq_of_heq same
      exact ⟨children,shape⟩
  · rintro ⟨ds,rfl⟩
    exact (JudgmentCalls.returns_iff _ _ _).mpr
      ⟨.node r ds,rfl,fun _ e => JudgmentCalls.emit_injective _ e⟩

theorem returned_node {q : Goal C J} (r : G.Rule q) (cs : List (Tree G.signature)) :
    returns G.layout q (.node q r cs) ↔ List.Forall₂ (returns G.layout) r.body cs := by
  refine (emitted G.layout (j := q) r cs).trans ?_
  constructor
  · rintro ⟨children,rfl⟩
    refine List.forall₂_iff_get.mpr ⟨List.length_ofFn.symm,?_⟩
    intro i left right
    simp only [List.get_eq_getElem,List.getElem_ofFn]
    let sub := children (G.layout.port r ⟨i,left⟩)
    exact (G.replay_iff _ _).mpr ⟨sub,rfl,fun _ e => JudgmentCalls.emit_injective _ e⟩
  · intro paired
    obtain ⟨len,atPort⟩ := List.forall₂_iff_get.mp paired
    have witnesses (i : Fin r.body.length) :
        ∃ d : Derivation G.signature (r.body.get i), emit G.layout d = cs.get (i.cast len) :=
      ((G.replay_iff _ _).mp (atPort i.val i.isLt (i.cast len).isLt)).exists
    choose ds produced using witnesses
    refine ⟨ds,List.ext_getElem (List.length_ofFn.trans len) ?_⟩
    intro i left right
    rw [List.getElem_ofFn]
    exact produced ⟨i,right.trans_eq len.symm⟩

def requested : List Use → List (Option J) → List (Use × J)
  | u :: us,some j :: js => (u,j) :: requested us js
  | _ :: us,none :: js => requested us js
  | _,_ => []

variable {G} {γ : C}

private theorem selected {us : List Use} {js : List (Option J)}
    (choices : List.Forall₂ (G.citation γ) us js) (tail : List (Goal C J))
    (cs : List (Tree G.signature)) :
    List.Forall₂ (returns G.layout) ((js.filterMap id).map Goal.claim ++ tail) cs ↔
      ∃ rs : List (Reply G γ), ∃ rest,
        rs.map (fun r => (r.use,r.goal)) = requested us js ∧
        cs = rs.map Reply.tree ++ rest ∧ List.Forall₂ (returns G.layout) tail rest := by
  induction choices generalizing cs with
  | nil =>
    constructor
    · exact fun h => ⟨[],cs,rfl,rfl,h⟩
    · rintro ⟨_ | ⟨r,rs⟩,rest,recorded,rfl,ok⟩
      · exact ok
      · contradiction
  | @cons u j us js citation _ ih =>
    cases j with
    | none => exact ih cs
    | some j =>
      constructor
      · intro all
        cases all with
        | @cons _ tree _ more proved tailProof =>
          obtain ⟨rs,rest,seen,rfl,done⟩ := (ih more).mp tailProof
          exact ⟨⟨⟨u,j,citation⟩,tree,proved⟩ :: rs,rest,
            congrArg ((u,j) :: ·) seen,rfl,done⟩
      · rintro ⟨_ | ⟨r,rs⟩,rest,recorded,rfl,ok⟩
        · contradiction
        · obtain ⟨head,seen⟩ := List.cons.inj recorded
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj head
          exact .cons r.returned ((ih _).mpr ⟨rs,rest,seen,rfl,ok⟩)

def Links.justified {p : ConversionReads.Ports} (links : G.Links γ p)
    (cs : List (Tree G.signature)) : Prop :=
  ∃ rs : List (Reply G γ), ∃ rest,
    rs.map (fun r => (r.use,r.goal)) = requested p.queries links.choices ∧
    cs = rs.map Reply.tree ++ rest ∧
      List.Forall₂ (returns G.layout) (p.equalities.map fun ab => .equal γ ab.1 ab.2) rest

theorem Links.justified_iff {p : ConversionReads.Ports} (links : G.Links γ p)
    (cs : List (Tree G.signature)) :
    List.Forall₂ (returns G.layout) links.body cs ↔ links.justified cs :=
  selected links.valid _ cs

theorem contraction_replies {p : ConversionReads.Ports} {s w t}
    (root : ConversionReads.Root (G.language γ) s w t p) (links : G.Links γ p)
    (cs : List (Tree G.signature)) :
    returns G.layout (.contract γ s w t) (.node (.contract γ s w t) (.contraction root links) cs) ↔
      links.justified cs :=
  (G.returned_node (.contraction root links) cs).trans (links.justified_iff cs)

theorem equation_replies {p : ConversionReads.Ports} {s t}
    (edge : ConversionReads.Edge (G.language γ) s t p) (links : G.Links γ p)
    (cs : List (Tree G.signature)) :
    returns G.layout (.equal γ s t) (.node (.equal γ s t) (.equation edge links) cs) ↔
      links.justified cs :=
  (G.returned_node (.equation edge links) cs).trans (links.justified_iff cs)

/-- A batch can be annotated by actual proofs without altering a
single answer or its position. The property can inspect the whole
provider, including the conditional equality it induces. -/
theorem batches (test : (G.supply G.established γ).Batch → Prop) :
    (∃ rs : List (Reply G γ), test (Reply.batch rs)) ↔ ∃ b, test b := by
  constructor
  · exact fun ⟨rs,h⟩ => ⟨Reply.batch rs,h⟩
  · rintro ⟨b,h⟩
    obtain ⟨rs,same⟩ := Reply.obtain_replies b
    have eq : Reply.batch rs = b := by
      cases b
      cases same
      rfl
    exact ⟨rs,eq.symm ▸ h⟩

#print axioms batches
#print axioms returned_node
#print axioms contraction_replies
#print axioms equation_replies

end JointDerivation.System

namespace AuthoredMotion.Program

open DependentJudgments

variable (P : Program) (host : LanguageDef.Source) (env : Engine.RelationEnv) (γ : P.Caller)

theorem actual (r : Reply (P.joint host env) γ) :
    (∀ a ∈ r.use.result, a.isGroundAt γ.depth) ∧
    (∃ j : Call P.ordinary.judgments γ.depth,
      readCall P.ordinary.entry P.ordinary.judgments (fun _ => none)
        ⟨r.use.relation,r.use.result⟩ = some j ∧
        Request.mk γ.depth γ.context γ.assumptions j = r.goal) ∧
    Valid P.ordinary.entry r.goal.guards ∧ P.Derives host env r.goal ∧
    ∃! d : Derivation (P.joint host env).signature (.claim r.goal),
      emit (P.joint host env).layout d = r.tree := by
  obtain ⟨scope,issued⟩ := (Guards.request_iff γ r.use r.goal).mp r.issued
  have proof := (P.claim_valid host env r.goal).mp
    (((P.joint host env).answers_iff _).mp ⟨_,r.returned⟩)
  exact ⟨scope,issued,P.subject host env proof,proof,r.unique⟩

#print axioms actual

end AuthoredMotion.Program

end Mettapedia.GSLT.Compilation.Correctness
