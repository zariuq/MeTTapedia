module

public import Mettapedia.GSLT.Compilation.Correctness.SharedMovements

/-!
# Finite evidence for an indexed rewrite from its source

The source asks for the caller's context, the two full endpoint
judgments, and a typed scoped derivation with a finite supply of
derivable premises. Search enumerates the receipts, rule and premise
choices of the compiled program. Its answers retain the whole witness,
the selected formations and every supplied proof. A bounded miss has
no negative meaning.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.Computability.PrefixEnumeration (Enumeration)
open ModuleGrammar (Files Reader)
open DependentJudgments
open TypedFirings (visits)
open RelationReads (Use)

variable {files : Files Atom} (r : Reading files) (γ : r.Caller)

def replies : Enumeration r.Reply :=
  (Guards.uses.product (Listing.records r.language)).image
    (fun x => ⟨x.1,x.2⟩) (fun c => ⟨(c.use,c.proof),rfl⟩)

/-- One finite choice for the context and its ordered answers, a
receipt rank for each endpoint, and the level of the scoped search. -/
def choices : Enumeration (r.ScopeEvidence γ × List r.Reply × Nat × Nat × Nat) :=
  (Listing.receipts γ.requirements).product ((r.replies.lists).product
    (Enumeration.encodable (Nat × Nat × Nat)))

namespace ObjectProgram

variable {r γ} {a b : Term γ.depth} (p : r.ObjectProgram) (q : r.Boundary γ a b)
  (env : Engine.RelationEnv) (domain : Objects.Domain) (h : Objects.Advice)
  (s : Pattern)

def explore (rank : Nat) : List (Σ v : r.Supply γ, p.Event q env domain v s) :=
  match (r.choices γ).atRank rank with
  | none => []
  | some (e,ps,i,j,k) =>
    match r.submit γ e ps, Objects.search r.language.entry γ.context s a i with
    | some v,some x =>
      (p.moves q env domain v h x (fun cs => (Listing.receipts cs).atRank j) k).map
        (fun z => ⟨v,z⟩)
    | _,_ => []

theorem Event.discovered {v : r.Supply γ} (z : p.Event q env domain v s) :
    ∃ n, (⟨v,z⟩ : Σ v : r.Supply γ, p.Event q env domain v s) ∈ p.explore q env domain h s n := by
  obtain ⟨i,input⟩ := Objects.eventually _ _ _ _ z.input
  obtain ⟨j,k,found⟩ := Event.seen p q env domain v h z
  obtain ⟨n,here⟩ := (r.choices γ).reaches (v.context,v.answers,i,j,k)
  refine ⟨n,?_⟩
  simp only [explore,here,(v.supplied env).1,input]
  exact List.mem_map.mpr ⟨z,found k le_rfl,rfl⟩

variable (w : Witness) (t : Pattern) (data : List p.Offer)

def Source :=
  r.Ready γ ∧
  Objects.Admissible r.language.entry γ.context s a ∧
  Objects.Admissible r.language.entry γ.context t b ∧
  ∃ support : List Use, (∀ u ∈ support, r.grant γ u) ∧
    ∃ tr : TypedOccurrences.WithTyping.Trace (RelationReads.extend env support) p.signature p.sites
      (Objects.typing r.language.entry γ.context domain p.signature)
      q.context.reverse q.input q.output s w t,
      (visits tr).map ResolvedCollections.Visit.offer = data

theorem event_iff :
    (∃ (v : r.Supply γ) (z : p.Event q env domain v s),
      z.proof = w ∧ z.target = t ∧ z.data = data) ↔
      p.Source q env domain s w t data := by
  constructor
  · rintro ⟨v,z,rfl,rfl,rfl⟩
    exact ⟨v.ready,(Objects.formed_iff ..).mp ⟨z.input⟩,
      (Objects.formed_iff ..).mp ⟨z.output⟩,_,(r.batch γ _).mp ⟨v.answers,rfl,v.approved⟩,
      (p.exact_steps ..).mp z.checked⟩
  · rintro ⟨ready,start,finish,xs,authorized,step⟩
    obtain ⟨e,good⟩ := (r.submitted_iff γ).mpr ready
    obtain ⟨ps,rfl,answers⟩ := (r.batch γ _).mpr authorized
    obtain ⟨x⟩ := (Objects.formed_iff ..).mpr start
    obtain ⟨y⟩ := (Objects.formed_iff ..).mpr finish
    let v : r.Supply γ := ⟨e,good,ps,answers⟩
    exact ⟨v,⟨x,w,t,y,data,(p.exact_steps q env domain v s w t data).mpr step⟩,rfl,rfl,rfl⟩

theorem from_source (R : Reader) (input : Files String) :
    (∃ n tree, (tree,⟨files,r⟩) ∈ R.enumerate input choose n ∧
      r.objects = .ok p ∧ r.boundary γ a b = some q ∧
      ∃ k, ∃ z ∈ p.explore q env domain h s k,
        z.2.proof = w ∧ z.2.target = t ∧ z.2.data = data) ↔
      R.Parses input files ∧ p.Source q env domain s w t data := by
  rw [← p.event_iff,← r.issued]
  constructor
  · rintro ⟨n,tree,parsed,_,_,_,⟨v,z⟩,_,same⟩
    exact ⟨⟨n,tree,parsed⟩,v,z,same⟩
  · rintro ⟨⟨n,tree,parsed⟩,v,z,hits⟩
    obtain ⟨k,found⟩ := Event.discovered p q env domain h s z
    exact ⟨n,tree,parsed,r.objects_issued p,r.boundary_read γ a b q,k,_,found,hits⟩

#print axioms Event.discovered
#print axioms event_iff
#print axioms from_source


open RelationReads (Available reads image)

/-- The ordered sites recovered from the schematic witness are the
sites used by the typed machine. On the very same table and assignment
there is an execution by Transform firings. Each read is either inherited
from the ambient provider or justified by a named answer of this caller.
An equal answer may be cited at several distinct positions. -/
theorem Event.citations {v : r.Supply γ} (z : p.Event q env domain v s) :
    ∃ vs : List p.Visit, ∃ d : Witness,
      vs.map ResolvedCollections.Visit.offer = z.data ∧
      d.mapRules (TypedFirings.origin p.sites vs) = z.proof ∧
      (AuthoredStages.RuleObservations.positions d).mapM (fun i => vs[i]?) = some vs ∧
      let l := {p.signature with rewrites := vs.map p.sites.rule}
      let service := v.provider env
      ∃ trace : List (RelationReads.EventAt ⊥ service l),
        Relation.ReflTransGen (CallFirings.Move (CallConversion.compile ⊥ (image service l)))
          (⟨.call (.inl s),[]⟩,[]) (⟨.returned (ScopedPremiseCorrespondence.answer (d,z.target)),[]⟩,trace.reverse) ∧
        ∀ i : Fin (reads trace).length, let u := (reads trace).get i
          Available l env u ∨
            ∃ c ∈ v.answers, c.use = u ∧ ∃ request,
              r.request γ u = some request ∧ r.check request c.proof := by
  obtain ⟨vs,d,origin,called,same,order⟩ := Event.replayed p q env domain v z
  let l := {p.signature with rewrites := vs.map p.sites.rule}
  have accepted : Guards.readStep γ env l v.answers s d = some z.target :=
    (Guards.readStep_iff ..).mpr ⟨v.approved,(checkStep_eq_some_iff ..).mp called⟩
  obtain ⟨trace,ran,cited⟩ := Guards.every_citation γ env l accepted
  exact ⟨vs,d,origin,same,order,trace,(RelationReads.firings_iff _).mpr ran,cited⟩

/-- The selected applications also admit a single proof tree. It is
rooted at the actual rule, and the children follow the order of its
internal queries. -/
theorem Event.tree {v : r.Supply γ} (z : p.Event q env domain v s) :
    ∃ vs : List p.Visit,
      vs.map ResolvedCollections.Visit.offer = z.data ∧
      let l := {p.signature with rewrites := vs.map p.sites.rule}
      let pack : Guards.Package r.language := ⟨l,v.ready.1,⊥,env⟩
      ∃ proof : Guards.Evidence pack γ s z.target,
        proof.witness.mapRules (TypedFirings.origin p.sites vs) = z.proof ∧
        (AuthoredStages.RuleObservations.positions proof.witness).mapM (fun i => vs[i]?) = some vs ∧
        JudgmentCalls.returns (Guards.rules pack).layout (.step γ s z.target) proof.tree := by
  obtain ⟨vs,d,origin,called,same,order⟩ := Event.replayed p q env domain v z
  let l := {p.signature with rewrites := vs.map p.sites.rule}
  let pack : Guards.Package r.language := ⟨l,v.ready.1,⊥,env⟩
  have accepted : Guards.readStep γ env l v.answers s d = some z.target :=
    (Guards.readStep_iff ..).mpr ⟨v.approved,(checkStep_eq_some_iff ..).mp called⟩
  obtain ⟨proof,eq⟩ := (Guards.source_evidence γ (P := pack) rfl s d z.target).mp ⟨v.answers,accepted⟩
  exact ⟨vs,origin,proof,eq.symm ▸ same,by rw [eq]; exact order,proof.delivered⟩

#print axioms Event.citations
#print axioms Event.tree

end ObjectProgram

end Mettapedia.GSLT.Compilation.Correctness.SharedJudgments.Reading
