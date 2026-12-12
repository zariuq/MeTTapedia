module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompletenessCertificate

/-! # Source-only completeness of the fixed-world HOL certificate compiler

An independently accepted finite source certificate whose syntax is formed in
the selected vocabulary constructs its own checked native image. In
particular, the theorem does not require the executable static linker or any
native proof instruction to have succeeded in advance. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight Mettapedia.Logic.DerivationGraph
open HOLNativeTermGraph HOLNativeInference Compiler

structure SourceDomain (v : Vocabulary) (ms : Array Sequent) (c : Theorem) (cert : ProofSystem.Certificate)
    (ops : Builtins) : Prop where
  vocabulary : v.builtins = some ops
  grants : ms.toList.Nodup
  grantForms : ∀ q ∈ ms.toList, GrantForm v ops q
  claim : ClaimForm v ops ms c
  journal : ∀ r ∈ cert.1, RequestForm v ops ms r.witness ∧ ClaimForm v ops ms r.conclusion

private theorem author_empty (v : Vocabulary) (formed : v.builtins = some ops) : Author v {ops := ops} := by
  have roles := Roles.of_vocabulary formed
  have different : ops.fnOp ≠ ops.boolOp := by
    intro same
    have left := roles.fn
    have right := roles.boolean
    change v.operators.findIdx? (TypeOp.same · TypeOp.function) = some ops.fnOp at left
    change v.operators.findIdx? (TypeOp.same · TypeOp.bool) = some ops.boolOp at right
    rw [same] at left
    obtain ⟨_,f,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp left
    obtain ⟨_,b,_⟩ := Array.findIdx?_eq_some_iff_getElem.mp right
    have impossible := ((TypeOp.same_eq_true_iff ..).mp f).symm.trans ((TypeOp.same_eq_true_iff ..).mp b)
    exact (by decide : "->" ≠ "bool") (congrArg Name.component (TypeOp.mk.inj impossible).1)
  exact ⟨healthy_empty _ different,by simp [checkTypeKeys,different],roles,by simp,HOLNativeAuthoredAdmission.Formation.empty _ different⟩

private theorem granted_booleans {v g ms gs} (roles : Roles v g) (granted : Granted v g ms gs)
    (size : gs.size = ms.size) (form : ∀ q ∈ ms.toList, q.concl.IsBool) : gs.all (isBoolean g) = true := by
  apply Array.all_eq_true.mpr
  intro i hi
  have bound : i < ms.size := size ▸ hi
  have read := Array.getElem?_eq_getElem (xs := ms) bound
  obtain ⟨j,seen,⟨value⟩⟩ := granted i _ read
  have found : gs[i] = j := (Array.getElem?_eq_some_iff.mp seen).2
  rw [found]
  exact value.isBoolean roles (form _ (by simp))

/-- Proof-relevant intermediate observations are retained beside the checked
program, including unreachable submitted rows. -/
structure AuthoredImage (v : Vocabulary) (ms : Array Sequent) (claim : Theorem) (cert : ProofSystem.Certificate) where
  linked : Link.Checked v ms cert
  author : Author v linked.image.graph
  emitted : List.Forall₂ (Emitted v linked.image.graph ms linked.image.grants) linked.image.events cert.1
  expectation : Exact v linked.image.graph ms linked.image.expected claim
  grantsLength : linked.image.grants.size = ms.size
  grantRows : linked.image.grants.all (isBoolean linked.image.graph) = true
  grantMeaning : Granted v linked.image.graph ms linked.image.grants

private theorem links (rows : List.Forall₂ (Emitted v g ms gs) es rs) :
    List.Forall₂ (RowLink v g ms gs) (es.map Event.code) rs := by
  induction rows with
  | nil => exact .nil
  | cons h _ ih => exact .cons h.link ih

theorem compile_complete {v ms claim cert ops} {policy : AxiomPolicy} [DecidablePred policy]
    (domain : SourceDomain v ms claim cert ops)
    (source : (ProofSystem.checker policy).check claim cert = true) :
    ∃ x : AuthoredImage v ms claim cert, Compiler.compile v ms claim cert = some x.linked.image := by
  obtain ⟨final,history,root⟩ := (ProofSystem.checker_check_iff policy ..).mp source
  let initial : Graph := {ops := ops}
  have start : Author v initial := author_empty _ domain.vocabulary
  obtain ⟨gs,g,rg,ag,eg,authority,grantsLen⟩ := emit_grants start ms domain.grantForms
  have roles : g.ops = ops := eg.graph.ops.symm
  obtain ⟨es,h,re,ah,eh,formed⟩ := emit_events ag authority cert.1 (roles.symm ▸ domain.journal) history
  have rhs : ops = h.ops := (eg.trans eh).graph.ops
  obtain ⟨p,out,rp,ao,eo,expectation⟩ := emit_observation ah (rhs ▸ domain.claim)
  let img : Image := ⟨out,gs.toArray,es,cert.2,p⟩
  have all : List.Forall₂ (Emitted v out ms gs.toArray) es cert.1 := formed.imp (fun _ _ x => x.later eo)
  have link := links all
  let checked : Link.Checked v ms cert := ⟨img,ao.roles,ao.healthy,ao.keys,link,rfl⟩
  have authorized := authority.later (eh.graph.trans eo.graph)
  have slots : gs.toArray.size = ms.size := by simpa using grantsLen
  refine ⟨⟨checked,ao,all,expectation,slots,granted_booleans ao.roles authorized slots
    (fun q mem => (domain.grantForms q mem).2.1),authorized⟩,?_⟩
  simp only [StateT.run] at rg re rp
  change Compiler.compile v ms claim cert = some img
  simp [Compiler.compile,domain.vocabulary,domain.grants,StateT.run,bind,StateT.bind,pure,StateT.pure,guard,
    ← (show initial = {ops := ops} from rfl),rg,re,rp,img]

/-- Every independently admitted receipt history in the selected source
domain runs through all three native presentations, with its exact proof
origin and premise occurrences. -/
theorem source_triangle {v ms claim cert ops} {policy : AxiomPolicy} [DecidablePred policy]
    (domain : SourceDomain v ms claim cert ops) (source : (ProofSystem.checker policy).check claim cert = true) :
    ∃ (img : Image) (out : State) (p : Parts), Compiler.compile v ms claim cert = some img ∧
      runDAG img.grants ⟨img.graph,#[],#[]⟩ (img.events.map Event.code) = some out ∧
      runFlat img.grants ((img.events.map Event.code).map Instruction.rule).toArray ⟨img.graph,#[],#[]⟩
        (Link.flatTape 0 (img.events.map Event.code)) = some out ∧
      runFrames img.grants ⟨img.graph,#[],#[]⟩ ((img.events.map Event.code).flatMap frameBlock) = some out ∧
      view out img.root = some p ∧ Exact v out.graph ms p claim ∧ identityOf out = img.events.map Event.code := by
  obtain ⟨x,emitted⟩ := compile_complete domain source
  obtain ⟨out,p,dag,flat,frames,read,th,origins⟩ := x.linked.transport source
  exact ⟨x.linked.image,out,p,emitted,dag,flat,frames,read,th,origins⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeCompleteness
