module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeDeclarations
public import Mettapedia.Languages.HOLLight.TypeMatching
public meta import Mettapedia.Languages.HOLLight.TypeMatching
public import Mettapedia.Languages.HOLLight.ProofSystem
public meta import Mettapedia.Languages.HOLLight.ProofSystem
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeCheckedHealth
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement
public meta import Mettapedia.Logic.TierZero.Adequacy.HOLNativeInferenceRefinement

/-! # Registered formation of a native HOL primitive occurrence

The current declaration table types the actual graph slots in use. Every
explicit INST and INST_TYPE maplet is inspected, including shadowed and
unused entries. A successful primitive and genuine prior source receipts
yield a checked registered proof command under that very theory context. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredPrimitive
open Mettapedia.Logic Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight
open Mettapedia.Languages.OpenTheory.SignatureFormation Mettapedia.Languages.HOLLight.DefinitionAdapters
open HOLNativeDeclarations HOLNativeTermGraph HOLNativeSignature HOLNativeInference

structure Bank (dt : DeclTable) (ctx : TheoryContext) (w : Symbols) (g : Graph) : Prop where
  sync : TableSync dt ctx g w.operator w.constant w.type
  licensed : GraphLicensed dt.registry ctx.signature g w.operator w.constant w.type
  model : TypeModel g w.operator w.type
  checked : ∃ summaries, checkTerms g = some summaries

theorem Bank.order (b : Bank dt ctx w g) : TypeOrder g := by
  obtain ⟨_,good⟩ := b.checked
  exact (checkTerms_spec good).2.1

theorem Bank.type_formed (b : Bank dt ctx w g) (live : i < g.types.size) : TypeFormed ctx.signature (w.type i) :=
  licensed_types b.sync.interprets b.model b.order b.licensed.types (Array.getElem?_eq_getElem live)

theorem Bank.located (b : Bank dt ctx w g) (term : Located w.type w.constant g scope i t) :
    AnnotationsFormed ctx.signature t :=
  located_annotationsFormed b.sync.interprets b.model b.order b.licensed term

private def annotation : TermKey → Option Id
  | .const _ ty | .free _ ty | .bound _ ty | .lam ty _ => some ty
  | .app _ _ => none

private theorem slot_live (b : Bank dt ctx w g) (read : keyAt? g i = some k) (touch : annotation k = some d) :
    d < g.types.size := by
  obtain ⟨_,cold⟩ := b.checked
  have healthy := (HOLNativeCompleteness.checked_healthy cold).1
  obtain ⟨r,rr,key⟩ := Option.map_eq_some_iff.mp read
  subst k
  have formed := healthy.rows i r rr
  have live := HOLNativeCompleteness.type_live formed
  cases formed with
  | free | const | bound => simp [annotation] at touch; simpa [← touch] using live
  | app => simp [annotation] at touch
  | lam dm body ty br arr =>
    change some dm = some d at touch
    cases Option.some.inj touch
    exact lt_trans (b.order _ _ _ arr _ List.mem_cons_self) live

/-- Declaration formation depends on all annotations; it can also be inspected
inside an open term template before a proof occurrence is published. -/
theorem Bank.term_formed (b : Bank dt ctx w g) (term : TermAt w.type w.constant g i t) :
    AnnotationsFormed ctx.signature t := by
  induction term with
  | const read => exact b.located (scope := []) (.const read (slot_live b read rfl))
  | free read => exact b.located (scope := []) (.free read (slot_live b read rfl))
  | bound => exact .bound _
  | app _ _ _ f x => exact .app f x
  | lam read _ body => exact .abs (b.type_formed (slot_live b read rfl)) body

theorem output_formed (b : Bank dt ctx w g) (obs : Represents w g allowed p th) : TheoremFormed ctx.signature th := by
  refine ⟨⟨b.term_formed obs.conclusion,?_⟩,?_⟩
  · intro t member
    obtain ⟨_,_,read⟩ := (obs.hypotheses _).mp member
    exact b.term_formed read
  · intro s member
    obtain ⟨_,_,empty,id,slot,read⟩ := (obs.support _).mp member
    exact ⟨b.term_formed read,by simp [empty]⟩

private theorem allTerms (bank : Bank dt ctx w g)
    (maps : TermInstantiation.MapletsAt g w.type w.constant es entries) :
    ∀ t ∈ entries.flatMap (fun entry => [entry.1.canonical.term,entry.2.toDB []]), AnnotationsFormed ctx.signature t := by
  induction maps with
  | nil => simp
  | @cons r k name ty c es entries key live value same rest ih =>
    intro t member
    simp only [List.flatMap_cons,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at member
    rcases member with (rfl | rfl) | previous
    · exact bank.located value
    · simpa [SourceTerm.toDB,boundIndex] using (AnnotationsFormed.free (sourceVar := ⟨name,w.type ty⟩) (bank.type_formed live))
    · exact ih _ previous

private theorem type_bounds {g out : Graph} {es : Maplets} {ps : List Parts} {q : Parts}
    (ran : fireWith graphBinding allowed g (.instType es) ps = some (out,q)) : validTypeMap g es = true := by
  cases ps <;> try contradiction
  rename_i x xs
  cases xs <;> try contradiction
  obtain ⟨⟨_,_⟩,step,_⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp step
  obtain ⟨_,valid,_⟩ := Option.bind_eq_some_iff.mp tail
  exact SummaryChecker.guard_true valid

private theorem binder_live {g out : Graph} {ps : List Parts} {q : Parts}
    (ran : fireWith graphBinding allowed g (.abs n ty) ps = some (out,q)) : ty < g.types.size := by
  cases ps <;> try contradiction
  rename_i x xs
  cases xs <;> try contradiction
  obtain ⟨_,_,a⟩ := Option.bind_eq_some_iff.mp ran
  obtain ⟨⟨_,_⟩,_,b⟩ := Option.bind_eq_some_iff.mp a
  obtain ⟨⟨_,_⟩,closed,_⟩ := Option.bind_eq_some_iff.mp b
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp closed
  obtain ⟨_,formed,_⟩ := Option.bind_eq_some_iff.mp tail
  exact closeBody_live formed

theorem arguments_formed (b : Bank dt ctx w g) (names : NamedWF g w.type w.constant)
    (source : SourceOf w g allowed op (.inference req))
    (ran : fireWith graphBinding allowed g op ps = some (out,p)) : InferenceFormation.Formed ctx.signature req := by
  cases source with
  | refl read | assume read =>
    simpa [InferenceFormation.Formed,InferenceFormation.types,InferenceFormation.terms] using b.term_formed read
  | trans | mkComb | eqMp | deductAntisym => simp [InferenceFormation.Formed,InferenceFormation.types,InferenceFormation.terms]
  | abs => simpa [InferenceFormation.Formed,InferenceFormation.types,InferenceFormation.terms] using b.type_formed (binder_live ran)
  | beta s witness =>
    obtain ⟨node,row⟩ := witness.row
    obtain ⟨actual,nm,canonical⟩ := names _ _ row
    have same := nm.unique witness
    simpa [InferenceFormation.Formed,InferenceFormation.types,InferenceFormation.terms,CheckedSourceTerm.canonical,same] using b.term_formed canonical
  | inst p maps =>
    simpa [InferenceFormation.Formed,InferenceFormation.types,InferenceFormation.terms] using allTerms b maps
  | instType es input =>
    have valid := type_bounds ran
    refine ⟨?_,by simp [InferenceFormation.terms]⟩
    intro t m
    obtain ⟨⟨r,k⟩,entry,part⟩ := List.mem_flatMap.mp m
    obtain ⟨⟨a,d⟩,hit,key⟩ := List.mem_map.mp entry
    cases key
    have both : a < g.types.size ∧ d < g.types.size := by simpa using List.all_eq_true.mp valid _ hit
    rcases (by simpa using part : t = w.type a ∨ t = w.type d) with rfl | rfl
    · exact b.type_formed both.1
    · exact b.type_formed both.2

/-- Source export computes the concrete simultaneous type substitution for
each constant occurrence. Native dispatch continues to operate on graph IDs. -/
def matchingWitnesses (sig : Signature) : InstanceWitnesses := fun c actual =>
  ((sig.constants c).bind fun schema => TypeMatching.matchType schema actual TypeSubst.empty).getD TypeSubst.empty

theorem matchingWitnesses_realize (sig : Signature) (c : Const) (ty : Ty) (available : ConstantInstance sig c ty) :
    constantInstanceB sig (matchingWitnesses sig) c ty = true := by
  have represented := available
  obtain ⟨schema,_,lookup,_⟩ := represented
  obtain ⟨sub,found⟩ := (TypeMatching.constant_admission_iff sig c schema ty lookup).mpr available
  simp [constantInstanceB,matchingWitnesses,lookup,found,TypeMatching.matchType_instantiates found]

theorem check_registered_receipt (policy : AxiomPolicy) [DecidablePred policy] (ctx : TheoryContext)
    (cache : Array Theorem) (node : ProofExecution.Receipt)
    (lookup : DerivationGraph.lookupPremises cache node.parents = some node.witness.premises)
    (source : node.witness.check policy = some node.conclusion)
    (formed : ∀ r, node.witness = .inference r → InferenceFormation.Formed ctx.signature r)
    (output : TheoremFormed ctx.signature node.conclusion) :
    (ProofExecution.Registered.Command.proof node (matchingWitnesses ctx.signature)).check policy ctx cache =
      some ⟨ctx,[node.conclusion]⟩ := by
  have replay : node.replay (ruleWitness policy) cache = some (cache.push node.conclusion) :=
    (ProofSystem.node_replay_iff policy ..).mpr ⟨lookup,source,rfl⟩
  have args : ProofExecution.Registered.requestFormedB ctx.signature (matchingWitnesses ctx.signature) node.witness = true := by
    cases req : node.witness with
    | «axiom» => rfl
    | inference r => exact InferenceFormation.check_complete ctx.signature _ (matchingWitnesses_realize _) (formed r req)
  have th := theoremFormedB_complete ctx.signature _ (matchingWitnesses_realize _) output
  simp [ProofExecution.Registered.Command.check,replay,args,th]

/-- A native dispatch with synchronized input/output banks issues a real
registered proof command, with the original ordered citations and origin.
The returned instance witnesses pass the registered stock checker. -/
theorem registered_firing {dt ctx w g out allowed op ps logical p} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Bank dt ctx w g) (after : Bank dt ctx w out) (stages : CheckedStages w g op ps out)
    (grants : ∀ i s, GrantAt w g allowed i s → policy s)
    (old : List.Forall₂ (Input w g allowed) ps logical)
    (ran : fireWith graphBinding allowed g op ps = some (out,p))
    (cache : Array Theorem) (parents : List Id) (origin : ProofExecution.Origin)
    (lookup : DerivationGraph.lookupPremises cache parents = some logical) :
    ∃ (req : RuleRequest) (th : Theorem) (witnesses : InstanceWitnesses),
      SourceOf w g allowed op req ∧ req.premises = logical ∧ Represents w out allowed p th ∧
      (∀ r, req = .inference r → InferenceFormation.Formed ctx.signature r) ∧ TheoremFormed ctx.signature th ∧
      (ProofExecution.Registered.Command.proof ⟨th,req,parents,origin⟩ witnesses).check policy ctx cache =
        some ⟨ctx,[th]⟩ := by
  obtain ⟨_,request,theoremOut,source,same,accepted,obs⟩ := fire_refines policy stages grants old ran
  have args : ∀ r, request = .inference r → InferenceFormation.Formed ctx.signature r := by
    rintro r rfl
    exact arguments_formed before stages.named source ran
  have result := output_formed after obs
  have verified := check_registered_receipt policy ctx cache ⟨theoremOut,request,parents,origin⟩
    (same.symm ▸ lookup) accepted args result
  exact ⟨request,theoremOut,matchingWitnesses ctx.signature,source,same,obs,args,result,verified⟩

/-- The receiving theory derives the exact source result, with a registered
receipt whose instance witness is computed from its selected signature. -/
theorem registered_issued {dt ctx w g out allowed op ps logical p} (policy : AxiomPolicy) [DecidablePred policy]
    (before : Bank dt ctx w g) (after : Bank dt ctx w out) (stages : CheckedStages w g op ps out)
    (grants : ∀ i s, GrantAt w g allowed i s → policy s)
    (old : List.Forall₂ (Input w g allowed) ps logical)
    (ran : fireWith graphBinding allowed g op ps = some (out,p))
    (cache : Array Theorem) (parents : List Id) (origin : ProofExecution.Origin)
    (lookup : DerivationGraph.lookupPremises cache parents = some logical)
    (earlier : ∀ t ∈ cache, TheoryDerives policy ctx t) :
    ∃ (req : RuleRequest) (th : Theorem), SourceOf w g allowed op req ∧ req.premises = logical ∧
      Represents w out allowed p th ∧ TheoremFormed ctx.signature th ∧ TheoryDerives policy ctx th ∧
      (ProofExecution.Registered.Command.proof ⟨th,req,parents,origin⟩ (matchingWitnesses ctx.signature)).check
        policy ctx cache = some ⟨ctx,[th]⟩ := by
  obtain ⟨_,req,th,source,same,accepted,obs⟩ := fire_refines policy stages grants old ran
  have args : ∀ r, req = .inference r → InferenceFormation.Formed ctx.signature r := by
    rintro r rfl; exact arguments_formed before stages.named source ran
  have formed := output_formed after obs
  have verified := check_registered_receipt policy ctx cache ⟨th,req,parents,origin⟩ (same.symm ▸ lookup)
    accepted args formed
  have derived := (ProofExecution.Registered.Command.check_sound policy ctx cache earlier verified).2 th List.mem_cons_self
  exact ⟨req,th,source,same,obs,formed,derived,verified⟩

section
open DefinitionAdapters.ContextControls

/-- A mismatched repeated type parameter and an undeclared, unused maplet
distinguish primitive proof acceptance from registered command admission. -/
private def registeredControls : Bool := (do
  let context := coreContext
  let sig := context.signature
  let witnesses := matchingWitnesses sig
  let same := constantInstanceB sig witnesses Const.equality (Ty.equality (Ty.function Ty.bool Ty.bool))
  let mixed := Ty.function Ty.bool (Ty.function (Ty.function Ty.bool Ty.bool) Ty.bool)
  let different := constantInstanceB sig witnesses Const.equality mixed
  let term := CanonicalTerm.free ⟨Name.global "p",Ty.bool⟩
  let refl := InferenceRequest.refl term
  let th ← refl.check
  let initial : ProofExecution.Receipt := ⟨th,.inference refl,[],("declared",0)⟩
  let issued := (ProofExecution.Registered.Command.proof initial witnesses).check emptyAxiomPolicy context #[]
  let alien := Ty.op (.mk (.global "absent") .undefined) []
  let substitution := InferenceRequest.instType [(alien,.var (.global "unused"))] th
  let out ← substitution.check
  let row : ProofExecution.Receipt := ⟨out,.inference substitution,[0],("unused",1)⟩
  let raw := row.replay (ruleWitness emptyAxiomPolicy) #[th]
  let registered := (ProofExecution.Registered.Command.proof row witnesses).check emptyAxiomPolicy context #[th]
  return same && !different && issued.isSome && raw.isSome && registered.isNone).getD false

#guard registeredControls
end

end Mettapedia.Logic.TierZero.Adequacy.HOLNativeRegisteredPrimitive
