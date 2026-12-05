import Mettapedia.Logic.TierZero.Adequacy.HOLEnc
import Mettapedia.Languages.OpenTheory.DefinitionsCanary
import Mettapedia.Languages.OpenTheory.DerivedRulesEquality
import Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax
import Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualSubstitution

/-! Installation of the source-checked OpenTheory declarations in the HOL
presentation. Kernel rule instances observe an encoded sequent. The declaration
bundle retains the provenance and grant support of the source witness. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleDefinitions
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.Kernel2
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open ContextualPatterns (literal literalFields literal_inst)

mutual
  def schema : Ty → HolTy
    | .var n => .tyvar n.component
    | .op s as => .tyapp (opName s) (schemas as)
  def schemas : List Ty → List HolTy
    | [] => []
    | a :: as => schema a :: schemas as
end

private theorem literal_flds : ∀ xs : List Tm, (literalFields (flds xs) : TreePatFields Head Nat) = pflds (xs.map literal)
  | [] => rfl
  | t::ts => by simp [literalFields,flds,pflds,literal_flds ts]

private theorem literal_ex (xs : List Tm) : (literal (ex xs) : Pat) = pex (xs.map literal) := by
  simp [literal,ex,pex,literal_flds]

mutual
  private theorem schema_lit : ∀ t : Ty, (schema t).pat [] = literal (encTy t)
    | .var n => rfl
    | .op op as => by simp [schema,HolTy.pat,encTy,tyappT,tyappP,literal_ex,schema_list_lit as]; rfl
  private theorem schema_list_lit : ∀ ts : List Ty, HolTy.patList [] (schemas ts) = (encTys ts).map literal
    | [] => rfl
    | t :: ts => by simp [schemas,encTys,HolTy.patList,schema_lit t,schema_list_lit ts]
end

private theorem schema_inst (a : Ty) (σ : Subst Nat Tm) :
    (schema a).closed.inst σ = some (encTy a) := by rw [HolTy.closed,schema_lit,literal_inst]

private theorem const_inst (name : String) (p : Pat) {a : Tm} {σ : Subst Nat Tm} (h : p.inst σ = some a) :
    (constP name p).inst σ = some (constT name a) := by
  simp [constP,constT,pex,pflds,psym,pstr,TreePat.inst,TreePatFields.inst,h,ex,flds,sym,str]

private theorem term_inst {p q : Pat} {x y : Tm} {σ : Subst Nat Tm} (h : p.inst σ = some x) (k : q.inst σ = some y) :
    (combP p q).inst σ = some (combT x y) := by
  simp [combP,combT,pex,pflds,psym,TreePat.inst,TreePatFields.inst,h,k,ex,flds,sym]

private theorem var_inst (name : String) {p : Pat} {a : Tm} {σ : Subst Nat Tm} (h : p.inst σ = some a) :
    (varP (pstr name) p).inst σ = some (varT name a) := by
  simp [varP,varT,pex,pflds,psym,pstr,TreePat.inst,TreePatFields.inst,h,ex,flds,sym,str]

private theorem thm_inst {p : Pat} {x : Tm} {σ : Subst Nat Tm} (h : p.inst σ = some x) :
    (thmJ emptyP p).inst σ = some (jd "hol.thm" [setT [],x]) := by
  simp [thmJ,emptyP,setP,pjd,pex,pflds,psym,TreePat.inst,TreePatFields.inst,h,jd,setT,ex,flds,sym]

/-- The selected generated definition rule fires with zero hidden arguments
and returns the exact theorem of the independently admitted constant body. -/
theorem constant_firing {name : Name} {body : SourceTerm} {out : ConstantDefinitionResult}
    (ok : checkConstantDefinition name body = some out) (fr : Frame) :
    ∃ t : CanonicalTerm, body.check = some t ∧ out.constant = .mk name (.defined body) ∧
      out.definitionTheorem.axioms = ∅ ∧ out.definitionTheorem.sequent.hyp = ∅ ∧
      ((newBasicDefinitionRules name.component (schema t.ty) (literal (encCT t)))[1]?).bind
        (fun rule => rule.2.instance fr []) = some ([],jd "hol.thm" [setT [],encCT out.definitionTheorem.sequent.concl]) := by
  obtain ⟨t,eq,src,_,_,symbol,shape,ledger,hyps,root⟩ := checkConstantDefinition_result ok
  refine ⟨t,src,symbol,ledger,hyps,?_⟩
  have he : encCT out.definitionTheorem.sequent.concl = eqT (encTy t.ty) (constT name.component (encTy t.ty)) (encCT t) := by
    rw [root]; change encDB eq.term = _; rw [shape.2,encDB_equalityDB,symbol]; rfl
  rw [he]
  let σ := substOf []
  have ty := schema_inst t.ty σ
  have result := thm_inst (eqP_inst σ ty (const_inst name.component _ ty) (literal_inst σ (encCT t)))
  change (⟨0, [], _⟩ : Rule).instance fr [] = _
  simp only [Rule.instance,Rule.kinds,instKinds,List.map_nil,List.length_nil,ite_true]
  rw [result]

private def newOp (r : TypeOperatorDefinitionRequest) : TypeOp := .mk r.typeName (.defined r.predicateSource r.typeVariables)
private def carrier (r : TypeOperatorDefinitionRequest) : Ty := .op (newOp r) (r.typeVariables.map Ty.var)

private theorem schema_vars (xs : List Name) : schemas (xs.map Ty.var) = (xs.map Name.component).map HolTy.tyvar := by
  induction xs with
  | nil => rfl
  | cons h t ih => simp [schemas,schema,ih]

/-- The selected witness term and representation type come from the source
    checker. The rules contain the historical order of the type parameters. -/
def typeRules (r : TypeOperatorDefinitionRequest) (p w : CanonicalTerm) :=
  newBasicTypeDefinitionRules (opName (newOp r)) r.abstractionName.component r.representationName.component
    (r.typeVariables.map Name.component) (schema w.ty) (literal (encCT p)) (literal (encCT w))

private def emptyThm (t : CanonicalTerm) := jd "hol.thm" [setT [], encCT t]

def TypeRulesFire (r : TypeOperatorDefinitionRequest) (p w : CanonicalTerm)
    (out : TypeOperatorDefinitionResult) (fr : Frame) : Prop :=
  let rules := typeRules r p w
  let witness := emptyThm r.existence.sequent.concl
  (rules[3]?).bind (fun rule => rule.2.instance fr []) =
    some ([witness],emptyThm out.abstractionRepresentationTheorem.sequent.concl) ∧
  (rules[4]?).bind (fun rule => rule.2.instance fr []) =
    some ([witness],emptyThm out.representationAbstractionTheorem.sequent.concl)

private theorem witness_rule (fr : Frame) (w p : Pat) {x y : Tm}
    (hw : w.inst (substOf []) = some x) (hp : p.inst (substOf []) = some y) :
    (⟨0,[.judg w],p⟩ : Rule).instance fr [] = some ([x],y) := by
  simp [Rule.instance,Rule.kinds,Premise.kind,instKinds,hw,hp]

/-- Both installed nullary theorem schemata demand the exact witness sequent.
    Their conclusions are precisely the checked pointwise interpretation. -/
theorem pointwise_firings (r : TypeOperatorDefinitionRequest) (p w : CanonicalTerm)
    (app : CanonicalTerm.ApplicationSemantics p w r.existence.sequent.concl)
    (b : r.existence.sequent.concl.IsBool) (fr : Frame) :
    TypeRulesFire r p w (makePointwiseTypeOperatorDefinition r p w app b) fr := by
  let σ := substOf []
  let source := schema w.ty
  let target := HolTy.tyapp (opName (newOp r)) ((r.typeVariables.map Name.component).map HolTy.tyvar)
  have sty := schema_inst w.ty σ
  have tty : target.closed.inst σ = some (encTy (carrier r)) := by
    simpa only [schema,carrier,schema_vars,target] using schema_inst (carrier r) σ
  have absTy : (HolTy.fn source target).closed.inst σ = some (funT (encTy w.ty) (encTy (carrier r))) :=
    funP_inst σ sty tty
  have repTy : (HolTy.fn target source).closed.inst σ = some (funT (encTy (carrier r)) (encTy w.ty)) :=
    funP_inst σ tty sty
  have absC := const_inst r.abstractionName.component _ absTy
  have repC := const_inst r.representationName.component _ repTy
  have av := var_inst "a" tty
  have rv := var_inst "r" sty
  have wp := thm_inst (term_inst (literal_inst σ (encCT p)) (literal_inst σ (encCT w)))
  have eq1 := thm_inst (eqP_inst σ tty (term_inst absC (term_inst repC av)) av)
  have eq2 := thm_inst (eqP_inst σ (boolP_inst σ) (term_inst (literal_inst σ (encCT p)) rv)
      (eqP_inst σ sty (term_inst repC (term_inst absC rv)) rv))
  have appShape := app
  obtain ⟨_,_,_,_,root⟩ := appShape
  have witness : encCT r.existence.sequent.concl = combT (encCT p) (encCT w) := by
    unfold encCT; rw [root]; rfl
  let out := makePointwiseTypeOperatorDefinition r p w app b
  let ac := constT r.abstractionName.component (funT (encTy w.ty) (encTy (carrier r)))
  let rc := constT r.representationName.component (funT (encTy (carrier r)) (encTy w.ty))
  let a := varT "a" (encTy (carrier r))
  let v := varT "r" (encTy w.ty)
  have first : encCT out.abstractionRepresentationTheorem.sequent.concl =
      eqT (encTy (carrier r)) (combT ac (combT rc a)) a := by
    change encDB (CanonicalTerm.equalityDB _ _ _) = _
    rw [encDB_equalityDB]; rfl
  have second : encCT out.representationAbstractionTheorem.sequent.concl =
      eqT boolT (combT (encCT p) v) (eqT (encTy w.ty) (combT rc (combT ac v)) v) := by
    change encDB (CanonicalTerm.equalityDB _ _ _) = _
    rw [encDB_equalityDB]; rfl
  change _ = some ([jd "hol.thm" [setT [],encCT r.existence.sequent.concl]],jd "hol.thm" [setT [],encCT out.abstractionRepresentationTheorem.sequent.concl]) ∧
         _ = some ([jd "hol.thm" [setT [],encCT r.existence.sequent.concl]],jd "hol.thm" [setT [],encCT out.representationAbstractionTheorem.sequent.concl])
  rw [witness,first,second]
  exact ⟨witness_rule fr _ _ wp eq1,witness_rule fr _ _ wp eq2⟩

/-- The two emitted laws have the same hypotheses and exact unmodified axiom
    support as the admitted existence proof, in both equation presentations. -/
def WitnessLedger (witness : Theorem) (out : TypeOperatorDefinitionResult) : Prop :=
  out.abstractionRepresentationTheorem.axioms = witness.axioms ∧
  out.representationAbstractionTheorem.axioms = witness.axioms ∧
  out.abstractionRepresentationTheorem.sequent.hyp = witness.sequent.hyp ∧
  out.representationAbstractionTheorem.sequent.hyp = witness.sequent.hyp

/-- In a receiving theory where the two pointwise GENESIS laws are available,
    ABS on the first, and SYM followed by ABS on the second, give the two exact
    functional OpenTheory v6 conclusions. The witness has no hypotheses. -/
theorem functional_of_pointwise (r : TypeOperatorDefinitionRequest) (p w : CanonicalTerm)
    (app : CanonicalTerm.ApplicationSemantics p w r.existence.sequent.concl)
    (b : r.existence.sequent.concl.IsBool) (policy : AxiomPolicy) :
    let pt := makePointwiseTypeOperatorDefinition r p w app b
    let fn := makeTypeOperatorDefinition r p w app b
    KernelProvable policy ∅ pt.abstractionRepresentationTheorem.sequent.concl.term →
    KernelProvable policy ∅ pt.representationAbstractionTheorem.sequent.concl.term →
    KernelProvable policy ∅ fn.abstractionRepresentationTheorem.sequent.concl.term ∧
    KernelProvable policy ∅ fn.representationAbstractionTheorem.sequent.concl.term := by
  intro pt fn first second
  have fresh (v : SourceVar) : ¬ FreeInHypotheses v ∅ := by simp [FreeInHypotheses]
  let a : SourceVar := ⟨.global "a",carrier r⟩
  let v : SourceVar := ⟨.global "r",w.ty⟩
  exact ⟨KernelProvable.abs a first (fresh a),KernelProvable.abs v (KernelProvable.sym second) (fresh v)⟩

/-- Applying the function equality at its named bound variable and reducing
    both sides recovers its pointwise instance using only primitive HOL. -/
private theorem at_bound_variable (policy : AxiomPolicy) (v : SourceVar) {ty : Ty} {l r : DBTerm}
    (hl : l.inferType [] = some ty) (hr : r.inferType [] = some ty)
    (h : KernelProvable policy ∅ (CanonicalTerm.equalityDB (.function v.ty ty)
      (.abs v.ty (DBTerm.closeFreeAt v 0 l)) (.abs v.ty (DBTerm.closeFreeAt v 0 r)))) :
    KernelProvable policy ∅ (CanonicalTerm.equalityDB ty l r) := by
  have atV := KernelProvable.mkComb h (KernelProvable.refl (policy:=policy) (CanonicalTerm.free v).checked)
  have contracted (x : DBTerm) (hx : x.inferType [] = some ty) :
      KernelProvable policy ∅ (CanonicalTerm.equalityDB ty
        (.app (.abs v.ty (DBTerm.closeFreeAt v 0 x)) (.free v)) x) := by
    let c : CanonicalTerm := ⟨x,ty,hx⟩
    have beta := KernelProvable.betaConv (policy:=policy)
      (DBTerm.inferType_app_of (c.abstractFree v).checked (CanonicalTerm.free v).checked)
    have opened : DBTerm.instantiateAt (.free v) 0 (DBTerm.closeFreeAt v 0 x) = x :=
      Mettapedia.Languages.HOLLight.RuleModuleKernelSyntax.instantiateAt_closeFreeAt_self v x [] hx
    simpa only [CanonicalTerm.abstractFree,CanonicalTerm.free,c,opened] using beta
  simpa only [Finset.empty_union] using
    KernelProvable.trans (KernelProvable.sym (contracted l hl)) (KernelProvable.trans atV (contracted r hr))

theorem pointwise_of_functional (r : TypeOperatorDefinitionRequest) (p w : CanonicalTerm)
    (app : CanonicalTerm.ApplicationSemantics p w r.existence.sequent.concl)
    (b : r.existence.sequent.concl.IsBool) (policy : AxiomPolicy) :
    let pt := makePointwiseTypeOperatorDefinition r p w app b
    let fn := makeTypeOperatorDefinition r p w app b
    KernelProvable policy ∅ fn.abstractionRepresentationTheorem.sequent.concl.term →
    KernelProvable policy ∅ fn.representationAbstractionTheorem.sequent.concl.term →
    KernelProvable policy ∅ pt.abstractionRepresentationTheorem.sequent.concl.term ∧
    KernelProvable policy ∅ pt.representationAbstractionTheorem.sequent.concl.term := by
  intro pt fn first second
  have h := DBTerm.inferType_equalityDB_iff.mp pt.abstractionRepresentationTheorem.sequent.concl.checked
  have k := DBTerm.inferType_equalityDB_iff.mp pt.representationAbstractionTheorem.sequent.concl.checked
  exact ⟨at_bound_variable policy ⟨.global "a",carrier r⟩ h.1 h.2.1 first,
    KernelProvable.sym (at_bound_variable policy ⟨.global "r",w.ty⟩ k.2.1 k.1 second)⟩

/-- The successful v6 gate identifies the specific provenance-bearing symbols,
    checked witness judgment, ledgers and functional theorem pair. Name and package
    freshness remain obligations of the theory that installs these schemas. -/
theorem type_firings {r : TypeOperatorDefinitionRequest} {out : TypeOperatorDefinitionResult}
    (accepted : checkTypeOperatorDefinition r = some out) (fr : Frame) :
    ∃ (p w : CanonicalTerm) (app : CanonicalTerm.ApplicationSemantics p w r.existence.sequent.concl)
      (b : r.existence.sequent.concl.IsBool),
      let point := makePointwiseTypeOperatorDefinition r p w app b
      r.predicateSource.check = some p ∧ r.existence.sequent.hyp = ∅ ∧
      p.term.HasNoFreeVariables ∧ r.typeVariables.Nodup ∧ r.typeVariables.toFinset = p.term.typeVariables ∧
      out = makeTypeOperatorDefinition r p w app b ∧ out.typeOperator = point.typeOperator ∧
      out.abstractionConstant = point.abstractionConstant ∧ out.representationConstant = point.representationConstant ∧
      WitnessLedger r.existence point ∧ WitnessLedger r.existence out ∧ TypeRulesFire r p w point fr := by
  obtain ⟨p,w,app,b,parsed,emp,closed,uniqueVars,params,rfl⟩ := checkTypeOperatorDefinition_result accepted
  exact ⟨p,w,app,b,parsed,emp,closed,uniqueVars,params,rfl,rfl,rfl,rfl,
    ⟨rfl,rfl,rfl,rfl⟩,⟨rfl,rfl,rfl,rfl⟩,pointwise_firings r p w app b fr⟩

namespace Controls
open DefinitionCanary (closedBooleanSource closedBooleanCanonical)
private def existenceTerm := CanonicalTerm.equalityOfSameType closedBooleanCanonical closedBooleanCanonical rfl
private def existence := Theorem.emptyResult ∅ existenceTerm
private def predSource : SourceTerm := .app (.const .equality (Ty.equality Ty.bool)) closedBooleanSource
private def request : TypeOperatorDefinitionRequest :=
  ⟨.global "selected",.global "absSelected",.global "repSelected",[],predSource,existence⟩

/-- The selected existence theorem is obtained by REFL without granting any axiom. -/
theorem witness_derivable : Mettapedia.Logic.Derives (PolicyPrimitiveRule emptyAxiomPolicy) existence := by
  let op : PrimitiveRequest := .core (.refl closedBooleanCanonical)
  exact .node op.premises existence ⟨op,rfl,trivial,⟨.core (.refl existenceTerm ⟨rfl,rfl⟩ ⟨rfl,rfl,rfl⟩)⟩⟩
    (by simp [op,PrimitiveRequest.premises])

private def pred : CanonicalTerm :=
  CanonicalTerm.applicationOfFunction (CanonicalTerm.constant .equality (Ty.equality Ty.bool))
    closedBooleanCanonical (.function Ty.bool Ty.bool) (Ty.destFunction?_function _ _)
private def fr : Frame := ⟨0,[]⟩
private def table := envOf (typeRules request pred closedBooleanCanonical)
private def issue : List (String × List Mettapedia.Logic.TierZero.Kid) :=
  [("hol:tydef.selected.abs-rep",[.hyp 0]),("hol:tydef.selected.rep-abs",[.hyp 0])]
private theorem app : CanonicalTerm.ApplicationSemantics pred closedBooleanCanonical existenceTerm :=
  ⟨Ty.bool,Ty.bool,Ty.destFunction?_function _ _,rfl,rfl⟩
private def point := makePointwiseTypeOperatorDefinition request pred closedBooleanCanonical app rfl
private def functional := makeTypeOperatorDefinition request pred closedBooleanCanonical app rfl

private theorem parsed_pred : predSource.check = some pred := by
  rw [SourceTerm.check_eq_some_iff]
  simp [predSource,pred,SourceTerm.toDB,closedBooleanSource,closedBooleanCanonical,
    CanonicalTerm.applicationOfFunction,CanonicalTerm.constant]

private theorem type_parameters : request.typeVariables.toFinset = pred.term.typeVariables := by
  simp [request,pred,CanonicalTerm.applicationOfFunction,CanonicalTerm.constant,closedBooleanCanonical,
    DBTerm.typeVariables,Ty.typeVariables,Ty.typeVariablesList,Ty.equality,Ty.function,Ty.bool]

theorem accepted_functional : checkTypeOperatorDefinition request = some functional :=
  checkTypeOperatorDefinition_eq_make request pred closedBooleanCanonical app rfl parsed_pred
    rfl (.app .const .const) (by decide) type_parameters

private def grant := Sequent.mk ∅ existenceTerm
private def markedExistence := Theorem.axiomResult grant ⟨rfl,by simp [grant]⟩
private def markedRequest := {request with existence := markedExistence}
private def markedFunctional := makeTypeOperatorDefinition markedRequest pred closedBooleanCanonical app rfl

/-- The identical witness sequent may be supplied by an authorized grant.
    Both resulting definition theorems then carry that particular grant. -/
theorem same_witness_different_support :
    checkTypeOperatorDefinition markedRequest = some markedFunctional ∧
    markedFunctional.abstractionRepresentationTheorem.axioms = {grant} ∧
    markedFunctional.representationAbstractionTheorem.axioms = {grant} ∧
    functional.abstractionRepresentationTheorem.axioms = ∅ ∧
    functional.representationAbstractionTheorem.axioms = ∅ := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  exact checkTypeOperatorDefinition_eq_make markedRequest pred closedBooleanCanonical app rfl
    parsed_pred rfl (.app .const .const) (by decide) type_parameters

theorem issue_pointwise : runT table fr [emptyThm existenceTerm] [] issue =
    some [emptyThm point.abstractionRepresentationTheorem.sequent.concl,
          emptyThm point.representationAbstractionTheorem.sequent.concl] := by decide +kernel

theorem wrong_witness_refused : runT table fr [emptyThm closedBooleanCanonical] [] issue = none := by decide +kernel

theorem functional_requires_translation : runT table fr [emptyThm existenceTerm] [] issue ≠
    some [emptyThm functional.abstractionRepresentationTheorem.sequent.concl,
          emptyThm functional.representationAbstractionTheorem.sequent.concl] := by decide +kernel

/-- Type installation has to run the source gate before exposing its rules. -/
theorem bad_predicate_refused : checkTypeOperatorDefinition {request with predicateSource := closedBooleanSource} = none := by
  have rejected : (checkTypeOperatorDefinition {request with predicateSource := closedBooleanSource}).isNone = true := by decide +kernel
  cases h : checkTypeOperatorDefinition {request with predicateSource := closedBooleanSource} <;> simp_all

theorem constant_good_and_open_refused :
    (checkConstantDefinition (.global "definedBoolean") closedBooleanSource).isSome = true ∧
    checkConstantDefinition (.global "bad") DefinitionCanary.freeIndividual = none :=
  ⟨DefinitionCanary.closedBooleanSource_admitted,DefinitionCanary.freeIndividual_rejected⟩

end Controls

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleDefinitions
