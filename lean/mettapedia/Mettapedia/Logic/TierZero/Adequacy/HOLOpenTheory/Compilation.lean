module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Compiler
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.CompileBinding
public import Mettapedia.Languages.OpenTheory.ExtensionalHOLInterpretation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.OwnerTyping

/-! A finite session of source requests, checked chronologically. A single
owner-table walk can address all its conclusions in the original order. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def Operands (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop) :
    PrimitiveRequest → Prop
  | .core r => CoreOperands sig tmOK r
  | .binding r => BindingOperands sig tyOK tmOK r
  | .subst s t => SubstOperands sig tyOK tmOK s t

def SupportedRule (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (grants : List Sequent) (ps : List Theorem) (out : Theorem) : Prop :=
  ∃ req : PrimitiveRequest, req.premises = ps ∧ req.InputAxiomsAllowed (· ∈ grants) ∧
    Operands sig tyOK tmOK req ∧ PrimitiveStep req out

theorem compile_supported {owner : Env String} (basis : HasBasis owner) (det : EnvDetermined owner)
    (sig : ArticleSignature) (fr : Frame) (grants : List Sequent)
    (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (formTy : ∀ t, tyOK t → Base owner fr grants (jd "hol.ty" [encTy t]))
    (formTm : ∀ t : CanonicalTerm, tmOK t → Base owner fr grants (jd "hol.tm" [encCT t,encTy t.ty]))
    {out : Theorem} (src : Derives (SupportedRule sig tyOK tmOK grants) out) :
    Result owner fr grants out ∧ Derives (PolicyPrimitiveRule (· ∈ grants)) out := by
  induction src with
  | node ps out licensed _ ih =>
    obtain ⟨req,rfl,authorized,scope,step⟩ := licensed
    refine ⟨?_,.node _ _ ⟨req,rfl,authorized,step⟩ (fun t m => (ih t m).2)⟩
    cases req with
    | core r =>
      exact core_compile basis sig fr grants tmOK formTm step scope authorized
        (fun t m => ⟨(ih t m).1,derives_isBool (ih t m).2⟩)
    | binding r =>
      exact binding_compile basis det sig fr grants tyOK tmOK formTy formTm step scope
        (fun t m => (ih t m).1)
    | subst s t =>
      exact subst_compile basis sig fr grants tyOK tmOK formTy formTm step scope
        (ih t (by simp [PrimitiveRequest.premises])).1

/-- Accepted source receipts with premises available from strictly earlier
issuances. Source computation and signature conditions are the only tests
on a broadcast event. -/
inductive History (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (grants : List Sequent) : List (PrimitiveRequest × Theorem) → Prop
  | empty : History sig tyOK tmOK grants []
  | publish {past : List (PrimitiveRequest × Theorem)} {r : PrimitiveRequest} {out : Theorem}
      (previous : History sig tyOK tmOK grants past)
      (parents : ∀ t ∈ r.premises, t ∈ past.map Prod.snd)
      (authority : r.InputAxiomsAllowed (· ∈ grants))
      (scope : Operands sig tyOK tmOK r)
      (accepted : checkPrimitive r = some out) :
      History sig tyOK tmOK grants (past ++ [(r,out)])

theorem History.derives {sig tyOK tmOK grants events} (src : History sig tyOK tmOK grants events) :
    ∀ t ∈ events.map Prod.snd, Derives (SupportedRule sig tyOK tmOK grants) t := by
  induction src with
  | empty => simp
  | @publish past r out _ parents auth scope accepted ih =>
    intro t h
    simp only [List.map_append,List.map_singleton,List.mem_append,List.mem_singleton] at h
    rcases h with old | rfl
    · exact ih _ old
    · exact .node _ _ ⟨r,rfl,auth,scope,(checkPrimitive_eq_some_iff _ _).mp accepted⟩
        (fun t m => ih t (parents t m))

/-- Each theorem has its own enumeration of hypotheses. The list of
judgments retains the event order and repeated outputs. -/
inductive Outputs : List Theorem → List Tm → Prop
  | empty : Outputs [] []
  | cons {t : Theorem} {rest : List Theorem} {js : List Tm} (hs : List CanonicalTerm)
      (members : ∀ x, x ∈ hs ↔ x ∈ t.sequent.hyp) (tail : Outputs rest js) :
      Outputs (t :: rest) (jd "hol.thm" [setT (hs.map encCT),encCT t.sequent.concl] :: js)

private theorem outputs_of_results {owner : Env String} {fr : Frame} {grants : List Sequent} :
    ∀ ts : List Theorem, (∀ t ∈ ts, Result owner fr grants t) →
    ∃ js, Outputs ts js ∧ ∀ j ∈ js, Base owner fr grants j
  | [], _ => ⟨[],.empty,by simp⟩
  | t :: ts, h => by
    obtain ⟨hs,hm,p⟩ := h t (by simp)
    obtain ⟨js,tail,ps⟩ := outputs_of_results ts (fun x hx => h x (by simp [hx]))
    exact ⟨_,.cons hs hm tail,by simpa using And.intro p ps⟩

/-- Compile all source outputs into one run of the owner table, with a
possibly repeated list of root references in the original source order. -/
theorem history_walk {owner : Env String} (basis : HasBasis owner) (det : EnvDetermined owner)
    (sig : ArticleSignature) (fr : Frame) (grants : List Sequent)
    (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (formTy : ∀ t, tyOK t → Base owner fr grants (jd "hol.ty" [encTy t]))
    (formTm : ∀ t : CanonicalTerm, tmOK t → Base owner fr grants (jd "hol.tm" [encCT t,encTy t.ty]))
    {events} (src : History sig tyOK tmOK grants events) :
    ∃ (data : List Tm) (instructions : List (String × List Kid)) (roots : List Kid) (done js : List Tm),
      Outputs (events.map Prod.snd) js ∧
      runT owner fr (grants.map grantAtom ++ data.map givenTm) [] instructions = some done ∧
      roots.mapM (lookupT (grants.map grantAtom ++ data.map givenTm) done) = some js := by
  obtain ⟨js,obs,ready⟩ := outputs_of_results (events.map Prod.snd) fun t mem =>
    (compile_supported basis det sig fr grants tyOK tmOK formTy formTm (src.derives t mem)).1
  obtain ⟨data,all⟩ := Base.pool js ready
  let lib := grants.map grantAtom ++ data.map givenTm
  obtain ⟨full,kids,done,ran,read⟩ := proofs_of_list (P := presOf owner fr) lib js
    (fun p m _ => derivable_proves (all p m))
  refine ⟨data,ProofReconstruction.erase full,kids,done,js,obs,?_,?_⟩
  · rw [runT_eq_replayImplicit _ _ det]; exact ProofReconstruction.replayImplicit_complete _ _ _ _ _ ran
  · have reads := ProofReconstruction.discharge_reads _ _ _ read
    simpa only [judgmentPremises_presOf,lookupT_eq owner fr] using reads

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation

/-! Completeness for the immutable name-specific owner table. Source grants
are frozen sequents. Formation witnesses are generated from supported syntax,
and all other external data are cited through the ordinary given judgment. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Logic Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

abbrev OwnerSourceRule (sig : ArticleSignature) (ds : List OwnerDecl) (grants : List Sequent) :=
  SupportedRule sig (OwnerTyping.SupportedTy ds) (OwnerTyping.TypedOperand sig ds) grants

abbrev OwnerHistory (sig : ArticleSignature) (ds : List OwnerDecl) (grants : List Sequent) :=
  History sig (OwnerTyping.SupportedTy ds) (OwnerTyping.TypedOperand sig ds) grants

/-- All nine OpenTheory primitives compile on the supported source fragment
of this owner's type and constant declarations. The sole table test inspects
the finite rule syntax for determination. -/
theorem owner_complete (sig : ArticleSignature) (ds : List OwnerDecl)
    (determined : determinedOwner ds = true) (fr : Frame) (grants : List Sequent)
    {out : Theorem} (src : Derives (OwnerSourceRule sig ds grants) out) :
    ∃ (hs : List CanonicalTerm) (data : List Tm) (instructions : List (String × List Kid)) (root : Kid) (done : List Tm),
      (∀ x, x ∈ hs ↔ x ∈ out.sequent.hyp) ∧
      runT (OwnerEnv ds) fr (grants.map grantAtom ++ data.map givenTm) [] instructions = some done ∧
      lookupT (grants.map grantAtom ++ data.map givenTm) done root =
        some (jd "hol.thm" [setT (hs.map encCT),encCT out.sequent.concl]) := by
  let det := owner_determined determined
  apply Result.walk det
  exact (compile_supported (fun _ _ h => owner_base h ds) det sig fr grants _ _
    (OwnerTyping.formType ds fr grants) (OwnerTyping.formOperand ds fr grants sig) src).1

/-- One successful executable proof walk with all the source outputs
addressable in their original order and all of their represented hypotheses. -/
theorem owner_history_walk (sig : ArticleSignature) (ds : List OwnerDecl)
    (determined : determinedOwner ds = true) (fr : Frame) (grants : List Sequent)
    {events} (src : OwnerHistory sig ds grants events) :
    ∃ (data : List Tm) (instructions : List (String × List Kid)) (roots : List Kid) (done js : List Tm),
      Outputs (events.map Prod.snd) js ∧
      runT (OwnerEnv ds) fr (grants.map grantAtom ++ data.map givenTm) [] instructions = some done ∧
      roots.mapM (lookupT (grants.map grantAtom ++ data.map givenTm) done) = some js :=
  history_walk (fun _ _ h => owner_base h ds) (owner_determined determined) sig fr grants _ _
    (OwnerTyping.formType ds fr grants) (OwnerTyping.formOperand ds fr grants sig) src

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation

/-! A named Boolean constant, reflexivity, assumption and equality modus
ponens. The latter two issuances have the same judgment. A missing owner
declaration and a missing hypothesis-set citation are checked independently. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation.Controls
open Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

def n := Name.global "flag"
def c : Const := .mk n .undefined
def operand : CanonicalTerm := ⟨.const c Ty.bool,Ty.bool,by simp⟩
def decls := [OwnerDecl.undefinedConstant n]
def sig : ArticleSignature :=
  ⟨fun k => .mk (Name.global k) .undefined,fun k => .mk (Name.global k) .undefined⟩
def fr : Frame := ⟨0,[]⟩
def equality := Theorem.emptyResult ∅ (CanonicalTerm.equalityOfSameType operand operand rfl)
def assumed := Theorem.emptyResult {operand} operand
def first : PrimitiveRequest := .core (.refl operand)
def second : PrimitiveRequest := .core (.assume operand)
def third : PrimitiveRequest := .core (.eqMp equality assumed)
def events := [(first,equality),(second,assumed),(third,assumed)]

theorem concrete_owner_installation :
    installDecl? [] (.undefinedConstant n) = some decls ∧ OwnerLicensed sig decls ∧
    OwnerEnv decls "ot:const" = none ∧ OwnerEnv decls "ot:typeop.0" = none := by
  refine ⟨rfl,⟨by decide_cbv,?_⟩,rfl,rfl⟩
  intro d hd
  cases List.mem_singleton.mp hd
  rfl

private theorem typed : OwnerTyping.TypedOperand sig decls operand := by
  refine ⟨.const c Ty.bool,by simp [operand],?_⟩
  apply OwnerTyping.ConstUse.undefined n _ rfl rfl
  exact ⟨rfl,trivial⟩

theorem concrete_source_history : OwnerHistory sig decls [] events := by
  have one : OwnerHistory sig decls [] [(first,equality)] :=
    .publish (past := []) .empty (by simp [first,PrimitiveRequest.premises]) trivial typed (by decide_cbv)
  have two : OwnerHistory sig decls [] [(first,equality),(second,assumed)] :=
    .publish (past := [(first,equality)]) one (by simp [second,PrimitiveRequest.premises]) trivial typed (by decide_cbv)
  apply History.publish (past := [(first,equality),(second,assumed)]) two
  · simp [third,PrimitiveRequest.premises]
  · change (∀ a ∈ equality.axioms, a ∈ ([] : List Sequent)) ∧ ∀ a ∈ assumed.axioms, a ∈ ([] : List Sequent)
    simp [equality,assumed,Theorem.emptyResult]
  · trivial
  · apply (checkPrimitive_eq_some_iff _ _).mpr
    change PrimitiveStep (.core (.eqMp equality assumed)) assumed
    exact ⟨.core (.eqMp operand operand ⟨rfl,rfl⟩ rfl (by
      simp [HasParts,equality,assumed,Theorem.emptyResult]))⟩

def set := setT [encCT operand]
def instructions : List (String × List Kid) :=
  [("hol:ty.bool",[]),("hol:const.flag",[.node 0]),("hol:REFL",[.node 1]),
    ("hol:ASSUME",[.node 1,.hyp 0]),("hol:EQ_MP",[.node 2,.node 3,.hyp 0])]

theorem concrete_owner_walk :
    let data := [givenTm set]
    let goals := [jd "hol.thm" [setT [],encCT equality.sequent.concl],jd "hol.thm" [set,encCT operand],
      jd "hol.thm" [set,encCT operand]]
    ((runT (OwnerEnv decls) fr data [] instructions).bind fun done =>
        ([.node 2,.node 3,.node 4] : List Kid).mapM (lookupT data done)) = some goals ∧
      runT (OwnerEnv []) fr data [] instructions = none ∧
      runT (OwnerEnv decls) fr [] [] instructions = none := by decide_cbv

/-- The universal compiler applies to all three actual requests at once. -/
theorem one_compiled_session :
    ∃ (literals : List Tm) (code : List (String × List Kid)) (roots : List Kid) (done js : List Tm),
      Outputs [equality,assumed,assumed] js ∧
      runT (OwnerEnv decls) fr (literals.map givenTm) [] code = some done ∧
      roots.mapM (lookupT (literals.map givenTm) done) = some js :=
  owner_history_walk sig decls (by decide_cbv) fr [] concrete_source_history

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation.Controls
