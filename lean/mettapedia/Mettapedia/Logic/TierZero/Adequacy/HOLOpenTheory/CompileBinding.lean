module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Compiler

/-! Generating the typed child for every maplet and emitting exactly the
nonempty phases of an independently admitted source substitution. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.LogicalFramework
open OpenTheorySubstitution

theorem formVar {owner : Env String} (basis : HasBasis owner) {fr : Frame} {grants : List Sequent}
    (v : SourceVar) (ty : Base owner fr grants (jd "hol.ty" [encTy v.ty])) :
    Base owner fr grants (jd "hol.tm" [encVar v,encTy v.ty]) := by
  apply Base.issue (name := "hol:tm.var") (args := [str v.name.component,encTy v.ty])
    (ps := [givenTm (str v.name.component),jd "hol.ty" [encTy v.ty]]) (basis _ _ rfl) rfl
  simpa using And.intro (Base.literal owner fr grants _) ty

theorem formTypeVar {owner : Env String} (basis : HasBasis owner) (fr : Frame) (grants : List Sequent)
    (n : Name) : Base owner fr grants (jd "hol.ty" [tyvarT n.component]) := by
  apply Base.issue (name := "hol:ty.var") (args := [str n.component])
    (ps := [givenTm (str n.component)]) (basis _ _ rfl) rfl
  simpa using Base.literal owner fr grants (str n.component)

private theorem runPhase {owner : Env String} (basis : HasBasis owner) {fr : Frame} {grants : List Sequent}
    {b : Bool} {ps : List (Tm × Tm)} {g p g' p' : Tm} (phase : ReaderPhase b fr ps g p g' p')
    (parent : Base owner fr grants (jd "hol.thm" [g,p]))
    (entries : ∀ e ∈ ps, Base owner fr grants (jd (pairTag b) [pairNode e])) :
    Base owner fr grants (jd "hol.thm" [g',p']) := by
  cases ps with
  | nil => obtain ⟨rfl,rfl⟩ := phase; exact parent
  | cons e es =>
    let name := if b then "hol:INST_TYPE" else "hol:INST"
    have member : envOf holRules name = some (phaseRule b) := by cases b <;> rfl
    apply Base.issue (basis _ _ member) phase
    intro x h
    simp only [requests,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false,List.mem_map] at h
    rcases h with ((rfl | rfl) | ⟨z,hz,rfl⟩) | rfl
    · exact parent
    · exact Base.literal _ _ _ _
    · exact entries _ (List.mem_cons.mpr hz)
    · exact Base.literal _ _ _ _

structure SubstOperands (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (s : TypeCorrectTermSubstitution) (input : Theorem) : Prop where
  globalKeys : TypeSubstGlobal s.raw.types
  typedKeys : KeysOver sig.operator s.raw.entries
  sourceTerms : ∀ t, t = input.sequent.concl ∨ t ∈ input.sequent.hyp → InDomain sig.operator s t
  typeValues : ∀ e ∈ s.raw.types.entries, tyOK e.2
  termValues : ∀ e ∈ s.raw.entries, tyOK e.1.ty ∧ tmOK e.2.canonical

theorem subst_compile {owner : Env String} (basis : HasBasis owner) (sig : ArticleSignature)
    (fr : Frame) (grants : List Sequent) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (formTy : ∀ t, tyOK t → Base owner fr grants (jd "hol.ty" [encTy t]))
    (formTm : ∀ t : CanonicalTerm, tmOK t → Base owner fr grants (jd "hol.tm" [encCT t,encTy t.ty]))
    {s : TypeCorrectTermSubstitution} {input out : Theorem} (step : PrimitiveStep (.subst s input) out)
    (supported : SubstOperands sig tyOK tmOK s input) (prev : Result owner fr grants input) :
    Result owner fr grants out := by
  obtain ⟨xs,mem,parent⟩ := prev
  obtain ⟨actual,execution,_,_,one,two⟩ :=
    reader_primitive sig.operator s supported.globalKeys supported.typedKeys fr input xs mem
      (fun t m => supported.sourceTerms t (by simpa [mem] using m))
  cases Option.some.inj (execution.symm.trans ((checkPrimitive_eq_some_iff _ _).mpr step))
  have inSet : out = substituteTheorem s input := Option.some.inj execution.symm
  have membership (t : CanonicalTerm) :
      t ∈ xs.map s.apply ↔ t ∈ out.sequent.hyp := by
    rw [inSet]
    change t ∈ xs.map s.apply ↔ t ∈ input.sequent.hyp.image s.apply
    simp only [List.mem_map,Finset.mem_image,mem]
  refine ⟨xs.map s.apply,membership,?_⟩
  rw [List.map_map]
  apply runPhase basis two
  · apply runPhase basis one parent
    intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    apply Base.issue (name := "hol:type-pair") (args := [str e.1.component,encTy e.2])
      (ps := [jd "hol.ty" [tyvarT e.1.component],jd "hol.ty" [encTy e.2]]) (basis _ _ rfl) rfl
    simpa using And.intro (formTypeVar basis fr grants _) (formTy _ (supported.typeValues _ he))
  · intro z hz
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hz
    have formed := formTm _ (supported.termValues _ he).2
    have typed := s.typeCorrect e he
    change Base owner fr grants (jd "hol.tm" [encCT e.2.canonical,encTy e.2.ty]) at formed
    rw [typed] at formed
    apply Base.issue (name := "hol:inst-pair") (args := [str e.1.name.component,encTy e.1.ty,encCT e.2.canonical])
      (ps := [jd "hol.tm" [encVar e.1,encTy e.1.ty],jd "hol.tm" [encCT e.2.canonical,encTy e.1.ty]])
      (basis _ _ rfl) rfl
    simpa using And.intro (formVar basis _ (formTy _ (supported.termValues _ he).1)) formed

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation

/-! Generating the primitive ABS instruction and the compound BETA/INST block on
an owner table. The fresh variable is chosen from the finite input syntax. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
open Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory Mettapedia.Languages.HOLLight.PrimitiveTransport
open ArticleBinding OpenTheorySubstitution

def abstraction (a b : Ty) (body : DBTerm) (checked : body.inferType [a] = some b) : CanonicalTerm :=
  ⟨.abs a body,.function a b,by simp [DBTerm.inferType,checked]⟩

/-- Syntactic formation and name-faithfulness for the lambda and argument.
The operand shape names the pieces required by the source beta rule. -/
def BetaOperands (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (redex : CanonicalTerm) :=
  ∃ (a b : Ty) (body : DBTerm) (checked : body.inferType [a] = some b)
    (arg : CanonicalTerm) (ht : arg.ty = a),
    redex = betaRedex a body b checked arg ht ∧ TyOverSig sig.operator a ∧
    FreeOverSig sig.operator body ∧ FreeOverSig sig.operator arg.term ∧
    tyOK a ∧ tmOK (abstraction a b body checked) ∧ tmOK arg

def BindingOperands (sig : ArticleSignature) (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop) :
    BindingRequest → Prop
  | .abs v t => VarOverSig sig.operator v ∧ tyOK v.ty ∧ FreeOverSig sig.operator t.sequent.concl.term ∧
      ∀ h ∈ t.sequent.hyp, FreeOverSig sig.operator h.term
  | .betaConv t => BetaOperands sig tyOK tmOK t

theorem binding_compile {owner : Env String} (basis : HasBasis owner) (det : EnvDetermined owner)
    (sig : ArticleSignature) (fr : Frame) (grants : List Sequent)
    (tyOK : Ty → Prop) (tmOK : CanonicalTerm → Prop)
    (formTy : ∀ t, tyOK t → Base owner fr grants (jd "hol.ty" [encTy t]))
    (formTm : ∀ t : CanonicalTerm, tmOK t → Base owner fr grants (jd "hol.tm" [encCT t,encTy t.ty]))
    {req : BindingRequest} {out : Theorem} (step : PrimitiveStep (.binding req) out)
    (scope : BindingOperands sig tyOK tmOK req)
    (parents : ∀ t ∈ (PrimitiveRequest.binding req).premises, Result owner fr grants t) :
    Result owner fr grants out := by
  cases req with
  | abs v t =>
    obtain ⟨xs,mem,p⟩ := parents t (by simp [PrimitiveRequest.premises])
    obtain ⟨⟨args,h⟩,same,_⟩ := abs_instance_of_source (fr := fr) sig.operator scope.1 scope.2.2.1
      xs mem (fun t m => scope.2.2.2 t ((mem t).mp m)) step
    refine ⟨xs,by rw [same]; exact mem,?_⟩
    apply Base.issue (name := "hol:ABS") (basis _ _ rfl) h
    simpa using And.intro p (formVar basis v (formTy v.ty scope.2.1))
  | betaConv redex =>
    obtain ⟨a,b,body,checked,arg,ht,rfl,ha,hb,harg,okA,okF,okX⟩ := scope
    let red := betaRedex a body b checked arg ht
    have hred : FreeOverSig sig.operator red.term := ⟨hb,harg⟩
    obtain ⟨n,_,absent,_⟩ := first_reader_variable 0 a sig.operator ha red.term hred
    let v := readerVariable a n
    have hv : VarOverSig sig.operator v := ⟨rfl,ha⟩
    have fresh : ¬ DBTerm.FreeOccurrence v body := by
      intro h
      exact Bool.eq_false_iff.mp absent ((occursAt_encDB_iff sig.operator v hv red.term 0 hred).mpr
        (DBTerm.FreeOccurrence.appFunction (DBTerm.FreeOccurrence.absBody h)))
    have pinned := (beta_program_iff fr sig.operator v b body checked arg ht hv hb fresh step _).mpr rfl
    have empty : out.sequent.hyp = ∅ := by
      have e := (betaTheorem_step a b body checked arg ht).deterministic step
      rw [← e]; rfl
    refine ⟨[],by simp [empty],?_⟩
    have typedVar := formVar basis v (formTy _ okA)
    change Base owner fr grants (jd "hol.tm" [encVar v,encTy a]) at typedVar
    have typedF : Base owner fr grants (jd "hol.tm" [bnd (encTy a) (encDB body),funT (encTy a) (encTy b)]) := by
      simpa only [abstraction,encCT,encDB,encTy_function] using formTm _ okF
    have typedArg : Base owner fr grants (jd "hol.tm" [encCT arg,encTy a]) := by
      simpa only [ht] using formTm _ okX
    have app : Base owner fr grants (jd "hol.tm"
      [combT (bnd (encTy a) (encDB body)) (encVar v),encTy b]) := by
      apply Base.issue (name := "hol:tm.comb")
        (args := [bnd (encTy a) (encDB body),encVar v,encTy a,encTy b])
        (ps := [jd "hol.tm" [bnd (encTy a) (encDB body),funT (encTy a) (encTy b)],
          jd "hol.tm" [encVar v,encTy a]]) (basis _ _ rfl) rfl
      simpa using And.intro typedF typedVar
    have reads : ∀ z ∈ betaProgram fr, articleEnv 4 z.1 = owner z.1 := by
      intro z hz
      simp only [betaProgram,List.mem_cons,List.mem_nil_iff,or_false] at hz
      rcases hz with rfl | rfl | rfl
      · exact (basis "hol:BETA" betaRule rfl).symm
      · exact (basis "hol:inst-pair" instPairRule rfl).symm
      · exact (basis "hol:INST" instRule rfl).symm
    have inputs : ∀ x ∈ betaChildren v b body arg, Base owner fr grants x := by
      simp only [betaChildren,List.mem_cons,List.mem_nil_iff,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨app,typedVar,typedArg,Base.literal _ _ _ _,Base.literal _ _ _ _⟩
    exact Base.block det (betaProgram fr) (.node 2) reads pinned inputs

end Mettapedia.Logic.TierZero.Adequacy.HOL.Compilation
