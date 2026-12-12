module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Owner
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Compiler

/-! Article compilation discharges all formation obligations from the fixed
owner signature and source syntax. The only fresh inputs are ordinary data
citations; no typing or theorem fact is supplied on the client's authority. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.OwnerTyping
open Mettapedia.Logic.TierZero.LogicalFramework Mettapedia.Logic.TierZero
open Mettapedia.Languages.OpenTheory
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Compilation DeclaredFormation

mutual
def SupportedTy (ds : List OwnerDecl) : Ty → Prop
  | .var _ => True
  | .op o args => OwnerEnv ds ("hol:ty." ++ opName o) = some (newTypeRule (opName o) args.length) ∧
                  SupportedTys ds args
def SupportedTys (ds : List OwnerDecl) : List Ty → Prop
  | [] => True
  | t::ts => SupportedTy ds t ∧ SupportedTys ds ts
end

mutual
theorem formType (ds : List OwnerDecl) (fr : Frame) (gs : List Sequent) :
    ∀ a : Ty, SupportedTy ds a → Base (OwnerEnv ds) fr gs (jd "hol.ty" [encTy a])
  | .var n, _ => by
    apply Base.issue (name:="hol:ty.var") (args:=[str n.component]) (ps:=[givenTm (str n.component)])
      (owner_base (r:=tyVarRule) rfl ds) rfl
    simpa using Base.literal (OwnerEnv ds) fr gs (str n.component)
  | .op o ts, ok => by
    apply Base.issue ok.1
    · have h := typeOperator_instance fr (opName o) (encTys ts)
      simpa only [encTys_eq_map,List.length_map,encTy] using h
    · intro k mem
      obtain ⟨encoded,he,rfl⟩ := List.mem_map.mp mem
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp (show encoded ∈ ts.map encTy by simpa [encTys_eq_map] using he)
      exact formTypes ds fr gs ts ok.2 a m
theorem formTypes (ds : List OwnerDecl) (fr : Frame) (gs : List Sequent) :
    ∀ ts : List Ty, SupportedTys ds ts → ∀ t ∈ ts, Base (OwnerEnv ds) fr gs (jd "hol.ty" [encTy t])
  | [], _, _, m => by cases m
  | a::as, ok, t, mem => by
    rcases List.mem_cons.mp mem with eq | m
    · exact eq.symm ▸ formType ds fr gs a ok.1
    · exact formTypes ds fr gs as ok.2 _ m
end

/-- Syntactic recipes at a constant leaf. The schema case uses the
first-occurrence argument order of the live owner. The undefined case
uses the actual fixed-name permissive rule. Equality has its own schema. -/
inductive ConstUse (sig : ArticleSignature) (ds : List OwnerDecl) (c : Const) : Ty → Prop
  | undefined (n : Name) (a : Ty) (identity : c = .mk n .undefined)
      (owner : OwnerEnv ds ("hol:const." ++ n.component) = some (declaredUndefinedConstantRule n.component))
      (type : SupportedTy ds a) : ConstUse sig ds c a
  | schema (schema : HolTy) (ts : List Ty)
      (owner : OwnerEnv ds ("hol:const." ++ constName c) = some (articleConstantSchemaRule (constName c) schema))
      (length : ts.length = schema.articleVars.length) (scope : TysOverSig sig.operator ts)
      (types : SupportedTys ds ts) (names : SchemaOver sig schema) :
      ConstUse sig ds c (interpret sig (assignment schema.articleVars ts) schema)
  | equality (a : Ty) (identity : c = Const.equality) (type : SupportedTy ds a) :
      ConstUse sig ds c (Ty.equality a)

def SupportedSource (sig : ArticleSignature) (ds : List OwnerDecl) : SourceTerm → Prop
  | .const c a => ConstUse sig ds c a
  | .var n a => VarOverSig sig.operator ⟨n,a⟩ ∧ SupportedTy ds a
  | .abs n a b => (VarOverSig sig.operator ⟨n,a⟩ ∧ SupportedTy ds a) ∧ SupportedSource sig ds b
  | .app f x => SupportedSource sig ds f ∧ SupportedSource sig ds x

def TypedOperand (sig : ArticleSignature) (ds : List OwnerDecl) (z : CanonicalTerm) :=
  ∃ src : SourceTerm, src.toDB [] = z.term ∧ SupportedSource sig ds src

private theorem variables_over (sig : ArticleSignature) (ds : List OwnerDecl) :
    ∀ (src : SourceTerm) (bs : List SourceVar), SupportedSource sig ds src → FreeOverSig sig.operator (src.toDB bs)
  | .const .., _, _ => by simp [SourceTerm.toDB,FreeOverSig]
  | .var n a, bs, ok => by
    simp only [SourceTerm.toDB]
    cases boundIndex (⟨n,a⟩ : SourceVar) bs <;> first | exact ok.1 | trivial
  | .app f x, bs, ok => by
    simpa [SourceTerm.toDB,FreeOverSig] using
      And.intro (variables_over sig ds f bs ok.1) (variables_over sig ds x bs ok.2)
  | .abs n a b, bs, ok => by
    simpa [SourceTerm.toDB,FreeOverSig] using variables_over sig ds b (⟨n,a⟩::bs) ok.2

private theorem variableFormation (ds : List OwnerDecl) (fr : Frame) (gs : List Sequent)
    (n : Name) (A : Ty) (ok : SupportedTy ds A) :
    Base (OwnerEnv ds) fr gs (jd "hol.tm" [varT n.component (encTy A),encTy A]) := by
  apply Base.issue (name:="hol:tm.var") (args:=[str n.component,encTy A])
    (ps:=[givenTm (str n.component),jd "hol.ty" [encTy A]]) (owner_base (r:=tmVarRule) rfl ds) rfl
  simpa using And.intro (Base.literal (OwnerEnv ds) fr gs (str n.component)) (formType ds fr gs A ok)

theorem formSource (fr : Frame) (gs : List Sequent) (sig : ArticleSignature) (ds : List OwnerDecl)
    (src : SourceTerm) (a : Ty) (ok : SupportedSource sig ds src) (well : src.inferType = some a) :
    Base (OwnerEnv ds) fr gs (jd "hol.tm" [encDB (src.toDB []),encTy a]) := by
  cases src with
  | const c A =>
    simp only [SourceTerm.inferType.eq_1,Option.some.injEq] at well
    subst a
    simp only [SourceTerm.toDB,encDB]
    cases ok with
    | undefined n A identity owner type =>
      subst c
      apply Base.issue owner (undefinedConstant_instance fr n.component (encTy A))
      simpa using formType ds fr gs A type
    | schema schema ts owner len scope types names =>
      apply Base.issue owner (articleConstantSchema_instance sig fr _ schema ts len scope names)
      intro t ht
      obtain ⟨a,ma,rfl⟩ := List.mem_map.mp ht
      obtain ⟨a,m,rfl⟩ := List.mem_map.mp ma
      exact formTypes ds fr gs ts types a m
    | equality A ident type =>
      subst c
      rw [encTy_equality]
      apply Base.issue (name:="hol:const.=") (owner_base (r:=newConstantRule "=" equalitySchema) rfl ds)
        (equality_instance fr (encTy A))
      simpa using formType ds fr gs A type
  | var n A =>
    simp only [SourceTerm.inferType.eq_2,Option.some.injEq] at well
    subst a
    simpa [SourceTerm.toDB,boundIndex,encDB] using variableFormation ds fr gs n A ok.2
  | app F X =>
    have h := (DBTerm.inferType_toDB [] (.app F X)).trans well
    rw [SourceTerm.toDB] at h
    obtain ⟨d,hf,hx⟩ := DBTerm.inferType_app_eq_some_iff.mp h
    have ff := formSource fr gs sig ds F _ ok.1 ((DBTerm.inferType_toDB [] F).symm.trans hf)
    have xx := formSource fr gs sig ds X _ ok.2 ((DBTerm.inferType_toDB [] X).symm.trans hx)
    simp only [encTy_function] at ff
    simp only [SourceTerm.toDB,encDB]
    apply Base.issue (name:="hol:tm.comb") (owner_base (r:=tmCombRule) rfl ds)
      (args:=[encDB (F.toDB []),encDB (X.toDB []),encTy d,encTy a])
      (ps:=[jd "hol.tm" [encDB (F.toDB []),funT (encTy d) (encTy a)],jd "hol.tm" [encDB (X.toDB []),encTy d]]) rfl
    simpa using And.intro ff xx
  | abs n A B =>
    simp only [SourceTerm.inferType.eq_4,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at well
    obtain ⟨cod,hcod,rfl⟩ := well
    let v : SourceVar := ⟨n,A⟩
    have hv := variableFormation ds fr gs n A ok.1.2
    have hb := formSource fr gs sig ds B cod ok.2 hcod
    have typedBody := (DBTerm.inferType_toDB [] B).trans hcod
    have safe : Term.supportedAt 0 (encDB (B.toDB [])) = true := encDB_supported _ [] cod typedBody
    have computed := encDB_closeFreeAt sig.operator v ok.1.1 (B.toDB []) 0 (variables_over sig ds B [] ok.2) safe
    have closed : abstractVal (encVar v) (encDB (B.toDB [])) = some (encDB (B.toDB [v])) := by
      rw [show B.toDB [v] = DBTerm.closeFreeAt v 0 (B.toDB []) from (ArticleTyping.close_named v B []).symm,computed]
      simp [abstractVal,encVar_supported,safe,abstractT]
    rw [SourceTerm.toDB,encDB,encTy_function]
    apply Base.issue (name:="hol:tm.abs") (owner_base (r:=tmAbsRule) rfl ds) (ArticleTyping.absInstance fr n.component _ _ _ _ closed)
    simpa using And.intro hv hb
termination_by sizeOf src

theorem formOperand (ds : List OwnerDecl) (fr : Frame) (gs : List Sequent)
    (sig : ArticleSignature) (z : CanonicalTerm) (ok : TypedOperand sig ds z) :
    Base (OwnerEnv ds) fr gs (jd "hol.tm" [encCT z,encTy z.ty]) := by
  obtain ⟨src,db,good⟩ := ok
  have ht := DBTerm.inferType_toDB [] src
  simp only [List.map_nil,db] at ht
  simpa only [db,encCT] using formSource fr gs sig ds src z.ty good (ht.symm.trans z.checked)

end Mettapedia.Logic.TierZero.Adequacy.HOL.OwnerTyping
