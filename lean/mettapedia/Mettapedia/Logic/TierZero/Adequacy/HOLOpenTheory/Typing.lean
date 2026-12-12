module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Formation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Names
public import Mettapedia.Languages.OpenTheory.SourceBinding
import all Init.Data.Repr

/-! Deriving article formation from given string atoms alone. The maximum
constructor arity is a property of the installed reader. No theorem or typing
judgment is imported to establish formation. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleTyping
open Mettapedia.Logic.TierZero Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources

def WithData (fr : Frame) (j : Tm) : Prop :=
  ∃ cites : List Tm, Derivable (presOf (articleEnv 4) fr) (cites.map givenTm) j

theorem mono {P : Presentation} {hs ks : List P.J} (sub : ∀ t ∈ hs, t ∈ ks)
    {j : P.J} (p : Derivable P hs j) : Derivable P ks j := by
  induction p with
  | hyp h => exact .hyp (sub _ h)
  | rule h _ ih => exact .rule h ih

theorem data (fr : Frame) (t : Tm) : WithData fr (givenTm t) :=
  ⟨[t],.hyp List.mem_cons_self⟩

private theorem pool (fr : Frame) (ps : List Tm) (ok : ∀ x ∈ ps, WithData fr x) :
    ∃ cites : List Tm, ∀ x ∈ ps, Derivable (presOf (articleEnv 4) fr) (cites.map givenTm) x := by
  induction ps with
  | nil => exact ⟨[],by simp⟩
  | cons p tail ih =>
    obtain ⟨left,hp⟩ := ok p List.mem_cons_self
    obtain ⟨right,ht⟩ := ih (fun x m => ok x (List.mem_cons_of_mem _ m))
    refine ⟨left ++ right,?_⟩
    intro x m; rw [List.map_append]
    rcases List.mem_cons.mp m with rfl | m
    · exact mono (fun _ z => List.mem_append_left _ z) hp
    · exact mono (fun _ z => List.mem_append_right _ z) (ht x m)

theorem issue {fr : Frame} {name : String} {ru : Rule} {args ps : List Tm} {j : Tm}
    (registered : articleEnv 4 name = some ru) (instanceOK : ru.instance fr args = some (ps,j))
    (ready : ∀ x ∈ ps, WithData fr x) : WithData fr j := by
  obtain ⟨cites,all⟩ := pool fr ps ready
  refine ⟨cites,.rule (r := name) (a := args) ?_ (fun x mem _ => all x mem)⟩
  simpa only [presOf,registered] using instanceOK

private theorem registered (n : Nat) (ok : n ≤ 4) :
    articleEnv 4 (s!"ot:typeop.{n}") = some (articleTypeOpRule n) := by
  interval_cases n <;> rfl

mutual
def SupportedTy : Ty → Prop
  | .var _ => True
  | .op _ as => as.length ≤ 4 ∧ SupportedTys as
def SupportedTys : List Ty → Prop
  | [] => True
  | a::as => SupportedTy a ∧ SupportedTys as
end

abbrev typing (t a : Tm) := jd "hol.tm" [t,a]

theorem typeVar (fr : Frame) (n : String) : WithData fr (jd "hol.ty" [tyvarT n]) := by
  apply issue (name := "hol:ty.var") (args := [str n]) (ps := [givenTm (str n)]) rfl rfl
  simpa using data fr (str n)

theorem typeOp (fr : Frame) (n : String) (ts : List Tm) (bound : ts.length ≤ 4)
    (args : ∀ t ∈ ts, WithData fr (jd "hol.ty" [t])) : WithData fr (jd "hol.ty" [tyappT n ts]) := by
  apply issue (registered ts.length bound) (articleTypeOp_instance fr n ts)
  intro x mem
  rcases List.mem_cons.mp mem with rfl | mem
  · exact data _ _
  · obtain ⟨t,m,rfl⟩ := List.mem_map.mp mem
    exact args t m

mutual
theorem formType (fr : Frame) : ∀ t : Ty, SupportedTy t → WithData fr (jd "hol.ty" [encTy t])
  | .var n, _ => typeVar fr n.component
  | .op op as, ok => by
    refine typeOp fr _ _ (by simpa [encTys_eq_map] using ok.1) ?_
    intro v mem
    rw [encTys_eq_map] at mem
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp mem
    exact formTypes fr as ok.2 a m
theorem formTypes (fr : Frame) : ∀ as : List Ty, SupportedTys as →
    ∀ a ∈ as, WithData fr (jd "hol.ty" [encTy a])
  | [], _, _, m => by cases m
  | a::as, ok, t, mem => by
    rcases List.mem_cons.mp mem with eq | m
    · exact eq.symm ▸ formType fr a ok.1
    · exact formTypes fr as ok.2 t m
end

theorem freeVariable (fr : Frame) (n : String) (a : Tm) (typed : WithData fr (jd "hol.ty" [a])) :
    WithData fr (typing (varT n a) a) := by
  apply issue (name := "hol:tm.var") (args := [str n,a]) (ps := [givenTm (str n),jd "hol.ty" [a]]) rfl rfl
  simpa using And.intro (data fr (str n)) typed

theorem constant (fr : Frame) (n : String) (a : Tm) (typed : WithData fr (jd "hol.ty" [a])) :
    WithData fr (typing (constT n a) a) := by
  apply issue (name := "ot:const") rfl (articleConst_instance fr n a)
  simpa using And.intro (data fr (str n)) typed

theorem application (fr : Frame) (f x a b : Tm)
    (hf : WithData fr (typing f (funT a b))) (hx : WithData fr (typing x a)) :
    WithData fr (typing (combT f x) b) := by
  apply issue (name := "hol:tm.comb") (args := [f,x,a,b])
    (ps := [typing f (funT a b),typing x a]) rfl rfl
  simpa using And.intro hf hx

/-- Close a named source binder after resolving all nearer binders. -/
theorem close_named (v : SourceVar) (src : SourceTerm) (bs : List SourceVar) :
    DBTerm.closeFreeAt v bs.length (src.toDB bs) = src.toDB (bs ++ [v]) := by
  cases src with
  | const => simp [SourceTerm.toDB,DBTerm.closeFreeAt]
  | var n a =>
    simp only [SourceTerm.toDB,boundIndex_append_last]
    cases boundIndex (⟨n,a⟩ : SourceVar) bs with
    | some i => simp [DBTerm.closeFreeAt]
    | none =>
      by_cases eq : v = (⟨n,a⟩ : SourceVar)
      · subst v; simp
      · simp [DBTerm.closeFreeAt,eq,Ne.symm eq]
  | app f x => simp [SourceTerm.toDB,DBTerm.closeFreeAt,close_named v f bs,close_named v x bs]
  | abs n a b =>
    simp only [SourceTerm.toDB,DBTerm.closeFreeAt,DBTerm.abs.injEq,true_and]
    exact close_named v b (⟨n,a⟩::bs)
termination_by sizeOf src

/-- Source-side domain of the fixed article spelling. All name atoms used
below are ordinary data citations, collected finitely by WithData. -/
def AllowedSource (op : String → TypeOp) : SourceTerm → Prop
  | .const _ a => SupportedTy a
  | .var n a => VarOverSig op ⟨n,a⟩ ∧ SupportedTy a
  | .app f x => AllowedSource op f ∧ AllowedSource op x
  | .abs n a b => (VarOverSig op ⟨n,a⟩ ∧ SupportedTy a) ∧ AllowedSource op b

theorem variables_over (op : String → TypeOp) : ∀ (src : SourceTerm) (bs : List SourceVar),
    AllowedSource op src → FreeOverSig op (src.toDB bs)
  | .const .., _, _ => by simp [SourceTerm.toDB,FreeOverSig]
  | .var n a, bs, ok => by
    simp only [SourceTerm.toDB]
    cases boundIndex (⟨n,a⟩ : SourceVar) bs <;> first | exact ok.1 | trivial
  | .app f x, bs, ok => by
    simpa [SourceTerm.toDB,FreeOverSig] using
      And.intro (variables_over op f bs ok.1) (variables_over op x bs ok.2)
  | .abs n a b, bs, ok => by
    simpa [SourceTerm.toDB,FreeOverSig] using variables_over op b (⟨n,a⟩::bs) ok.2

theorem absInstance (fr : Frame) (n : String) (a t b body : Tm)
    (close : abstractVal (varT n a) t = some body) :
    tmAbsRule.instance fr [str n,a,t,b,body] =
      some ([typing (varT n a) a,typing t b],typing (bnd a body) (funT a b)) := by
  change (match (match some (typing (varT n a) a), (match some (typing t b),
      (if abstractVal (varT n a) t = some body then some ([] : List Tm) else none) with
      | some x, some xs => some (x::xs) | _,_ => none) with
      | some x, some xs => some (x::xs) | _,_ => none),
      some (typing (bnd a body) (funT a b)) with
      | some xs,some y => some (xs,y) | _,_ => none) = _
  simp only [close,ite_true]

theorem formSource (fr : Frame) (op : String → TypeOp) (src : SourceTerm) (a : Ty)
    (ok : AllowedSource op src) (well : src.inferType = some a) :
    WithData fr (typing (encDB (src.toDB [])) (encTy a)) := by
  cases src with
  | const c A =>
    simp only [SourceTerm.inferType.eq_1,Option.some.injEq] at well
    subst a; simpa [SourceTerm.toDB,encDB] using constant fr (constName c) _ (formType fr A ok)
  | var n A =>
    simp only [SourceTerm.inferType.eq_2,Option.some.injEq] at well
    subst a
    simpa [SourceTerm.toDB,boundIndex,encDB] using freeVariable fr n.component _ (formType fr A ok.2)
  | app F X =>
    have h := (DBTerm.inferType_toDB [] (.app F X)).trans well
    rw [SourceTerm.toDB] at h
    obtain ⟨domain,hf,hx⟩ := DBTerm.inferType_app_eq_some_iff.mp h
    have ff := formSource fr op F _ ok.1 ((DBTerm.inferType_toDB [] F).symm.trans hf)
    have xx := formSource fr op X _ ok.2 ((DBTerm.inferType_toDB [] X).symm.trans hx)
    simp only [encTy_function] at ff
    simpa [SourceTerm.toDB,encDB] using application fr _ _ _ _ ff xx
  | abs n A B =>
    simp only [SourceTerm.inferType.eq_4,Option.bind_eq_bind,Option.bind_eq_some_iff,
      Option.pure_def,Option.some.injEq] at well
    obtain ⟨cod,hcod,rfl⟩ := well
    let v : SourceVar := ⟨n,A⟩
    have hv := freeVariable fr n.component _ (formType fr A ok.1.2)
    have hb := formSource fr op B cod ok.2 hcod
    have typedBody := (DBTerm.inferType_toDB [] B).trans hcod
    have safe : Term.supportedAt 0 (encDB (B.toDB [])) = true := encDB_supported _ [] cod typedBody
    have computed := encDB_closeFreeAt op v ok.1.1 (B.toDB []) 0 (variables_over op B [] ok.2) safe
    have closed : abstractVal (encVar v) (encDB (B.toDB [])) = some (encDB (B.toDB [v])) := by
      rw [show B.toDB [v] = DBTerm.closeFreeAt v 0 (B.toDB []) from (close_named v B []).symm,computed]
      simp [abstractVal,encVar_supported,safe,abstractT]
    rw [SourceTerm.toDB,encDB,encTy_function]
    apply issue (name := "hol:tm.abs") rfl (absInstance fr n.component _ _ _ _ closed)
    simpa using And.intro hv hb
termination_by sizeOf src

open ArticleNames

private theorem normTys_length : ∀ as, (normTys as).length = as.length
  | [] => rfl
  | _::as => by simp [normTys,normTys_length as]

mutual
private theorem normalized_supported : ∀ a : Ty, SupportedTy a → SupportedTy (normTy a)
  | .var _, _ => trivial
  | .op _ as, ok => ⟨by simpa only [normTys_length] using ok.1, normalized_arguments as ok.2⟩
private theorem normalized_arguments : ∀ as : List Ty, SupportedTys as → SupportedTys (normTys as)
  | [], _ => trivial
  | a::as, ok => ⟨normalized_supported a ok.1,normalized_arguments as ok.2⟩
end

def ArticleArities : SourceTerm → Prop
  | .var _ a | .const _ a => SupportedTy a
  | .app f x => ArticleArities f ∧ ArticleArities x
  | .abs _ a b => SupportedTy a ∧ ArticleArities b
termination_by s => sizeOf s

private theorem normalized_allowed : ∀ src : SourceTerm,
    ArticleArities src → AllowedSource normalizedOperator (normSource src)
  | .var _ a, ok => by
    simp only [normSource,AllowedSource]
    exact ⟨⟨rfl,normTy_over _⟩,normalized_supported a (by simpa only [ArticleArities] using ok)⟩
  | .const _ a, ok => by
    simp only [normSource,AllowedSource]
    exact normalized_supported a (by simpa only [ArticleArities] using ok)
  | .app f x, ok => by
    simp only [normSource,AllowedSource]
    simp only [ArticleArities] at ok
    exact ⟨normalized_allowed _ ok.1,normalized_allowed _ ok.2⟩
  | .abs n a b, ok => by
    simp only [normSource,AllowedSource]
    simp only [ArticleArities] at ok
    exact ⟨⟨⟨rfl,normTy_over _⟩,normalized_supported _ ok.1⟩,normalized_allowed _ ok.2⟩
termination_by src => sizeOf src

/-- All typed source terms over the installed arities admit formation using
only finite ordinary data citations, including nested and shadowed binders.
Names in the result are full component-preserving article string values. -/
theorem qualified_formation (fr : Frame) (sig : Signature) (src : SourceTerm) {a : Ty}
    (names : SourceOver sig src) (arities : ArticleArities src) (h : src.inferType = some a) :
    WithData fr (typing (term (src.toDB [])) (ty a)) := by
  have proof := formSource fr normalizedOperator (normSource src) (normTy a)
    (normalized_allowed _ arities) (normSource_typed sig src a names h)
  have read := normSource_toDB sig src [] names (by simp)
  simp only [List.map_nil] at read
  rwa [read,encDB_norm,encTy_norm] at proof

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleTyping
