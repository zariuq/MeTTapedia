import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Signature

/-! Full names for article atoms. A dot separates two components, and a
backslash quotes a literal dot or backslash *in a component*. The result is a
string value: a source adapter must additionally quote it in the target
language when emitting MeTTa text. The receiver separately resolves symbol
provenance by full name. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleNames
open Mettapedia.Languages.OpenTheory
open Mettapedia.Logic.TierZero.Kernel2
open Mettapedia.Languages.HOLLight.DefinitionAdapters (sourceOperatorName)

private def escape : List Char → List Char
  | [] => []
  | c::cs => if c = '.' ∨ c = '\\' then '\\'::c::escape cs else c::escape cs

private def join : List String → String → List Char
  | [], s => escape s.toList
  | s::ss, last => escape s.toList ++ '.' :: join ss last

def key (n : Name) : String := String.ofList (join n.namespaceComponents n.component)

private def split : List Char → List Char × List (List Char)
  | [] => ([],[])
  | '\\' :: c :: cs => let (h,t) := split cs; (c::h,t)
  | '.' :: cs => let (h,t) := split cs; ([],h::t)
  | c :: cs => let (h,t) := split cs; (c::h,t)

private theorem split_escape (xs tail : List Char) :
    split (escape xs ++ tail) = (xs ++ (split tail).1,(split tail).2) := by
  induction xs with
  | nil => simp [escape]
  | cons c cs ih =>
    by_cases dot : c = '.'
    · subst c; simp [escape,split,ih]
    by_cases slash : c = '\\'
    · subst c; simp [escape,split,ih]
    · simp [escape,dot,slash,split,ih]

private def components (cs : List Char) :=
  ((split cs).1 :: (split cs).2).map String.ofList

private theorem components_join (ns : List String) (s : String) :
    components (join ns s) = ns ++ [s] := by
  induction ns with
  | nil =>
    have eq := split_escape s.toList []
    simp [components,join, split, List.append_nil] at eq ⊢
    rw [eq]; simp
  | cons h t ih =>
    simp [components, join,split_escape,split] at ih ⊢
    exact ih

theorem key_injective : Function.Injective key := by
  intro n m h
  have eq := congrArg (fun s : String => (components s.toList).reverse) h
  simp [key,components_join] at eq
  cases n; cases m; simp_all

private def partsName (s : String) : Name :=
  match (components s.toList).reverse with
  | [] => .global ""
  | last :: rev => ⟨rev.reverse,last⟩

private theorem partsName_key (n : Name) : partsName (key n) = n := by
  cases n
  simp [partsName,key,components_join]

/-- At the trust boundary, a lexical value must have a canonical preimage. -/
def readKey (s : String) : Option Name :=
  let n := partsName s
  if key n = s then some n else none

theorem readKey_iff (s : String) (n : Name) : readKey s = some n ↔ key n = s := by
  constructor
  · intro h
    dsimp only [readKey] at h
    split at h
    · rename_i eq; cases Option.some.inj h; exact eq
    · cases h
  · rintro rfl
    simp [readKey,partsName_key]

theorem malformed_key : readKey "\\q" = none := by decide +kernel

/-- The receiving spelling for the built-in arrow and an article operator
literally named "fun" is a swap. Both names can occur in the same article. -/
def operatorKey (n : Name) : String := Equiv.swap "->" "fun" (key n)

theorem reader_operatorKey (n : Name) :
    operatorKey n = (if key n = "->" then "fun" else if key n = "fun" then "->" else key n) := by
  by_cases arrow : key n = "->"
  · simp [operatorKey,arrow]
  by_cases fn : key n = "fun"
  · simp [operatorKey,fn]
  · simp [operatorKey,Equiv.swap_apply_of_ne_of_ne arrow fn,arrow,fn]

example : operatorKey (.global "->") = "fun" ∧ operatorKey (.global "fun") = "->" := by decide

private def opname : TypeOp → Name | .mk n _ => n
private def cname : Const → Name | .mk n _ => n

/-- The article permits at most one provenance for each full name in each of
the two namespaces (constants and type operators). -/
structure Signature where
  operator : Name → TypeOp
  constant : Name → Const

mutual
def ty : Ty → Tm
  | .var n => tyvarT (key n)
  | .op op as => tyappT (operatorKey (opname op)) (tys as)
def tys : List Ty → List Tm
  | [] => []
  | a::as => ty a :: tys as
end

def term : DBTerm → Tm
  | .const c a => constT (key (cname c)) (ty a)
  | .free x => varT (key x.name) (ty x.ty)
  | .bound i => .idx i
  | .app f x => combT (term f) (term x)
  | .abs a b => bnd (ty a) (term b)

mutual
def TypeOver (s : Signature) : Ty → Prop
  | .var _ => True
  | .op op as => op = s.operator (opname op) ∧ TypesOver s as
def TypesOver (s : Signature) : List Ty → Prop
  | [] => True
  | a::as => TypeOver s a ∧ TypesOver s as
end

def TermOver (s : Signature) : DBTerm → Prop
  | .bound _ => True
  | .free v => TypeOver s v.ty
  | .const c a => c = s.constant (cname c) ∧ TypeOver s a
  | .app f x => TermOver s f ∧ TermOver s x
  | .abs a b => TypeOver s a ∧ TermOver s b

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
mutual
theorem ty_inj (s : Signature) : ∀ {a b}, TypeOver s a → TypeOver s b → ty a = ty b → a = b
  | .var n,.var m,_,_,e => by
    simp [ty,tyvarT,ex,flds,sym,str] at e
    exact congrArg Ty.var (key_injective e)
  | .op op as,.op op' bs,⟨hl,ha⟩,⟨hr,hb⟩,e => by
    simp [ty,tyappT,ex,flds,sym,str] at e
    have same := key_injective ((Equiv.swap "->" "fun").injective e.1)
    exact congrArg₂ Ty.op (hl.trans ((congrArg s.operator same).trans hr.symm))
      (tys_inj s ha hb (flds_inj e.2))
  | .var _,.op _ _,_,_,e | .op _ _,.var _,_,_,e => by simp [ty,tyvarT,tyappT,ex,flds,sym,str] at e
theorem tys_inj (s : Signature) : ∀ {as bs}, TypesOver s as → TypesOver s bs → tys as = tys bs → as = bs
  | [], [], _, _, _ => rfl
  | [], _::_, _, _, e | _::_, [], _, _, e => by simp [tys] at e
  | _::_, _::_, ⟨hl,ha⟩,⟨hr,hb⟩,e => by
    have ⟨x,y⟩ := List.cons.inj e
    exact congrArg₂ List.cons (ty_inj s hl hr x) (tys_inj s ha hb y)
end

theorem term_inj (s : Signature) {a b} (ha : TermOver s a) (hb : TermOver s b)
    (e : term a = term b) : a = b := by
  induction a generalizing b with
  | const c t =>
    cases b <;> simp [term,constT,varT,combT,bnd,ex,flds,sym,str] at e
    obtain ⟨l,r⟩ := e
    exact congrArg₂ DBTerm.const (ha.1.trans ((congrArg s.constant (key_injective l)).trans hb.1.symm))
      (ty_inj s ha.2 hb.2 r)
  | free v =>
    cases b <;> simp [term,constT,varT,combT,bnd,ex,flds,sym,str] at e
    rename_i w
    have hn := key_injective e.1
    have ht := ty_inj s ha hb e.2
    cases v; cases w; congr
  | bound i =>
    cases b <;> simp_all [term,constT,varT,combT,bnd,ex,flds,sym,str]
  | app f x ihf ihx =>
    cases b <;> simp [term,constT,varT,combT,bnd,ex,flds,sym,str] at e
    exact congrArg₂ DBTerm.app (ihf ha.1 hb.1 e.1) (ihx ha.2 hb.2 e.2)
  | abs t body ih =>
    cases b
    all_goals simp [term,constT,varT,combT,bnd,ex,flds,sym,str] at e
    exact congrArg₂ DBTerm.abs (ty_inj s ha.1 hb.1 e.1) (ih ha.2 hb.2 e.2)

/-- The receiving interpretation renames the symbols to distinct global
components for the existing HOL operations. Its source-provenance table is
described by Signature; kernel data alone cannot reconstruct a definition. -/
def normVarName (n : Name) : Name := .global (key n)
def normOp (o : TypeOp) : TypeOp := .mk (normVarName (opname o)) .undefined
def normConst (c : Const) : Const := .mk (normVarName (cname c)) .undefined

mutual
def normTy : Ty → Ty
  | .var n => .var (normVarName n)
  | .op o args => .op (normOp o) (normTys args)
def normTys : List Ty → List Ty
  | [] => []
  | a::as => normTy a :: normTys as
end

def normVar (v : SourceVar) : SourceVar := ⟨normVarName v.name,normTy v.ty⟩
def normDB : DBTerm → DBTerm
  | .const c a => .const (normConst c) (normTy a)
  | .free v => .free (normVar v)
  | .bound i => .bound i
  | .app f x => .app (normDB f) (normDB x)
  | .abs a b => .abs (normTy a) (normDB b)

theorem opName_norm (o : TypeOp) : opName (normOp o) = operatorKey (opname o) := by
  let k := key (opname o)
  change (sourceOperatorName (Name.global k)).component = Equiv.swap "->" "fun" k
  by_cases a : k = "->"
  · rw [a]; decide
  by_cases b : k = "fun"
  · rw [b]; decide
  rw [Equiv.swap_apply_of_ne_of_ne a b]
  simp [sourceOperatorName,Equiv.swap_apply_of_ne_of_ne,Name.global,a,b]

mutual
theorem encTy_norm (t : Ty) : encTy (normTy t) = ty t := by
  cases t with
  | var => rfl
  | op o args => simp only [normTy,encTy,ty,opName_norm,encTys_norm args]
termination_by sizeOf t
theorem encTys_norm (as : List Ty) : encTys (normTys as) = tys as := by
  cases as with
  | nil => rfl
  | cons a rest => simp only [normTys,encTys,tys,encTy_norm a,encTys_norm rest]
termination_by sizeOf as
end

theorem encDB_norm (t : DBTerm) : encDB (normDB t) = term t := by
  induction t with
  | bound => rfl
  | const c a => simp [encDB,normDB,normConst,normVarName,constName,Name.global,term,encTy_norm]
  | free v => simp [encDB,normDB,normVar,normVarName,Name.global,term,encTy_norm]
  | app _ _ f x => simp [normDB,encDB,term,f,x]
  | abs a _ ih => simp [normDB,encDB,term,encTy_norm,ih]

theorem normTy_bool : normTy Ty.bool = Ty.bool := rfl
theorem normTy_function (a b : Ty) :
    normTy (Ty.function a b) = Ty.function (normTy a) (normTy b) := rfl

theorem normDB_typed {t : DBTerm} {ctx : List Ty} {a : Ty}
    (well : t.inferType ctx = some a) :
    (normDB t).inferType (ctx.map normTy) = some (normTy a) := by
  induction t generalizing ctx a with
  | const c t =>
    simp at well
    simp [normDB,well]
  | free v =>
    simp at well
    simp [normDB,normVar,well]
  | bound i =>
    rw [DBTerm.inferType.eq_3] at well
    rw [normDB,DBTerm.inferType.eq_3]
    simp [List.getElem?_map,well]
  | app f x inf inx =>
    obtain ⟨d,hf,hx⟩ := DBTerm.inferType_app_eq_some_iff.mp well
    exact DBTerm.inferType_app_eq_some_iff.mpr ⟨_,(normTy_function d a) ▸ inf hf,inx hx⟩
  | abs A body ih =>
    obtain ⟨B,hb,rfl⟩ := DBTerm.inferType_abs_eq_some_iff.mp well
    exact DBTerm.inferType_abs_eq_some_iff.mpr ⟨_,ih hb,normTy_function _ _⟩

def normChecked (t : CanonicalTerm) : CanonicalTerm :=
  ⟨normDB t.term,normTy t.ty,normDB_typed t.checked⟩

theorem normChecked_encoding (t : CanonicalTerm) : encCT (normChecked t) = term t.term :=
  encDB_norm t.term

/-- The receiving interpretation on the globally relabelled source. -/
def normalizedOperator (s : String) : TypeOp :=
  .mk (.global (Equiv.swap "->" "fun" s)) .undefined

mutual
theorem normTy_over : ∀ a : Ty, TyOverSig normalizedOperator (normTy a)
  | .var _ => rfl
  | .op o args => by
    refine ⟨?_,normTys_over args⟩
    rw [opName_norm]
    simp [normalizedOperator,operatorKey,normOp,normVarName]
theorem normTys_over : ∀ as : List Ty, TysOverSig normalizedOperator (normTys as)
  | [] => trivial
  | a::as => ⟨normTy_over a,normTys_over as⟩
end

def normSource : SourceTerm → SourceTerm
  | .var n a => .var (normVarName n) (normTy a)
  | .const c a => .const (normConst c) (normTy a)
  | .app f x => .app (normSource f) (normSource x)
  | .abs n a b => .abs (normVarName n) (normTy a) (normSource b)
termination_by s => sizeOf s

def SourceOver (s : Signature) : SourceTerm → Prop
  | .var _ a | .const _ a => TypeOver s a
  | .abs _ a b => TypeOver s a ∧ SourceOver s b
  | .app f x => SourceOver s f ∧ SourceOver s x
termination_by t => sizeOf t

theorem normVar_eq_iff (s : Signature) {v w : SourceVar} (hv : TypeOver s v.ty) (hw : TypeOver s w.ty) :
    normVar v = normVar w ↔ v = w := by
  refine ⟨fun h => ?_,congrArg normVar⟩
  have hn := key_injective (congrArg (fun (t : SourceVar) => t.name.component) h)
  have ht := congrArg (fun (t : SourceVar) => encTy t.ty) h
  change encTy (normTy v.ty) = encTy (normTy w.ty) at ht
  simp only [encTy_norm] at ht
  have same := ty_inj s hv hw ht
  cases v; cases w; congr

theorem normBoundIndex (s : Signature) (v : SourceVar) (bs : List SourceVar)
    (hv : TypeOver s v.ty) (hb : ∀ w ∈ bs, TypeOver s w.ty) :
    boundIndex (normVar v) (bs.map normVar) = boundIndex v bs := by
  induction bs with
  | nil => rfl
  | cons w rest ih =>
    have guards : sourceVarSame (normVar v) (normVar w) = sourceVarSame v w := by
      apply Bool.eq_iff_iff.mpr
      simp only [sourceVarSame_eq_true_iff,normVar_eq_iff s hv (hb _ List.mem_cons_self)]
    simp only [List.map_cons,boundIndex,guards,ih (fun x mem => hb x (List.mem_cons_of_mem _ mem))]

theorem normSource_toDB (s : Signature) (src : SourceTerm) (bs : List SourceVar)
    (ok : SourceOver s src) (hbs : ∀ v ∈ bs, TypeOver s v.ty) :
    (normSource src).toDB (bs.map normVar) = normDB (src.toDB bs) := by
  cases src with
  | const => simp [normSource,SourceTerm.toDB,normDB]
  | var n a =>
    simp only [SourceOver] at ok
    simp only [normSource,SourceTerm.toDB]
    rw [show (⟨normVarName n,normTy a⟩ : SourceVar) = normVar ⟨n,a⟩ from rfl,normBoundIndex s (⟨n,a⟩ : SourceVar) bs ok hbs]
    cases boundIndex (⟨n,a⟩ : SourceVar) bs <;> rfl
  | app f x =>
    simp only [SourceOver] at ok
    simp only [normSource,SourceTerm.toDB,normDB,normSource_toDB s f bs ok.1 hbs,normSource_toDB s x bs ok.2 hbs]
  | abs n a b =>
    simp only [SourceOver] at ok
    simp only [normSource,SourceTerm.toDB,normDB,DBTerm.abs.injEq,true_and]
    apply normSource_toDB s b (⟨n,a⟩ :: bs) ok.2
    simpa using And.intro ok.1 hbs
termination_by sizeOf src

theorem normSource_typed (s : Signature) (src : SourceTerm) (a : Ty)
    (ok : SourceOver s src) (well : src.inferType = some a) :
    (normSource src).inferType = some (normTy a) := by
  rw [← DBTerm.inferType_toDB []]
  have h := normSource_toDB s src [] ok (by simp)
  simp only [List.map_nil] at h ⊢
  rw [h]
  exact normDB_typed ((DBTerm.inferType_toDB [] src).trans well)

example : key ⟨["left"],"p"⟩ = "left.p" := rfl
example : key (.global "left.p") = "left\\.p" := rfl
example : operatorKey (.global "->") = "fun" := by decide
example : operatorKey (.global "fun") = "->" := by decide

end Mettapedia.Logic.TierZero.Adequacy.HOL.ArticleNames
