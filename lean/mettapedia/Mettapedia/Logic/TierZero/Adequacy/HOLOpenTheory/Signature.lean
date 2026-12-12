module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Formation
public import Mettapedia.Logic.TierZero.Adequacy.HOLOps

/-! Extensional hypothesis sets for the article rules. Set order and repetition
are unobservable. Erasure additionally needs identity reflection at the removed
term, since an article atom contains only the printed component of each name. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

private theorem fieldsAtZero_flds (xs : List Tm) : fieldsAtZero (flds xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons _ _ ih => simp [flds,fieldsAtZero,ih]

@[simp] theorem setMembers_setT (xs : List Tm) : setMembers (setT xs) = some xs := by
  change fieldsAtZero (flds xs) = some xs
  exact fieldsAtZero_flds xs

theorem encSet_exists (H : Finset CanonicalTerm) : ∃ s, EncSet s H := by
  classical
  refine ⟨setT (H.toList.map encCT),_,setMembers_setT _,?_⟩
  simp

private theorem members_iff {s : Tm} {xs : List Tm} (hs : setMembers s = some xs)
    (H : Finset CanonicalTerm) :
    EncSet s H ↔ ∀ m, m ∈ xs ↔ ∃ h ∈ H, encCT h = m := by
  simp [EncSet,hs]

theorem encSet_singleton_iff (s : Tm) (x : CanonicalTerm) :
    singletonOfOk s (encCT x) = true ↔ EncSet s {x} := by
  cases hs : setMembers s with
  | none => simp [singletonOfOk,EncSet,hs]
  | some ms =>
    rw [members_iff hs]
    simp only [singletonOfOk,hs,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true,
      decide_eq_true_eq,Finset.mem_singleton,exists_eq_left]
    constructor
    · rintro ⟨nonempty,all⟩ m
      constructor
      · exact fun hm => (all m hm).symm
      · rintro rfl
        cases ms with
        | nil => cases nonempty
        | cons a rest => have h := all a List.mem_cons_self; rw [← h]; exact List.mem_cons_self
    · intro h
      constructor
      · cases ms with
        | nil => exact False.elim (List.not_mem_nil ((h _).2 rfl))
        | cons => rfl
      · exact fun m hm => ((h m).mp hm).symm

theorem encSet_union_iff {g d : Tm} {G D : Finset CanonicalTerm}
    (hg : EncSet g G) (hd : EncSet d D) (u : Tm) :
    unionOfOk u g d = true ↔ EncSet u (G ∪ D) := by
  obtain ⟨gs,rg,ig⟩ := hg
  obtain ⟨ds,rd,id'⟩ := hd
  cases ru : setMembers u with
  | none => simp [unionOfOk,EncSet,ru]
  | some us =>
    rw [members_iff ru]
    simp only [unionOfOk,ru,rg,rd,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,Finset.mem_union]
    constructor
    · rintro ⟨⟨sub,gl⟩,dl⟩ m
      constructor
      · intro hm
        rcases sub m hm with left | right
        · obtain ⟨x,hx,rfl⟩ := (ig m).mp left
          exact ⟨x,Or.inl hx,rfl⟩
        · obtain ⟨x,hx,rfl⟩ := (id' m).mp right
          exact ⟨x,Or.inr hx,rfl⟩
      · rintro ⟨x,hx,rfl⟩
        rcases hx with hg | hd
        · exact gl _ ((ig _).2 ⟨_,hg,rfl⟩)
        · exact dl _ ((id' _).2 ⟨_,hd,rfl⟩)
    · intro h
      refine ⟨⟨?_,?_⟩,?_⟩
      · intro m hm
        obtain ⟨x,hx,rfl⟩ := (h m).mp hm
        rcases hx with hg | hd
        · exact Or.inl ((ig _).2 ⟨_,hg,rfl⟩)
        · exact Or.inr ((id' _).2 ⟨_,hd,rfl⟩)
      · intro m hm; obtain ⟨x,hx,rfl⟩ := (ig m).mp hm
        exact (h _).2 ⟨_,Or.inl hx,rfl⟩
      · intro m hm; obtain ⟨x,hx,rfl⟩ := (id' m).mp hm
        exact (h _).2 ⟨_,Or.inr hx,rfl⟩

theorem encSet_remove_iff {g : Tm} {G : Finset CanonicalTerm} (hg : EncSet g G)
    (x : CanonicalTerm) (faithful : ∀ y ∈ G, encCT y = encCT x → y = x) (r : Tm) :
    removeOfOk r (encCT x) g = true ↔ EncSet r (G.erase x) := by
  obtain ⟨gs,rg,ig⟩ := hg
  cases rr : setMembers r with
  | none => simp [removeOfOk,EncSet,rr]
  | some rs =>
    rw [members_iff rr]
    simp only [removeOfOk,rr,rg,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      decide_eq_true_eq,Finset.mem_erase]
    constructor
    · rintro ⟨sub,all⟩ m
      constructor
      · intro hm
        obtain ⟨hg,ne⟩ := sub m hm
        obtain ⟨y,hy,rfl⟩ := (ig _).1 hg
        exact ⟨y,⟨fun e => ne (congrArg encCT e),hy⟩,rfl⟩
      · rintro ⟨y,⟨ne,hy⟩,rfl⟩
        exact (all _ ((ig _).2 ⟨y,hy,rfl⟩)).resolve_left (fun e => ne (faithful y hy e))
    · intro h
      constructor
      · intro m hm
        obtain ⟨y,⟨ne,hy⟩,rfl⟩ := (h _).1 hm
        exact ⟨(ig _).2 ⟨_,hy,rfl⟩,fun e => ne (faithful y hy e)⟩
      · intro m hm
        obtain ⟨y,hy,rfl⟩ := (ig _).1 hm
        by_cases e : y = x
        · exact Or.inl (congrArg encCT e)
        · exact Or.inr ((h _).2 ⟨_,⟨e,hy⟩,rfl⟩)

end Mettapedia.Logic.TierZero.Adequacy.HOL

/-! A receiving signature fixes one operator and one constant per printed
component. Free variables also retain their full source identity on the global
name fragment. These conditions suffice for reflecting encoded equality on
open bodies, checked terms, and extensional hypothesis sets. -/
namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory

structure ArticleSignature where
  operator : String → TypeOp
  constant : String → Const

def DBOver (sig : ArticleSignature) : DBTerm → Prop
  | .const c a => c = sig.constant (constName c) ∧ TyOverSig sig.operator a
  | .free v => VarOverSig sig.operator v
  | .bound _ => True
  | .app f x => DBOver sig f ∧ DBOver sig x
  | .abs a b => TyOverSig sig.operator a ∧ DBOver sig b

theorem encDB_injectiveOn (sig : ArticleSignature) {x y : DBTerm}
    (hx : DBOver sig x) (hy : DBOver sig y) (eq : encDB x = encDB y) : x = y := by
  induction x generalizing y with
  | const c a =>
    cases y <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at eq
    obtain ⟨hl,hr⟩ := eq
    obtain ⟨hc,ha⟩ := hx
    obtain ⟨hc',ha'⟩ := hy
    congr 1
    · exact hc.trans ((congrArg sig.constant hl).trans hc'.symm)
    · exact encTy_inj _ ha ha' hr
  | free v =>
    cases y with
    | free w =>
      have s := (encVar_eq_iff _ hx hy).mp eq
      have ⟨hn,ht⟩ := (show v.name = w.name ∧ v.ty = w.ty by simpa [sourceVarSame] using s)
      cases v; cases w; congr
    | _ => simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at eq
  | bound i =>
    cases y <;> simp_all [encDB,constT,varT,combT,bnd,ex,flds,sym,str]
  | app f x ihf ihx =>
    cases y <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at eq
    exact congrArg₂ DBTerm.app (ihf hx.1 hy.1 eq.1) (ihx hx.2 hy.2 eq.2)
  | abs a b ih =>
    cases y <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at eq
    exact congrArg₂ DBTerm.abs (encTy_inj _ hx.1 hy.1 eq.1) (ih hx.2 hy.2 eq.2)

theorem encCT_injectiveOn (sig : ArticleSignature) {x y : CanonicalTerm}
    (hx : DBOver sig x.term) (hy : DBOver sig y.term) (eq : encCT x = encCT y) : x = y :=
  CanonicalTerm.ext_term (encDB_injectiveOn sig hx hy eq)

theorem encSet_reflects (sig : ArticleSignature) {G H : Finset CanonicalTerm} {s : Tm}
    (hg : ∀ x ∈ G, DBOver sig x.term) (hh : ∀ x ∈ H, DBOver sig x.term)
    (sg : EncSet s G) (sh : EncSet s H) : G = H := by
  obtain ⟨gs,rg,ig⟩ := sg
  obtain ⟨hs,rh,ih⟩ := sh
  cases Option.some.inj (rg.symm.trans rh)
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,eq⟩ := (ih _).mp ((ig _).mpr ⟨_,hx,rfl⟩)
    exact encCT_injectiveOn sig (hh y hy) (hg x hx) eq ▸ hy
  · intro hx
    obtain ⟨y,hy,eq⟩ := (ig _).mp ((ih _).mpr ⟨_,hx,rfl⟩)
    exact encCT_injectiveOn sig (hg y hy) (hh x hx) eq ▸ hy

/-- The receiving signature must assign the logical heads their pinned origins. -/
structure LogicalHeads (sig : ArticleSignature) : Prop where
  equality : sig.constant "=" = Const.equality
  boolType : sig.operator "bool" = TypeOp.bool
  functionType : sig.operator "fun" = TypeOp.function

private theorem combination_parts {t : DBTerm} {f x : Tm} (h : encDB t = combT f x) :
    ∃ a b, t = .app a b ∧ encDB a = f ∧ encDB b = x := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h⟩

private theorem constant_parts {t : DBTerm} {n : String} {a : Tm} (h : encDB t = constT n a) :
    ∃ c A, t = .const c A ∧ constName c = n ∧ encTy A = a := by
  cases t <;> simp [encDB,constT,varT,combT,bnd,ex,flds,sym,str] at h
  exact ⟨_,_,rfl,h⟩

theorem funT_inj {a b d e : Tm} (h : funT a b = funT d e) : a = d ∧ b = e := by
  simpa [funT,tyappT,ex,flds,sym,str] using h

/-- Recognizing an equality shape in a checked operand determines an actual
source equality, its checked operands and their common type. The receiver's
assignments for equality and bool are essential here. -/
theorem reflect_equality_shape (sig : ArticleSignature) (logical : LogicalHeads sig)
    (t : CanonicalTerm) (domain l r : Tm) (clean : DBOver sig t.term)
    (shape : encCT t = eqT domain l r) :
    ∃ x y : CanonicalTerm, CanonicalTerm.EqualityViewSemantics t x y ∧
      encTy x.ty = domain ∧ encCT x = l ∧ encCT y = r ∧
      DBOver sig x.term ∧ DBOver sig y.term ∧ TyOverSig sig.operator x.ty := by
  obtain ⟨f,v,root,hf,hv⟩ := combination_parts shape
  obtain ⟨k,u,fIs,hk,hu⟩ := combination_parts hf
  obtain ⟨c,A,kIs,hc,ann⟩ := constant_parts hk
  have typ := t.checked
  rw [root,fIs,kIs] at typ clean
  obtain ⟨b,tfun,tv⟩ := DBTerm.inferType_app_eq_some_iff.mp typ
  obtain ⟨a,tk,tu⟩ := DBTerm.inferType_app_eq_some_iff.mp tfun
  simp only [DBTerm.inferType.eq_1,Option.some.injEq] at tk
  subst A
  obtain ⟨⟨⟨registered,types⟩,uOver⟩,vOver⟩ := clean
  have ca : c = Const.equality := registered.trans ((congrArg sig.constant hc).trans logical.equality)
  have aOver : TyOverSig sig.operator a := types.2.1
  have bOver : TyOverSig sig.operator b := types.2.2.1.2.1
  have resOver : TyOverSig sig.operator t.ty := types.2.2.1.2.2.1
  rw [encTy_function,encTy_function] at ann
  have pair := funT_inj ann
  have tail := funT_inj pair.2
  have ab := encTy_inj sig.operator aOver bOver (pair.1.trans tail.1.symm)
  have boolOver : TyOverSig sig.operator Ty.bool := ⟨logical.boolType.symm,trivial⟩
  have res := encTy_inj sig.operator resOver boolOver (tail.2.trans encTy_bool.symm)
  refine ⟨⟨u,a,tu⟩,⟨v,b,tv⟩,⟨ab,?_⟩,pair.1,hu,hv,uOver,vOver,aOver⟩
  simp [CanonicalTerm.equalityDB,Ty.equality,root,fIs,kIs,ca,ab,res]

end Mettapedia.Logic.TierZero.Adequacy.HOL
