module

public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Meaning
public import Mettapedia.Logic.TierZero.Adequacy.HOLOpenTheory.Names
public import Mettapedia.Languages.OpenTheory.Binding

/-! Interpretation of successful formation instructions. Free article
constants and operators resolve in the receiver; the operator spelling and
constant component must round-trip. Ordinary string data have no theorem
authority. -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOL
open Mettapedia.Logic.TierZero.LogicalFramework
open Mettapedia.Languages.OpenTheory
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Sources
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings

structure ArticleReceiver (sig : ArticleSignature) extends LogicalHeads sig where
  operatorName : ∀ n, opName (sig.operator n) = n
  constantName : ∀ n, constName (sig.constant n) = n

theorem standardReceiver : ArticleReceiver
    ⟨ArticleNames.normalizedOperator,fun n => .mk (.global n) .undefined⟩ where
  equality := rfl
  boolType := rfl
  functionType := rfl
  constantName _ := rfl
  operatorName n := by
    change (Mettapedia.Languages.HOLLight.DefinitionAdapters.sourceOperatorName _).component = n
    by_cases arrow : n = "->"
    · subst n; decide
    by_cases fn : n = "fun"
    · subst n; decide
    simp [Equiv.swap_apply_of_ne_of_ne arrow fn,
      Mettapedia.Languages.HOLLight.DefinitionAdapters.sourceOperatorName,Equiv.swap_apply_of_ne_of_ne,Name.global,arrow,fn]

namespace FormationMeaning
variable {sig : ArticleSignature} {p : AxiomPolicy}

private theorem length_ok {r : Rule} {fr : Frame} {args kids : List Tm} {j}
    (ok : r.instance fr args = some (kids,j)) : args.length = r.nformals := by
  unfold Rule.instance at ok
  split at ok
  · assumption
  · cases ok

private theorem needName {r : Rule} {fr : Frame} {k : Tm} {ts kids : List Tm} {j}
    (ok : r.instance fr (k::ts) = some (kids,j)) {rest}
    (checks : r.kinds = (.given (pv 0) : Premise).kind :: (Premise.atomKind (pv 0) stringK).kind :: rest) :
    ∃ n, k = str n := by
  have guard : atomKindOk k (sym "string") = true := by
    cases flag : atomKindOk k (sym "string") with
    | true => rfl
    | false =>
      have length := length_ok ok
      unfold Rule.instance at ok
      rw [ite_eq_left length,checks] at ok
      have fail : instKinds fr (substOf (k::ts))
          ((.given (pv 0) : Premise).kind :: (Premise.atomKind (pv 0) stringK).kind :: rest) = none := by
        change (match some (givenTm k), (if atomKindOk k (sym "string") then _ else none) with
          | some x,some xs => some (x::xs) | _,_ => none) = _
        rw [flag]; rfl
      rw [fail] at ok
      cases ok
  simp [atomKindOk,sym] at guard
  cases k with
  | idx => cases guard
  | node h fs =>
    cases h <;> cases fs <;> first | exact ⟨_,rfl⟩ | cases guard

private theorem len1 {xs : List Tm} (h : xs.length = 1) : ∃ a, xs = [a] := by
  cases xs with | nil => simp at h | cons a xs =>
  cases xs <;> simp_all
private theorem len2 {xs : List Tm} (h : xs.length = 2) : ∃ a b, xs = [a,b] := by
  cases xs with | nil => simp at h | cons a xs =>
  obtain ⟨b,rfl⟩ := len1 (by simpa using h)
  exact ⟨a,b,rfl⟩
private theorem len3 {xs : List Tm} (h : xs.length = 3) : ∃ a b c, xs = [a,b,c] := by
  cases xs with | nil => simp at h | cons a xs =>
  obtain ⟨b,c,rfl⟩ := len2 (by simpa using h)
  exact ⟨a,b,c,rfl⟩
private theorem len4 {xs : List Tm} (h : xs.length = 4) : ∃ a b c d, xs = [a,b,c,d] := by
  cases xs with | nil => simp at h | cons a xs =>
  obtain ⟨b,c,d,rfl⟩ := len3 (by simpa using h)
  exact ⟨a,b,c,d,rfl⟩
private theorem len5 {xs : List Tm} (h : xs.length = 5) : ∃ a b c d e, xs = [a,b,c,d,e] := by
  cases xs with | nil => simp at h | cons a xs =>
  obtain ⟨b,c,d,e,rfl⟩ := len4 (by simpa using h)
  exact ⟨a,b,c,d,e,rfl⟩

theorem typeVariable_preserves : PreservesAtoms sig p tyVarRule := by
  intro fr args kids j ok input
  obtain ⟨k,rfl⟩ := len1 (length_ok ok)
  obtain ⟨n,rfl⟩ := needName ok rfl
  change some (_,jd "hol.ty" [tyvarT n]) = _ at ok
  cases Option.some.inj ok
  exact SourceAtom.ty (.var (.global n)) rfl

theorem freeVariable_preserves : PreservesAtoms sig p tmVarRule := by
  intro fr args kids j ok input
  obtain ⟨k,t,rfl⟩ := len2 (length_ok ok)
  obtain ⟨n,rfl⟩ := needName ok rfl
  change some ([givenTm (str n),jd "hol.ty" [t]],jd "hol.tm" [varT n t,t]) = _ at ok
  cases Option.some.inj ok
  obtain ⟨a,rfl,good⟩ := (input (jd "hol.ty" [t]) (by simp)).ty_inv
  exact SourceAtom.tm (CanonicalTerm.free ⟨.global n,a⟩) ⟨rfl,good⟩ good

private theorem fn_shape (logical : LogicalHeads sig) (A : Ty) (good : TyOverSig sig.operator A)
    {a b : Tm} (shape : encTy A = funT a b) :
    ∃ B C, A = .function B C ∧ encTy B = a ∧ encTy C = b ∧ TyOverSig sig.operator B ∧ TyOverSig sig.operator C := by
  cases A with
  | var n => simp [encTy,tyvarT,funT,tyappT,ex,flds,sym,str] at shape
  | op op as =>
    simp only [encTy,funT,tyappT,ex,flds,Term.node.injEq,Fields.cons.injEq,Head.str.injEq,
      str,true_and,and_true] at shape
    have same := good.1.trans ((congrArg sig.operator shape.1).trans logical.functionType)
    obtain ⟨nm,ann⟩ := shape
    cases as with
    | nil => cases ann
    | cons B rest =>
      cases rest with
      | nil => cases ann
      | cons C tail =>
        cases tail with
        | cons => cases ann
        | nil =>
          simp [encTys,flds] at ann
          exact ⟨B,C,by rw [same]; rfl,ann.1,ann.2,good.2.1,good.2.2.1⟩

theorem application_preserves (logical : LogicalHeads sig) : PreservesAtoms sig p tmCombRule := by
  intro fr args kids j ok input
  obtain ⟨f,x,a,b,rfl⟩ := len4 (length_ok ok)
  change some ([jd "hol.tm" [f,funT a b],jd "hol.tm" [x,a]],jd "hol.tm" [combT f x,b]) = _ at ok
  cases Option.some.inj ok
  obtain ⟨F,rfl,ft,hf,hft⟩ := (input (jd "hol.tm" [f,funT a b]) (by simp)).tm_inv
  obtain ⟨X,rfl,rfl,hx,hxt⟩ := (input (jd "hol.tm" [x,a]) (by simp)).tm_inv
  obtain ⟨A,B,fn,ha,rfl,adom,bcod⟩ := fn_shape logical _ hft ft
  have domain := encTy_inj sig.operator adom hxt ha
  have z : (.app F.term X.term : DBTerm).inferType [] = some B :=
    DBTerm.inferType_app_eq_some_iff.mpr ⟨A,F.checked.trans (congrArg some fn),
      X.checked.trans (congrArg some domain.symm)⟩
  exact SourceAtom.tm ⟨_,B,z⟩ ⟨hf,hx⟩ bcod

private theorem close_over (v : SourceVar) (d : Nat) (t : DBTerm) (good : DBOver sig t) :
    DBOver sig (DBTerm.closeFreeAt v d t) := by
  induction t generalizing d with
  | free x => by_cases same : v = x <;> simp_all [DBTerm.closeFreeAt,DBOver]
  | const => simpa [DBTerm.closeFreeAt] using good
  | bound => simp [DBTerm.closeFreeAt,DBOver]
  | app f x ihf ihx => simpa [DBTerm.closeFreeAt,DBOver] using And.intro (ihf d good.1) (ihx d good.2)
  | abs a b ih => simpa [DBTerm.closeFreeAt,DBOver] using And.intro good.1 (ih (d+1) good.2)

private theorem free_over {t : DBTerm} (good : DBOver sig t) : FreeOverSig sig.operator t := by
  induction t with
  | free => exact good
  | const | bound => trivial
  | app _ _ f x => exact ⟨f good.1,x good.2⟩
  | abs _ _ b => exact b good.2

private theorem free_shape (t : CanonicalTerm) {n a : Tm}
    (h : encCT t = ex [sym "hol:var",n,a]) :
    ∃ v, t.term = .free v ∧ n = str v.name.component ∧ a = encTy v.ty := by
  cases q : t.term with
  | free v =>
    simp [encCT,q,encDB,varT,ex,flds,sym] at h
    exact ⟨v,rfl,h.1.symm,h.2.symm⟩
  | _ => simp [encCT,q,encDB,constT,combT,bnd,ex,flds,sym] at h

theorem abstraction_preserves (logical : LogicalHeads sig) : PreservesAtoms sig p tmAbsRule := by
  intro fr args kids j ok input
  obtain ⟨n,a,t,b,u,rfl⟩ := len5 (length_ok ok)
  let var := ex [sym "hol:var",n,a]
  have holds : abstractVal var t = some u := by
    by_contra bad
    have no : tmAbsRule.instance fr [n,a,t,b,u] = none := by
      change (match (match _, (match _, (if abstractVal var t = some u then some ([] : List Tm) else none) with
        | some v,some vs => some (v::vs) | _,_ => none) with | some v,some vs => some (v::vs) | _,_ => none),
        some (jd "hol.tm" [bnd a u,funT a b]) with | some vs,some c => some (vs,c) | _,_ => none) = _
      rw [ite_eq_right bad]; rfl
    rw [no] at ok; cases ok
  have shape : tmAbsRule.instance fr [n,a,t,b,u] =
      some ([jd "hol.tm" [var,a],jd "hol.tm" [t,b]],jd "hol.tm" [bnd a u,funT a b]) := by
    change (match (match some (jd "hol.tm" [var,a]), (match some (jd "hol.tm" [t,b]),
      (if abstractVal var t = some u then some ([] : List Tm) else none) with
      | some v,some vs => some (v::vs) | _,_ => none) with | some v,some vs => some (v::vs) | _,_ => none),
      some (jd "hol.tm" [bnd a u,funT a b]) with | some vs,some c => some (vs,c) | _,_ => none) = _
    rw [ite_eq_left holds]
  rw [shape] at ok
  cases Option.some.inj ok
  obtain ⟨V,hV,hA,vGood,typeV⟩ := (input (jd "hol.tm" [var,a]) (by simp)).tm_inv
  obtain ⟨B,rfl,rfl,bGood,typeB⟩ := (input (jd "hol.tm" [t,b]) (by simp)).tm_inv
  obtain ⟨v,vshape,rfl,rfl⟩ := free_shape V hV
  rw [vshape] at vGood
  change abstractVal (encVar v) (encDB B.term) = some u at holds
  have body := encDB_closeFreeAt sig.operator v vGood B.term 0 (free_over bGood) (encCT_supported B)
  have closed : Term.supportedAt 0 (encDB B.term) = true := encCT_supported B
  simp [abstractVal,encVar_supported,closed,abstractT,← body] at holds
  obtain rfl := holds
  have fn : TyOverSig sig.operator (.function v.ty B.ty) :=
    ⟨logical.functionType.symm,vGood.2,typeB,trivial⟩
  simpa only [CanonicalTerm.abstractFree,encCT,encDB,encTy_function] using
    SourceAtom.tm (p:=p) (CanonicalTerm.abstractFree v B) ⟨vGood.2,close_over v 0 _ bGood⟩ fn

end FormationMeaning
end Mettapedia.Logic.TierZero.Adequacy.HOL
