module

public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
public import Mettapedia.Logic.TierZero.Adequacy.HOLNativePreservationPrimitives

/-! # Primitive publication preserves the declared HOL vocabulary -/

@[expose] public section

namespace Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
open Mettapedia.Languages.OpenTheory HOLNativeTermGraph HOLNativeSignature HOLNativeInference
open HOLNativeCompleteness HOLNativeInstTypeOrigins HOLNativeInstTypeLicensing HOLNativeTypeTotal
open HOLNativeHosted (equalitySchema)

structure Basis (reg : Registry) (g : Graph) : Prop where
  fn : reg.arities[g.ops.fnOp]? = some 2
  boolean : reg.arities[g.ops.boolOp]? = some 0
  equality : ∀ h, Extends g h → equalitySchema h reg = true

theorem Basis.later (b : Basis reg g) (e : Extends g h) : Basis reg h :=
  ⟨by simpa [←e.ops] using b.fn,by simpa [←e.ops] using b.boolean,fun _ next => b.equality _ (e.trans next)⟩

theorem Bank.equality (bank : Bank reg g) (basis : Basis reg g) (run : mkEq g x y = some (out,i)) : Bank reg out := by
  obtain ⟨t,xt,r1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,r2⟩ := Option.bind_eq_some_iff.mp r1
  obtain ⟨_,_,r3⟩ := Option.bind_eq_some_iff.mp r2
  let gb := (boolTy g).1
  let bid := (boolTy g).2
  have pair : boolTy g = (gb,bid) := rfl
  rw [pair] at r3
  obtain ⟨⟨gm,m⟩,mr,r4⟩ := Option.bind_eq_some_iff.mp r3
  obtain ⟨⟨gf,f⟩,fr,r5⟩ := Option.bind_eq_some_iff.mp r4
  obtain ⟨⟨gc,c⟩,cr,r6⟩ := Option.bind_eq_some_iff.mp r5
  obtain ⟨⟨gh,half⟩,ar,last⟩ := Option.bind_eq_some_iff.mp r6
  have eb : Extends g gb := putType_extends .. 
  have em : Extends gb gm := mkType_extends mr
  have ef : Extends gm gf := mkType_extends fr
  have full := (eb.trans em).trans ef
  have h0 := bank.bool basis.boolean
  have h1 := h0.arrow (basis.later eb).fn mr
  have h2 := h1.arrow (basis.later (eb.trans em)).fn fr
  have bRow : gb.types[bid]? = some (.op g.ops.boolOp []) := putType_read .. 
  have boolRow : gf.types[bid]? = some (.op gf.ops.boolOp []) := by simpa [←full.ops] using (em.trans ef).types bRow
  have midRow : gf.types[m]? = some (.op gf.ops.fnOp [t,bid]) := by
    have r : gm.types[m]? = some (.op gb.ops.fnOp [t,bid]) := mkType_result mr
    simpa [←(em.trans ef).ops] using ef.types r
  have fnRow : gf.types[f]? = some (.op gf.ops.fnOp [t,m]) := by simpa [←ef.ops] using mkType_result fr
  obtain ⟨node,start,eq⟩ := Option.map_eq_some_iff.mp xt
  have live := lt_of_lt_of_le (type_live (bank.healthy.rows _ _ start)) full.types_size_le
  have termOk := HOLNativeDeclarationCompleteness.matchType_eqSchema (checkTypeKeys_order h2.keys) (basis.equality _ full)
    (eq ▸ live) boolRow midRow fnRow
  exact ((h2.constant cr termOk).mkApp ar).mkApp last

private theorem rewritten_ordinary (b : Bank reg g) (fn : reg.arities[g.ops.fnOp]? = some 2)
    (run : rewriteNode source g some es ids pc row = some (out,j)) : Extends g out ∧ Bank reg out := by
  cases shape : row.key with
  | free name old =>
    simp only [rewriteNode,shape] at run
    cases v : firstTerm source es name old with
    | none => have eq : (g,pc) = (out,j) := by simpa [v] using run
              cases eq; exact ⟨.refl _,b⟩
    | some k => have eq : (g,k) = (out,j) := by simpa [v] using run
                cases eq; exact ⟨.refl _,b⟩
  | const | bound =>
    have eq : (g,pc) = (out,j) := by simpa [rewriteNode,shape] using run
    cases eq; exact ⟨.refl _,b⟩
  | app f a =>
    simp only [rewriteNode,shape] at run
    obtain ⟨l,_,r1⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨r,_,endp⟩ := Option.bind_eq_some_iff.mp r1
    split at endp
    · cases Option.some.inj endp; exact ⟨.refl _,b⟩
    · exact ⟨(appCode_result endp).1,b.application endp⟩
  | lam d body =>
    simp [rewriteNode,shape] at run
    obtain ⟨_,_,endp⟩ := Option.bind_eq_some_iff.mp run
    split at endp
    · cases Option.some.inj endp; exact ⟨.refl _,b⟩
    · exact ⟨(lambdaCode_result endp).1,b.lambda fn endp⟩

theorem Bank.substituteTerms (b : Bank reg g) (basis : Basis reg g)
    (run : substituteTerms g es roots = some (out,result)) : Bank reg out := by
  obtain ⟨_,_,r1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,_,r2⟩ := Option.bind_eq_some_iff.mp r1
  by_cases empty : es = []
  · subst es; have eq : (g,roots) = (out,result) := by simpa using r2
    cases eq; exact b
  · have yes : es.isEmpty = false := List.isEmpty_eq_false_iff.mpr empty
    simp only [yes,Bool.false_eq_true,↓reduceIte] at r2
    obtain ⟨mask,_,r3⟩ := Option.bind_eq_some_iff.mp r2
    obtain ⟨⟨h,ids⟩,steps,r4⟩ := Option.bind_eq_some_iff.mp r3
    obtain ⟨_,_,r5⟩ := Option.bind_eq_some_iff.mp r4
    cases Option.some.inj r5
    let P := fun (_ : Nat) (cur : Graph) (_ : Array Id) => Extends g cur ∧ Bank reg cur
    apply (rewriteTerms_induct P ⟨.refl _,b⟩ _ steps).2
    intro pc cur table row after ids' atSrc inv one
    simp only [rewriteRow] at one
    split at one
    · cases Option.some.inj one; exact inv
    · obtain ⟨⟨next,j⟩,built,rest⟩ := Option.bind_eq_some_iff.mp one
      cases Option.some.inj rest
      obtain ⟨grew,valid⟩ := rewritten_ordinary inv.2 (basis.later inv.1).fn built
      exact ⟨inv.1.trans grew,valid⟩

theorem Bank.substituteTypes (b : Bank reg g) (basis : Basis reg g)
    (run : TypeInstantiation.substituteTypes g es roots = some (out,result)) : Bank reg out := by
  obtain ⟨_,gc,r1⟩ := Option.bind_eq_some_iff.mp run
  obtain ⟨_,gm,_⟩ := Option.bind_eq_some_iff.mp r1
  obtain ⟨h,rs,same,_,valid,keys,_⟩ := substituteTypes_total_of_healthy b.healthy b.keys
    (SummaryChecker.guard_true gc) (SummaryChecker.guard_true gm)
  cases Option.some.inj (same.symm.trans run)
  obtain ⟨types,terms⟩ := substituteTypes_licenses b.healthy b.keys b.arities b.terms basis.fn same
  exact ⟨valid,keys,types,terms⟩

end Mettapedia.Logic.TierZero.Adequacy.HOLNativePrimitiveLicensing
