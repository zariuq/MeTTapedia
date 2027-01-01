module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionChoices

/-!
# Collection constructors in a written formation

A bare collection literal can be given a carrier by a declaration.
An application already naming a constructor keeps that constructor.
These decisions apply recursively, including inside the fields of a
collection, a replacement, or a binder. Projection to the underlying
syntax commutes with every permitted choice.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CarrierChoices

open Mettapedia.OSLF.MeTTaIL
open Syntax
open CoreReduction (unwrap unwrapList)
open Mettapedia.GSLT.LanguageDef.ModuleSource

abbrev Labels := List (String × CollType)

variable (d : Labels)

mutual
def fits : Pattern → Pattern → Bool
  | .bvar i,.bvar j => i == j
  | .fvar x,.fvar y => x == y
  | .apply f xs,.apply g ys => f == g && aligned xs ys
  | .lambda x a,.lambda y b => x == y && fits a b
  | .multiLambda n xs a,.multiLambda m ys b => n == m && xs == ys && fits a b
  | .subst a u,.subst b v => fits a b && fits u v
  | .collection k xs r,.collection h ys s => k == h && r == s && aligned xs ys
  | .collection k xs r,.apply f [.collection h ys s] =>
    d.lookup f == some k && k == h && r == s && aligned xs ys
  | _,_ => false
termination_by structural p _ => p

def aligned : List Pattern → List Pattern → Bool
  | [],[] => true
  | x :: xs,y :: ys => fits x y && aligned xs ys
  | _,_ => false
termination_by structural xs _ => xs
end

theorem aligned_iff (xs ys : List Pattern) :
    aligned d xs ys ↔ List.Forall₂ (fun x y => fits d x y) xs ys := by
  induction xs generalizing ys with
  | nil => cases ys <;> simp [aligned]
  | cons x xs ih => cases ys <;> simp [aligned,ih]

theorem fixed (name : String) (xs : List Pattern) (p : Pattern) :
    fits d (.apply name xs) p ↔
      ∃ ys, p = .apply name ys ∧ List.Forall₂ (fun x y => fits d x y) xs ys := by
  cases p <;> simp [fits,aligned_iff]
  aesop

theorem named (k : CollType) (xs : List Pattern) (r : Option String)
    (name : String) (ys : List Pattern) :
    fits d (.collection k xs r) (.apply name ys) ↔
      d.lookup name = some k ∧ ∃ zs, ys = [.collection k zs r] ∧ aligned d xs zs := by
  cases ys with
  | nil => simp [fits]
  | cons y ys =>
    cases ys with
    | cons => cases y <;> simp [fits]
    | nil =>
      cases y <;> simp [fits]
      aesop

mutual
theorem erased : ∀ {p q}, fits d p q → unwrap d p = unwrap d q := by
  intro p q ok
  cases p <;> cases q <;> try contradiction
  case bvar.bvar => simp [fits] at ok; rw [ok]
  case fvar.fvar => simp [fits] at ok; rw [ok]
  case apply.apply f xs g ys =>
    obtain ⟨zs,eq,rest⟩ := (fixed d f xs _).mp ok
    cases eq
    rw [unwrap,unwrap,erased_list ((aligned_iff d _ _).mpr rest)]
  case lambda.lambda =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    rw [unwrap,unwrap,ok.1,erased ok.2]
  case multiLambda.multiLambda =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    rw [unwrap,unwrap,ok.1.1,ok.1.2,erased ok.2]
  case subst.subst =>
    simp only [fits,Bool.and_eq_true] at ok
    rw [unwrap,unwrap,erased ok.1,erased ok.2]
  case collection.collection =>
    simp only [fits,Bool.and_eq_true,beq_iff_eq] at ok
    rw [unwrap,unwrap,ok.1.1,ok.1.2,erased_list ok.2]
  case collection.apply k xs r f ys =>
    obtain ⟨label,zs,rfl,agree⟩ := (named d k xs r f ys).mp ok
    rw [unwrap,unwrap,erased_list agree,label,unwrapList,unwrap,unwrapList]
termination_by structural p _ _ => p

theorem erased_list : ∀ {xs ys}, aligned d xs ys → unwrapList d xs = unwrapList d ys := by
  intro xs ys ok
  cases xs <;> cases ys <;> try contradiction
  · rfl
  · simp only [aligned,Bool.and_eq_true] at ok
    rw [unwrapList,unwrapList,erased ok.1,erased_list ok.2]
termination_by structural xs _ _ => xs
end

abbrev Prepared := DeclaredApplications.Prepared

/-- Order is the same as the collection choices in a formation.
A remainder has its own arguments, separate from the elements. -/
def parts (p : Prepared) : List Pattern :=
  p.rule.premises.flatMap LanguageDef.Source.premisePatterns ++
    [p.rule.left,p.rule.right] ++ p.remainders.flatMap (·.arguments)

def selects (source raw chosen : Prepared) : Bool :=
  (parts source).map (unwrap d) == parts raw && aligned d (parts source) (parts chosen)

structure Selection (source raw chosen : Prepared) : Prop where
  projected : (parts source).map (unwrap d) = parts raw
  retained : List.Forall₂ (fun x y => fits d x y) (parts source) (parts chosen)
  same : (parts chosen).map (unwrap d) = parts raw

theorem selects_iff (source raw chosen : Prepared) :
    selects d source raw chosen ↔ Selection d source raw chosen := by
  rw [selects,Bool.and_eq_true,beq_iff_eq,aligned_iff]
  constructor
  · rintro ⟨projection,kept⟩
    refine ⟨projection,kept,?_⟩
    have same := erased_list d ((aligned_iff d _ _).mpr kept)
    rw [CoreReduction.unwrapList_eq_map,CoreReduction.unwrapList_eq_map] at same
    exact same.symm.trans projection
  · exact fun h => ⟨h.projected,h.retained⟩

theorem fixed_at {source raw chosen : Prepared} (selection : Selection d source raw chosen)
    {i : Nat} {f : String} {xs : List Pattern} (named : (parts source)[i]? = some (.apply f xs)) :
    ∃ ys, (parts chosen)[i]? = some (.apply f ys) ∧ aligned d xs ys := by
  obtain ⟨bound,h⟩ := List.getElem?_eq_some_iff.mp named
  have same := List.forall₂_iff_get.mp selection.retained
  have bound' := bound.trans_eq same.1
  have kept := same.2 i bound bound'
  rw [List.get_eq_getElem,h] at kept
  obtain ⟨ys,position,inside⟩ := (fixed d _ _ _).mp kept
  exact ⟨ys,(List.getElem?_eq_getElem bound').trans (congrArg some position),
    (aligned_iff d _ _).mpr inside⟩

end Mettapedia.GSLT.Compilation.Correctness.CarrierChoices
