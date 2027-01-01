module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBagNormalization
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagCanonicalForms

/-!
# Components with data arguments

A bag element may contain arbitrary many-sorted syntax below binders.
If its arguments range over sorts independent of the parallel sort, no
parallel law can change their presentation. This is a property of the
constructor declarations, including their transitive data dependencies.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.BagNormalForm

/-- Under a lambda the codomain determines the shape of the body.
The binder itself may have a different sort. -/
def dataType (process : String) : TypeExpr → Bool
  | .base sort => sort != process
  | .arrow _ result => dataType process result
  | _ => false

def dataArguments (process : String) (params : List TermParam) : Bool :=
  params.all fun p => (parameterType? p).any (dataType process)

def dataClosed (language : LanguageDef.Source) (process : String) : Bool :=
  language.terms.all fun r => r.category == process || dataArguments process r.params

/-- The selected constructor has no process-valued parameter. -/
def atomLabel (language : LanguageDef.Source) (process unit restrict name : String) : Bool :=
  name != unit && name != restrict &&
    language.terms.all (fun r => r.label != name || dataArguments process r.params)

def atomic (language : LanguageDef.Source) (process unit restrict : String) : Pattern → Bool
  | .apply f _ => atomLabel language process unit restrict f
  | _ => false

variable {language : LanguageDef.Source} {bag : GrammarRule} {unit restrict : String}
    {free : FreeTypeContext} {bound : List TypeExpr}

abbrev Good (language : LanguageDef.Source) (bag : GrammarRule) (bound : List TypeExpr) (term : Pattern) : Prop :=
  Admissible language FreeTypeContext.empty bound (.base bag.category) term

private theorem fixed_args {xs : List Pattern} {params : List TermParam}
    (typed : ArgumentsHaveTypes language free bound xs params)
    (objects : ∀ p ∈ xs, isObjectPattern p = true)
    (small : dataArguments bag.category params)
    (children : ∀ p ∈ xs, ∀ {ty}, HasType language free bound p ty → isObjectPattern p = true →
      dataType bag.category ty → normalize unit p = p) :
    normalizeList unit xs = xs := by
  induction xs generalizing params with
  | nil => rfl
  | cons p ps ih =>
    cases typed with
    | cons _ expected argTyped rest =>
      simp only [dataArguments,List.all_cons,Bool.and_eq_true,expected,Option.any_some] at small
      rw [normalizeList,children p (by simp) argTyped (objects p (by simp)) small.1]
      exact congrArg (p :: ·) (ih rest (fun q mem => objects q (by simp [mem])) small.2
        (fun q mem => children q (by simp [mem])))

namespace Grammar

variable (g : Grammar language bag unit)

include g

theorem data_fixed (closed : dataClosed language bag.category) {term : Pattern} {ty : TypeExpr}
    (typed : HasType language free bound term ty) (object : isObjectPattern term = true)
    (small : dataType bag.category ty) : normalize unit term = term := by
  induction term using Pattern.inductionOn generalizing bound ty with
  | hbvar _ | hfvar _ => rfl
  | happly f xs ih =>
    obtain ⟨r,member,rfl,_,rfl,args⟩ := hasType_apply_inversion typed
    have data : dataArguments bag.category r.params := by
      have row := List.all_eq_true.mp closed r member
      simp only [Bool.or_eq_true,beq_iff_eq] at row
      exact row.resolve_left (by simpa [dataType] using small)
    rw [normalize]
    exact congrArg (Pattern.apply _) (fixed_args args ((BagForms.objectList_iff _).mp object)
      data (fun p mem => ih p mem))
  | hlambda b p ih =>
    cases typed with
    | lambda body =>
      rw [normalize]
      exact congrArg (Pattern.lambda b) (ih body object small)
  | hmultiLambda n bs p ih =>
    cases typed with
    | multiLambda body =>
      rw [normalize]
      exact congrArg (Pattern.multiLambda n bs) (ih body object small)
  | hsubst => contradiction
  | hcollection k xs rest _ =>
    cases typed with
    | collection => contradiction
    | collectionConstructor member shape =>
      have category := (g.laws.toBagPresentation.eq_bag_of_collectionParameter member
        ((GrammarRule.bareParams_cons_iff _ _ _).mp shape).2).1
      subst category
      simp [dataType] at small

theorem atom_fixed (closed : dataClosed language bag.category) {term : Pattern}
    (atom : atomic language bag.category unit restrict term)
    (ok : Good language bag bound term) : normalize unit term = term := by
  cases term with
  | apply f xs =>
    obtain ⟨r,member,label,_,_,args⟩ := hasType_apply_inversion ok.typed
    simp only [atomic,atomLabel,Bool.and_eq_true] at atom
    have small : dataArguments bag.category r.params := by
      simpa [label] using List.all_eq_true.mp atom.2 r member
    rw [normalize]
    exact congrArg (Pattern.apply _) (fixed_args args ((BagForms.objectList_iff _).mp ok.object)
      small (fun _ _ {_} typed obj data => g.data_fixed closed typed obj data))
  | _ => contradiction

theorem good_bag {xs : List Pattern} {tail : Option String} :
    Good language bag bound (.collection .hashBag xs tail) ↔
      tail = none ∧ ∀ x ∈ xs, Good language bag bound x := by
  constructor
  · intro valid
    have objects := valid.object
    have clean := valid.canonical
    simp only [isObjectPattern,Bool.and_eq_true,Option.isNone_iff_eq_none,BagForms.objectList_iff] at objects
    simp only [Pattern.hasCanonicalBinderMetadata,hasCanonicalBinderMetadataList_iff] at clean
    have typed := (bag_typing g.laws.toBareBagPresentation valid.typed rfl).2.2
    exact ⟨objects.1,fun x mem => ⟨elementsHaveType_iff.mp typed x mem,clean _ mem,objects.2 _ mem⟩⟩
  · rintro ⟨rfl,each⟩
    refine ⟨bag_hasType g.laws.toBareBagPresentation (elementsHaveType_iff.mpr fun x h =>
      (each x h).typed),?_,?_⟩
    · simp only [Pattern.hasCanonicalBinderMetadata,hasCanonicalBinderMetadataList_iff]
      exact fun _ h => (each _ h).canonical
    · simpa only [isObjectPattern,Option.isNone_none,Bool.true_and,BagForms.objectList_iff] using
        (show ∀ x ∈ xs, isObjectPattern x = true from fun _ h => (each _ h).object)

end Grammar
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ScopedBags
