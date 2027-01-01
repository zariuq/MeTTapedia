module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBagTemplates

/-!
# Checks preserved from the selected inputs to the products

The same argument transports typing, objecthood, and absence of an
ambient index. At a local binder the index and the typing context each
move by one. The final result therefore cannot mention a restriction
unless at least one of the selected inputs used it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.RestrictionBlocks
open Mettapedia.GSLT.LanguageDef.WellSorted

open Match MatchSpec
open CanonicalBags (FreeIn freeIn_bvar freeIn_lambda freeIn_apply freeIn_collection)
open Substitution (liftBVars)
open Mettapedia.GSLT.LanguageDef.BagNormalForm (elementsHaveType_iff)

inductive Check where
  | sorted (free : FreeTypeContext) (bound : List TypeExpr)
  | object
  | omits (index : ℕ)

namespace Check

def holds (language : LanguageDef.Source) (b : Block) (n : ℕ) (ty : TypeExpr) (p : Pattern) : Check → Prop
  | .sorted free bound => HasType language free (locals b n bound) p ty
  | .object => isObjectPattern p = true
  | .omits i => ¬ FreeIn (i+n) p

def args (language : LanguageDef.Source) (b : Block) (n : ℕ) (params : List TermParam)
    (xs : List Pattern) : Check → Prop
  | .sorted free bound => ArgumentsHaveTypes language free (locals b n bound) xs params
  | .object => ∀ x ∈ xs, isObjectPattern x = true
  | .omits i => ∀ x ∈ xs, ¬ FreeIn (i+n) x

variable {language : LanguageDef.Source} {b : Block} {n k : ℕ} {ty : TypeExpr}
    {param : TermParam} {params : List TermParam} {op : GrammarRule}
    {p : Pattern} {xs : List Pattern} {sort : String} {c : Check}

theorem nil : c.args language b n [] [] := by
  cases c with
  | sorted => exact .nil
  | _ => simp [args]

theorem cons (repr : MatchesParameterRepresentation param p) (expected : parameterType? param = some ty)
    (head : c.holds language b n ty p) (tail : c.args language b n params xs) :
    c.args language b n (param :: params) (p :: xs) := by
  cases c with
  | sorted => exact .cons repr expected head tail
  | _ =>
    simp only [args,holds] at head tail ⊢
    intro x h
    rcases List.mem_cons.mp h with rfl | m
    · exact head
    · exact tail _ m

theorem uncons (expected : parameterType? param = some ty)
    (ok : c.args language b n (param :: params) (p :: xs)) :
    c.holds language b n ty p ∧ c.args language b n params xs := by
  cases c with
  | sorted =>
    cases ok with
    | cons _ actual left right =>
      cases Option.some.inj (actual.symm.trans expected)
      exact ⟨left,right⟩
  | _ =>
    simp only [args,holds] at ok ⊢
    exact ⟨ok p (by simp),fun _ m => ok _ (List.mem_cons_of_mem _ m)⟩

theorem bind {label : Option String} :
    c.holds language b n (.arrow (.base b.name) (.base sort)) (.lambda label p) ↔
      c.holds language b (n+1) (.base sort) p := by
  cases c with
  | sorted =>
    simp only [holds,locals,List.replicate_succ,List.cons_append]
    exact ⟨fun h => by cases h; assumption,HasType.lambda⟩
  | object => rfl
  | omits => simp only [holds,freeIn_lambda,Nat.add_assoc]

theorem localName (low : k < n) :
    c.holds language b n (.base b.name) (.bvar k) := by
  cases c with
  | sorted =>
    exact .bvar (by rw [locals,List.getElem?_append_left (by simpa)]; simp [low])
  | object => rfl
  | omits =>
    simp only [holds,freeIn_bvar]
    omega

theorem weaken (le : k ≤ n) (ok : c.holds language b k ty p) :
    c.holds language b n ty (liftBVars 0 (n-k) p) := by
  cases c with
  | sorted free bound =>
    have lifted := lift_typed (inner := []) (inserted := List.replicate (n-k) (.base b.name))
      (outer := locals b k bound) ok
    simpa [holds,locals,← List.append_assoc,← List.replicate_add,Nat.sub_add_cancel le] using lifted
  | object => simpa [holds,isObject_liftBVars] using ok
  | omits i =>
    simp only [holds] at ok ⊢
    rw [show i+n = (i+k)+(n-k) by omega,freeIn_liftBVars]
    exact ok

variable [laws : BlockLanguage language b]
include laws

theorem node (member : op ∈ language.terms) (simple : ¬ UsesBareCollection op) :
    c.holds language b n (.base op.category) (.apply op.label xs) ↔
      c.args language b n op.params xs := by
  cases c with
  | sorted =>
    constructor
    · intro ok
      obtain ⟨rule,mem,label,_,_,args⟩ := hasType_apply_inversion ok
      cases laws.rule_eq_of_label member mem label
      exact args
    · exact HasType.constructor member simple
  | object => exact BagForms.objectList_iff _
  | omits => simp [holds,args,freeIn_apply]

theorem bag :
    c.holds language b n (.base b.proc) (.collection .hashBag xs none) ↔
      ∀ p ∈ xs, c.holds language b n (.base b.proc) p := by
  cases c with
  | sorted => exact ⟨fun ok => elementsHaveType_iff.mp (laws.bag_members ok).2.2,
      fun good => laws.bag_typed (elementsHaveType_iff.mpr good)⟩
  | object => exact isObject_bag
  | omits => simp [holds,freeIn_collection]

end Check

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.RestrictedBags
