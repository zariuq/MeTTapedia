module

public import Mettapedia.GSLT.Compilation.Correctness.FormationOptions
public import Mettapedia.GSLT.Compilation.Correctness.VisitFrames

/-!
# Enumerating the formation readings of a frame

The declaration lists supply all outer choices. The growing bound
only discovers implicit sorts, for example the domain of an explicit
substitution in one argument. Reading an argument does not require
types to be unique.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Holes

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef
open FormationFibred.Authored (binderSorts)
open WellSorted (usesBareCollection? usesBareCollection?_eq_true_iff
  bareCollectionElementType? bareCollectionElementType?_eq_some_iff)
open ContextualReduction (Judgment)
open FormationOptions (listed)
open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known impossible among)
open CollectionSearch (carrier declaredUnit)

variable (l : Syntax.LanguageDef.Source) (i : Judgment) (t : TypeExpr)
  (c : String) (k : CollType) (xs : List Pattern) (n : Nat)

def fields : FormationOptions (application l i t c xs n) := by
  let check := fun r : GrammarRule =>
    (exactTest (r.label = c ∧ t = .base r.category ∧ usesBareCollection? r ≠ true)).both
      (OpenTypingSearch.arguments l i.free i.ambient xs r.params)
  refine (((listed l.terms).select check).filterMap fun r => r.params[n]?).via ?_
  intro p
  simp only [application,usesBareCollection?_eq_true_iff,ne_eq,and_assoc]

def simple : TermParam → Option TypeExpr
  | .simple _ a => some a
  | _ => none

theorem simple_iff (p : TermParam) (a : TypeExpr) :
    simple p = some a ↔ ∃ x, p = .simple x a := by
  cases p <;> simp [simple]

def arguments : FormationOptions (argument l i t c xs n) := by
  refine ((fields l i t c xs n).filterMap simple).via ?_
  intro a
  constructor
  · rintro ⟨p,h,seen⟩
    obtain ⟨name,rfl⟩ := (simple_iff _ _).mp seen
    exact ⟨name,h⟩
  · rintro ⟨name,h⟩
    exact ⟨_,h,rfl⟩

def ports : FormationOptions (fun v : TypeExpr × TypeExpr => port l i t c xs n v.1 v.2) :=
  (fields l i t c xs n).filterMap binderSorts

def carriers : List TypeExpr :=
  (match t with
    | .collection k' elem => if k = k' then [elem] else []
    | _ => []) ++ l.terms.filterMap fun r => bareCollectionElementType? r k t

theorem carriers_iff (a : TypeExpr) :
    a ∈ carriers l t k ↔ t = .collection k a ∨
      ∃ r ∈ l.terms, t = .base r.category ∧ ∃ x, r.bareParams = [.simple x (.collection k a)] := by
  cases t with
  | collection u b =>
    by_cases same : k = u
    · subst k; simp [carriers,bareCollectionElementType?,eq_comm]
    · simp [carriers,same,Ne.symm same]
  | _ => simp [carriers]

def elements : FormationOptions (element l i t k xs) := by
  refine ((listed (carriers l t k)).select (OpenTypingSearch.elements l i.free i.ambient xs)).via ?_
  intro a
  rw [element,carriers_iff,and_comm]

def groups (unit : Option String) : Test (group l i t k xs unit) := by
  let check (r : GrammarRule) := ∃ alg, r.algebra? = some alg ∧
    (∃ name, r.params = [.simple name (.collection k (.base r.category))]) ∧
    (∀ u, alg.unit = some u → ∃ d ∈ l.terms,
      d.label = u ∧ d.category = r.category ∧ d.params = []) ∧
    alg.flatten = true ∧ alg.unit = unit ∧ bareCollectionElementType? r k t = some t
  have branch (r : GrammarRule) : Test (check r) := by
    unfold check
    cases h : r.algebra? with
    | none => exact impossible (by simp)
    | some a =>
      exact ((carrier r k).both ((declaredUnit l r a).both
        (exactTest (a.flatten = true ∧ a.unit = unit ∧
          bareCollectionElementType? r k t = some t)))).via (by simp)
  refine ((among l.terms branch).both (OpenTypingSearch.elements l i.free i.ambient xs t)).via ?_
  simp only [check,bareCollectionElementType?_eq_some_iff]
  constructor
  · rintro ⟨⟨r,m,alg,h,ctx,decl,flat,eq,sort,form⟩,typed⟩
    exact ⟨r,alg,⟨m,h,ctx,decl⟩,flat,eq,sort,form,typed⟩
  · rintro ⟨r,alg,law,flat,eq,sort,form,typed⟩
    exact ⟨⟨r,law.authored,alg,law.declared,law.selfSorted,law.unitAuthored,flat,eq,sort,form⟩,typed⟩

#print axioms arguments
#print axioms ports
#print axioms elements
#print axioms groups

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Typed.Holes
