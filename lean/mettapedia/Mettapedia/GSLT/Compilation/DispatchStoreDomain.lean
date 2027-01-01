module

public import Mettapedia.GSLT.Compilation.DispatchBranchingRefinement
import Mathlib.Data.List.Nodup

/-! # Dispatch certification over a whole enumerated store sort

A declaration whose store constructors are all nullary has a finite inventory
of initial worlds. Typing inversion derives the inventory directly from the
original guest grammar. A check over that inventory qualifies every closed
store of the declared sort, including stores absent from the sample inputs.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.DispatchStoreDomain

open Mettapedia.OSLF.MeTTaIL.Syntax (LanguageDef.Source Pattern GrammarRule)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open LanguageDef.WellSorted
open AuthoredDispatchMachine (Derived)
open DerivedEvaluator (Output)
open DispatchRunRefinement (Budget guest)
open DispatchSourceResolution (Result Resolves MustResolve)

def constructors (language : LanguageDef.Source) (sort : String) : List GrammarRule :=
  language.terms.filter (fun row => row.category == sort)

def worlds (language : LanguageDef.Source) (sort : String) : Option (List Pattern) :=
  let rows := constructors language sort
  if rows.all (fun row => row.params.isEmpty) then some (rows.map (fun row => .apply row.label [])) else none

theorem worlds_defined_iff (language : LanguageDef.Source) (sort : String) :
    (worlds language sort).isSome = true ↔ ∀ row ∈ language.terms, row.category = sort → row.params = [] := by
  have admitted : (constructors language sort).all (fun row => row.params.isEmpty) = true ↔
      ∀ row ∈ language.terms, row.category = sort → row.params = [] := by
    simp [constructors,List.all_eq_true,imp_iff_not_or]
  by_cases test : (constructors language sort).all (fun row => row.params.isEmpty) = true <;>
    simp [worlds,test,← admitted]

private theorem no_bare (row : GrammarRule) (arity : row.params = []) : row.bareParams = [] := by
  cases h : row.collectionRepresentation <;> simp [GrammarRule.bareParams,h,arity]

theorem worlds_exact (language : LanguageDef.Source) (sort : String) {xs : List Pattern} (ok : worlds language sort = some xs)
    (w : Pattern) : w ∈ xs ↔ OpenPatternWellSorted language FreeTypeContext.empty [] (.base sort) w := by
  simp only [worlds] at ok
  split at ok
  next admitted =>
    obtain rfl := Option.some.inj ok
    have nullary : ∀ row ∈ language.terms, row.category = sort → row.params = [] := by
      intro row defined result
      have member : row ∈ constructors language sort := by simp [constructors,defined,result]
      simpa using List.all_eq_true.mp admitted row member
    constructor
    · intro inside
      obtain ⟨row,member,rfl⟩ := List.mem_map.mp inside
      obtain ⟨defined,result⟩ := List.mem_filter.mp member
      have same : row.category = sort := by simpa using result
      have arity := nullary _ defined same
      have noColl : ¬ UsesBareCollection row := by
        rintro ⟨_,_,_,shape⟩; simp [no_bare row arity] at shape
      subst sort
      exact ⟨.constructor defined noColl (arity ▸ .nil),rfl,rfl,rfl⟩
    · rintro ⟨typed,_,obj,_⟩
      cases typed with
      | bvar h => simp at h
      | fvar h => simp [FreeTypeContext.empty] at h
      | constructor defined _ typedArgs =>
        have length := typedArgs.length_eq
        rw [nullary _ defined rfl,List.length_nil] at length
        rw [List.length_eq_zero_iff.mp length]
        exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨defined,by simp⟩,rfl⟩
      | subst _ _ => cases obj
      | collectionConstructor defined bare _ =>
        rw [no_bare _ (nullary _ defined rfl)] at bare
        contradiction
  next => contradiction

/-- Rejects an empty store carrier and any unqualified invocation. -/
def qualifies (out : Output) (env : RelationEnv) (budget : Budget) : Bool :=
  match out.boundary with
  | .term => false
  | .dispatch d =>
    match worlds d.guest d.interface.world with
    | none | some [] => false
    | some (w :: ws) => (w :: ws).all (fun x => (DispatchBranchingRefinement.check out env budget x).isSome)

theorem qualifies_iff (out : Output) (env : RelationEnv) (budget : Budget) (d : Derived)
    (port : out.boundary = .dispatch d) :
    qualifies out env budget = true ↔
      (∃ xs, worlds d.guest d.interface.world = some xs ∧ xs ≠ []) ∧
      ∀ w, OpenPatternWellSorted d.guest FreeTypeContext.empty [] (.base d.interface.world) w →
        ∃ answers, DispatchBranchingRefinement.check out env budget w = some answers := by
  simp only [qualifies,port]
  cases h : worlds d.guest d.interface.world with
  | none => simp
  | some xs =>
    cases xs with
    | nil => simp
    | cons w ws =>
      constructor
      · intro all
        refine ⟨⟨w :: ws,rfl,List.cons_ne_nil _ _⟩,?_⟩
        intro x typed
        exact Option.isSome_iff_exists.mp ((List.all_eq_true.mp all) x ((worlds_exact _ _ h x).mpr typed))
      · rintro ⟨_,each⟩
        exact List.all_eq_true.mpr (fun x inside => Option.isSome_iff_exists.mpr (each x ((worlds_exact _ _ h x).mp inside)))

/-- Existential and universal source observations for every initial world of
    a qualified declaration are read from its executable answer table. -/
theorem all_stores (out : Output) (env : RelationEnv) (budget : Budget) (d : Derived)
    (port : out.boundary = .dispatch d) (ok : qualifies out env budget = true)
    (w : Pattern) (typed : OpenPatternWellSorted d.guest FreeTypeContext.empty [] (.base d.interface.world) w) :
    ∃ answers, DispatchBranchingRefinement.check out env budget w = some answers ∧
      (∀ r : Result, Resolves (guest d env) d.declaration.arms w r ↔ r ∈ answers) ∧
      ∀ accept, MustResolve (guest d env) d.declaration.arms w accept ↔ ∀ r ∈ answers, accept r := by
  obtain ⟨answers,found⟩ := ((qualifies_iff _ _ _ _ port).mp ok).2 w typed
  exact ⟨answers,found,fun r => (DispatchBranchingRefinement.checked _ _ _ _ _ port found r).1,
    fun p => (DispatchBranchingRefinement.checked_must _ _ _ _ _ port found p).1⟩

end Mettapedia.GSLT.Compilation.DispatchStoreDomain
