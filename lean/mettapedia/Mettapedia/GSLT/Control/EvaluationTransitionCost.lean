module

public import Mettapedia.GSLT.Control.EvaluationMachineQueries

/-! # Observing raw abstract-machine transition depth

The cost here counts transitions on a single branch starting from the loaded
configuration. Search service time and the cost of a primitive guard can be
specified separately. A bounded query inspects a finite prefix. Its
denotational threshold is the least raw depth of a branch reporting the
requested answer, when such a branch exists.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.TransitionCost
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Machines.Refocusing (Configuration)
open FairOccurrenceEnumeration

def At (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) (d : Nat) : Prop :=
  ∃ q, AtDepth (fun p q => q ∈ m.step env p) [Configuration.load t] d q ∧ m.readResult env q = some a

def byDepth (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) (limit : Nat) : Bool :=
  (prefixAnswers (m.step env) (m.readResult env) [Configuration.load t] (limit+1)).contains a

theorem byDepth_iff (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) (limit : Nat) :
    byDepth m env t a limit = true ↔ ∃ d ≤ limit, At m env t a d := by
  simp only [byDepth,List.contains_iff_mem,prefixAnswers,List.mem_flatMap,List.mem_range,batch,List.mem_filterMap,
    mem_layer_iff (m.step env) (fun _ _ => Iff.rfl),At,Nat.lt_succ_iff]

noncomputable def minimum (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) : Option Nat := by
  classical
  exact if found : ∃ d, At m env t a d then some (Nat.find found) else none

/-- A finite cost predicate tests exactly whether the semantic minimum is at
most the caller's bound. The proof does not compute an answer for divergence. -/
theorem minimum_iff (m : Machine) (env : RelationEnv) (t : Pattern) (a : Report) (limit : Nat) :
    byDepth m env t a limit = true ↔ ∃ k, minimum m env t a = some k ∧ k ≤ limit := by
  classical
  rw [byDepth_iff]
  unfold minimum
  by_cases found : ∃ d, At m env t a d
  · simp only [found,↓reduceDIte,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨d,hd,hit⟩
      exact le_trans (Nat.find_min' found hit) hd
    · exact fun h => ⟨Nat.find found,h,Nat.find_spec found⟩
  · simp only [found,↓reduceDIte]
    constructor
    · rintro ⟨d,_,h⟩
      exact (found ⟨d,h⟩).elim
    · rintro ⟨_,impossible,_⟩
      cases impossible

/-- Agreement under every deadline determines the same optional cost. -/
theorem deadlines_exact (m₁ m₂ : Machine) (env₁ env₂ : RelationEnv) (t₁ t₂ : Pattern) (a : Report) :
    (∀ n, byDepth m₁ env₁ t₁ a n = byDepth m₂ env₂ t₂ a n) ↔
      minimum m₁ env₁ t₁ a = minimum m₂ env₂ t₂ a := by
  have cmp (n : Nat) :
      byDepth m₁ env₁ t₁ a n = byDepth m₂ env₂ t₂ a n ↔
      ((∃ k, minimum m₁ env₁ t₁ a = some k ∧ k ≤ n) ↔ (∃ k, minimum m₂ env₂ t₂ a = some k ∧ k ≤ n)) := by
    rw [← minimum_iff,← minimum_iff]
    cases byDepth m₁ env₁ t₁ a n <;> cases byDepth m₂ env₂ t₂ a n <;> decide
  simp_rw [cmp]
  generalize minimum m₁ env₁ t₁ a = x
  generalize minimum m₂ env₂ t₂ a = y
  cases x with
  | none => cases y with
    | none => simp
    | some j => simp; exact ⟨j,le_rfl⟩
  | some i =>
    cases y with
    | none => simp; exact ⟨i,le_rfl⟩
    | some j =>
      simp only [Option.some.injEq,exists_eq_left']
      constructor
      · intro same
        exact Nat.le_antisymm ((same j).mpr le_rfl) ((same i).mp le_rfl)
      · rintro rfl n
        rfl

end Mettapedia.GSLT.Control.AuthoredEvaluation.TransitionCost
