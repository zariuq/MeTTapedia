module

public import Mettapedia.GSLT.Compilation.Correctness.FormationInd

/-!
# The finite inequality tests of a normalized scoped receipt
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open _root_.CategoryTheory _root_.CategoryTheory.Limits
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram

open Mettapedia.GSLT.LanguageDef (LanguageDefSymbolMap mapPattern)
open Judgments.Meaning (Assign Condition names liftK)
open Judgments (Inference)
open Patterns (ren)

/-- Store the two operands after the actual test has fixed the local
binders and identified the ambient names. -/
def pair (a : Assign Pattern) (c : Condition) : Option (Pattern × Pattern) :=
  if c.claim = .apart then
    let shift := ren (liftK (names c.scope).length (fun _ => 0))
    (operands a c).map (Prod.map shift shift)
  else none

def localPairs (a : Assign Pattern) (r : Inference) := (checks r).filterMap (pair a)

def comparisons (P : Stage) : P.receipt → List (Pattern × Pattern)
  | .localAt _ => []
  | .rule i a _ cs =>
    ((P.rules[i]?).map (localPairs a)).getD [] ++ cs.flatMap (comparisons P)

variable {P Q : Stage} (f : Arrow P Q)

theorem at_condition {a : Assign Pattern} {c : Condition}
    (valid : permits .id a c) :
    permits f.symbols a c ↔ ∀ d ∈ pair a c, f.term d.1 ≠ f.term d.2 := by
  by_cases used : c.claim = .apart
  · simp only [permits,pair,used,↓reduceIte] at valid ⊢
    cases observed : operands a c with
    | none => rw [observed] at valid; contradiction
    | some d =>
      change apart f.symbols (names c.scope).length d.1 d.2 ↔ _
      simp [apart,Prod.map,Arrow.term]
  · simp [permits,pair,used]

theorem at_rule {a : Assign Pattern} {r : Inference} (valid : allowed .id a r) :
    allowed f.symbols a r ↔ ∀ d ∈ localPairs a r, f.term d.1 ≠ f.term d.2 := by
  rw [allowed,List.all_eq_true]
  constructor
  · intro yes d hd
    obtain ⟨c,mem,hit⟩ := List.mem_filterMap.mp hd
    exact (at_condition f (List.all_eq_true.mp valid _ mem)).mp (yes _ mem) _ hit
  · intro holds c mem
    exact (at_condition f (List.all_eq_true.mp valid _ mem)).mpr
      fun d found => holds d (List.mem_filterMap.mpr ⟨c,mem,found⟩)

theorem enabled_iff {c : P.receipt} (valid : (Arrow.identity P).enabled c) :
    f.enabled c ↔ ∀ d ∈ comparisons P c, f.term d.1 ≠ f.term d.2 := by
  induction c using Arrow.forward.induct (P := P) with
  | case1 => simp [Arrow.enabled,comparisons]
  | case2 i a k cs ih =>
    rw [Arrow.enabled] at valid
    rw [Arrow.enabled,comparisons,List.forall_mem_append,Bool.and_eq_true_iff]
    obtain ⟨tested,sub⟩ := Bool.and_eq_true_iff.mp valid
    cases h : P.rules[i]? with
    | none => rw [h] at tested; contradiction
    | some r =>
      rw [h] at tested
      apply and_congr (at_rule f tested)
      rw [List.all_eq_true,List.forall_mem_flatMap]
      exact forall_congr' fun c => forall_congr' fun mem =>
        ih c mem (List.all_eq_true.mp sub _ mem)

theorem moved_iff (x : Certified P) :
    (x.move f).isSome ↔ ∀ d ∈ comparisons P x.proof, f.term d.1 ≠ f.term d.2 := by
  rw [← enabled_iff f x.present]
  unfold Certified.move
  by_cases h : f.enabled x.proof <;> simp [h]

theorem distinct (x : Certified P) (d : Pattern × Pattern) (h : d ∈ comparisons P x.proof) :
    d.1 ≠ d.2 := by
  intro eq
  exact (enabled_iff (Arrow.identity P) x.present).mp x.present d h
    (congrArg (Arrow.identity P).term eq)

theorem pair_map (a : Assign Pattern) (c : Condition) :
    pair (assignment f.symbols a) (test f.symbols c) = (pair a c).map (Prod.map f.term f.term) := by
  unfold pair
  rw [operands_map _ f.operations]
  simp only [test,same_names]
  split
  · cases operands a c <;> simp [Prod.map,Arrow.term,rename]
  · rfl

theorem local_map (a : Assign Pattern) (r : Inference) :
    localPairs (assignment f.symbols a) (inference f.symbols r) =
      (localPairs a r).map (Prod.map f.term f.term) := by
  rw [localPairs,tests,localPairs,List.map_filterMap,List.filterMap_map]
  exact List.filterMap_congr fun c _ => pair_map f a c

/-- All these tests travel in order and with multiplicity. -/
theorem comparisons_map (n : Nat) {c : P.receipt} (valid : (Arrow.identity P).enabled c) :
    comparisons Q (f.forward n c) = (comparisons P c).map (Prod.map f.term f.term) := by
  induction c using Arrow.forward.induct (P := P) with
  | case1 => rw [Arrow.forward,comparisons,comparisons]; rfl
  | case2 i a k cs ih =>
    rw [Arrow.enabled] at valid
    obtain ⟨tested,sub⟩ := Bool.and_eq_true_iff.mp valid
    erw [Arrow.forward,comparisons,comparisons]
    cases h : P.rules[i]? with
    | none => rw [h] at tested; contradiction
    | some r =>
      rw [f.rule h,List.flatMap_map,List.map_append,List.map_flatMap]
      refine congrArg₂ List.append (local_map f a r) ?_
      exact List.flatMap_congr fun c mem => ih _ mem (List.all_eq_true.mp sub _ mem)

#print axioms moved_iff
#print axioms distinct
#print axioms comparisons_map

end Mettapedia.GSLT.Compilation.Correctness.FormationLaws.Transport.Limit
