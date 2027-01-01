module

public import Mettapedia.GSLT.Compilation.Reachability.Equations
public import Mettapedia.GSLT.Compilation.Reachability.NativeTypes
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CanonicalRegionControls

/-!
# A step hidden by an equation

The language has A = B and only the rule A ⇒ C. Replacing A by B
is a correct canonicalization. Firing just at B misses the rule.
Recover the spellings at every depth, including beneath binders. This
gives a complete executable catalogue for these equations, irrespective
of which rules the language has.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open CanonicalRegionControls

namespace Aliases

/-- All the independent choices of spelling at a list of positions. -/
def pairs {X Y Z : Type} (f : X → Y → Z) (xs : List X) (ys : List Y) : List Z :=
  xs.flatMap fun x => ys.map (f x)

theorem mem_pairs {X Y Z : Type} (f : X → Y → Z) {x : X} {xs : List X}
    {y : Y} {ys : List Y} (left : x ∈ xs) (right : y ∈ ys) : f x y ∈ pairs f xs ys :=
  List.mem_flatMap.mpr ⟨x,left,List.mem_map_of_mem right⟩

mutual
def copies : Pattern → List Pattern
  | .bvar i => [.bvar i]
  | .fvar n => [.fvar n]
  | .apply f xs =>
    let same := (tuples xs).map (Pattern.apply f)
    if f = "B" ∧ xs = [] then constant "A" :: same else same
  | .lambda name b => (copies b).map (.lambda name ·)
  | .multiLambda n names b => (copies b).map (.multiLambda n names ·)
  | .subst b x => pairs Pattern.subst (copies b) (copies x)
  | .collection k xs rest => (tuples xs).map (.collection k · rest)
def tuples : List Pattern → List (List Pattern)
  | [] => [[]]
  | x :: xs => pairs List.cons (copies x) (tuples xs)
end

private theorem same_args {f : String} {xs ys : List Pattern}
    (seen : xs ∈ tuples ys) : Pattern.apply f xs ∈ copies (.apply f ys) := by
  have mapped : Pattern.apply f xs ∈ (tuples ys).map (Pattern.apply f) :=
    List.mem_map_of_mem seen
  rw [copies]
  split
  · exact List.mem_cons_of_mem _ mapped
  · exact mapped

mutual
theorem recover : ∀ s, s ∈ copies (rename s)
  | .bvar _ => by simp [rename,copies]
  | .fvar _ => by simp [rename,copies]
  | .apply f xs => by
    rw [rename]
    have seen := recoverList xs
    generalize renameList xs = ys at seen ⊢
    cases ys with
    | nil =>
      simp only [tuples,List.mem_singleton] at seen
      subst xs
      by_cases a : f = "A"
      · subst f
        simp [renamed,constant,copies]
      · simp only [renamed,ite_eq_right a]
        exact same_args (by simp [tuples])
    | cons h t => exact same_args seen
  | .lambda name b => by
    rw [rename,copies]
    exact List.mem_map_of_mem (recover b)
  | .multiLambda n names b => by
    rw [rename,copies]
    exact List.mem_map_of_mem (recover b)
  | .subst b x => by
    rw [rename,copies]
    exact mem_pairs _ (recover b) (recover x)
  | .collection k xs rest => by
    rw [rename,copies]
    exact List.mem_map_of_mem (recoverList xs)
theorem recoverList : ∀ xs, xs ∈ tuples (renameList xs)
  | [] => by simp [renameList,tuples]
  | x :: xs => by
    rw [renameList,tuples]
    exact mem_pairs _ (recover x) (recoverList xs)
end

def catalogue {L : LanguageDef.Source} (env : RelationEnv) (laws : AliasLaws L) :
    Catalogue env L Pattern :=
  Catalogue.ofCandidates (alias_canonical laws env) (fun h => h.2)
    (fun s => ⟨copies s,true⟩) fun s state _ => by
      rw [canon_of_object state.2]
      exact recover s

def reader := catalogue RelationEnv.empty aliasedWrong_laws

theorem missed : ScopedSearch.steps RelationEnv.empty aliasedWrong 2 (constant "B") [] = [] := by
  decide +kernel

theorem recovered :
    (reader.next 2 .any (constant "B")).targets = [constant "C"] := by
  decide +kernel

theorem first_visit :
    status (reader.evaluate 2 1 (constant "B")) true = .paused ∧
    (reader.evaluate 2 1 (constant "B")).forms = [] := by
  decide +kernel

theorem both_visits :
    status (reader.evaluate 2 2 (constant "B")) true = .complete ∧
    (reader.evaluate 2 2 (constant "B")).forms = [constant "C"] := by
  decide +kernel

theorem exactly_C {t} (state : IsState t) :
    Catalogue.Result RelationEnv.empty aliasedWrong (constant "B") t ↔
      ObjectEquivalent RelationEnv.empty aliasedWrong .syntax t (constant "C") := by
  rw [← reader.exact_results ⟨rfl,rfl⟩ both_visits.1 state, both_visits.2, List.mem_singleton]
  exact reader.same state (t := constant "C") ⟨rfl,rfl⟩

end Aliases
end Mettapedia.GSLT.Compilation.Reachability
