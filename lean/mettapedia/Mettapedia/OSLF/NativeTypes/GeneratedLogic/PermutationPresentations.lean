module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.BagCanonicalForms
public import Mathlib.Data.List.Permutation

/-!
# Finite presentations of unordered bags under binders

Without a flattening law or a unit, the representatives of an admitted
term are among the orderings of its bags. List them below every binder
and ask the original scoped relation at each representative. This works
for arbitrary rule premises and binding instructions. In particular it
does not require a query to commute with sorting its inputs.

A capacity bounds the number of orderings explored. Outside this domain
there is no completeness certificate.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.PermutationPresentations

open Mettapedia.OSLF.MeTTaIL
open Syntax CanonicalBags
open Engine (RelationEnv)
open BagForms (sortBags domain)
open Mettapedia.GSLT.Compilation.Correctness

mutual

def variants : Pattern → List Pattern
  | .bvar i => [.bvar i]
  | .fvar n => [.fvar n]
  | .apply f xs => (choices xs).map (.apply f)
  | .lambda b p => (variants p).map (.lambda b)
  | .multiLambda n bs p => (variants p).map (.multiLambda n bs)
  | .subst p q => (variants p).flatMap fun p' => (variants q).map (.subst p')
  | .collection k xs tail => (choices xs).flatMap fun ys =>
      (if k = .hashBag then ys.permutations else [ys]).map fun zs => .collection k zs tail

def choices : List Pattern → List (List Pattern)
  | [] => [[]]
  | p :: ps => (variants p).flatMap fun q => (choices ps).map (q :: ·)

end

private theorem choices_cons {x : Pattern} {xs : List Pattern} {ys : List Pattern} :
    ys ∈ choices (x :: xs) ↔ ∃ z ∈ variants x, ∃ zs ∈ choices xs, z :: zs = ys := by
  simp only [choices,List.mem_flatMap,List.mem_map]

private theorem choices_perm {xs ys : List Pattern} (perm : xs.Perm ys) {zs : List Pattern}
    (mem : zs ∈ choices xs) : ∃ ws ∈ choices ys, zs.Perm ws := by
  induction perm generalizing zs with
  | nil => exact ⟨_,mem,.refl _⟩
  | cons x _ ih =>
    obtain ⟨z,hz,rest,hr,rfl⟩ := choices_cons.mp mem
    obtain ⟨ws,hw,same⟩ := ih hr
    exact ⟨_,choices_cons.mpr ⟨z,hz,ws,hw,rfl⟩,.cons _ same⟩
  | swap x y rest =>
    obtain ⟨a,ha,_,tail,rfl⟩ := choices_cons.mp mem
    obtain ⟨b,hb,ws,hw,rfl⟩ := choices_cons.mp tail
    exact ⟨_,choices_cons.mpr ⟨b,hb,_,choices_cons.mpr ⟨a,ha,ws,hw,rfl⟩,rfl⟩,.swap ..⟩
  | trans _ _ left right =>
    obtain ⟨ws,hw,first⟩ := left mem
    obtain ⟨vs,hv,last⟩ := right hw
    exact ⟨_,hv,first.trans last⟩

mutual

theorem variant_self : ∀ t : Pattern, setFree t = true → t ∈ variants (canon t)
  | .bvar _, _ | .fvar _, _ => by simp [canon,variants]
  | .apply f xs, free => by
    rw [canon_apply,variants]
    exact List.mem_map_of_mem (choices_self xs free)
  | .lambda b t, free => by
    rw [canon,variants]
    exact List.mem_map_of_mem (variant_self t free)
  | .multiLambda n bs t, free => by
    rw [canon,variants]
    exact List.mem_map_of_mem (variant_self t free)
  | .subst p q, free => by
    simp only [setFree,Bool.and_eq_true] at free
    rw [canon,variants]
    exact List.mem_flatMap.mpr ⟨_,variant_self p free.1,List.mem_map_of_mem (variant_self q free.2)⟩
  | .collection kind xs tail, free => by
    rw [canon_collection,variants]
    obtain ⟨notSet,children⟩ := setFree_collection free
    have choicesOf := choices_self xs (setFreeList_iff.mpr children)
    cases kind with
    | hashSet => contradiction
    | vec =>
      exact List.mem_flatMap.mpr ⟨xs,choicesOf,List.mem_map_of_mem (List.mem_singleton_self _)⟩
    | hashBag =>
      obtain ⟨ys,hy,perm⟩ := choices_perm (PatternLexOrder.sortLex_perm _).symm choicesOf
      exact List.mem_flatMap.mpr ⟨ys,hy,List.mem_map_of_mem (List.mem_permutations.mpr perm)⟩

theorem choices_self : ∀ xs : List Pattern, setFreeList xs = true → xs ∈ choices (xs.map canon)
  | [], _ => List.mem_singleton_self _
  | x :: xs, free => by
    simp only [setFreeList,Bool.and_eq_true] at free
    exact choices_cons.mpr ⟨_,variant_self x free.1,_,choices_self xs free.2,rfl⟩

end

mutual

/-- Count a bag ordering by occurrence, including repeated elements. -/
def volume : Pattern → ℕ
  | .bvar _ | .fvar _ => 1
  | .apply _ xs => volumes xs
  | .lambda _ t | .multiLambda _ _ t => volume t
  | .subst p q => volume p * volume q
  | .collection k xs _ => (if k = .hashBag then xs.length.factorial else 1) * volumes xs

def volumes : List Pattern → ℕ
  | [] => 1
  | x :: xs => volume x * volumes xs

end

def limited (capacity : ℕ) (p : Pattern) : List Pattern :=
  if volume p ≤ capacity then variants p else []

def admitted (language : LanguageDef.Source) (capacity : ℕ) (p : Pattern) : Bool :=
  domain language p && decide (volume (sortBags p) ≤ capacity)

variable {language : LanguageDef.Source} {env : RelationEnv} (empty : language.equations = [])
  (plain : language.hasAlgebraDeclarations = false) (capacity fuel : ℕ)

include empty plain in
theorem canonical : Canonical env language sortBags (admitted language capacity) := by
  have simple := BagForms.canonical (relEnv := env) empty plain
  apply CanonicalDetermined.canonical
  refine ⟨fun h => simple.object (Bool.and_eq_true_iff.mp h).1,?_,
    fun h => simple.equivalent (Bool.and_eq_true_iff.mp h).1,?_,fun h => simple.closed (Bool.and_eq_true_iff.mp h).1⟩
  · intro p
    simp only [admitted,BagForms.domain,BagForms.sortBags_eq_canon,canon_idempotent]
  · intro p q inside eq
    exact simple.same (Bool.and_eq_true_iff.mp inside).1 eq

include empty plain in
theorem coherent : Coherent env language fuel sortBags (admitted language capacity) (limited capacity) := by
  intro state redex witness contractum _ stateGood fixed complete before _ valid
  have canonRedex : sortBags redex = state :=
    ((canonical empty plain capacity).same stateGood before).symm.trans fixed
  obtain ⟨inside,room⟩ := Bool.and_eq_true_iff.mp stateGood
  have free : setFree redex = true := by
    have hx := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp inside).1).2
    rw [fixed,← canonRedex,BagForms.sortBags_eq_canon,BagForms.canon_setFree] at hx
    exact hx
  have rep : redex ∈ limited capacity state := by
    rw [fixed] at room
    rw [limited,ite_eq_left (of_decide_eq_true room),← canonRedex,BagForms.sortBags_eq_canon]
    exact variant_self redex free
  exact ⟨(witness,contractum),mem_listedAt.mpr ⟨redex,rep,ScopedSearch.steps_complete env language
    (enoughAt_iff.mp complete redex rep) valid⟩,fun _ => rfl,rfl⟩

def forms (env : RelationEnv) (empty : language.equations = [])
    (plain : language.hasAlgebraDeclarations = false) (capacity fuel : ℕ) :
    CanonicalForms env language fuel :=
  .ofCoherent (canonical empty plain capacity) (coherent empty plain capacity fuel)

end Mettapedia.OSLF.NativeTypes.GeneratedLogic.PermutationPresentations
