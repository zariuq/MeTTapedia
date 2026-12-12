module

public import Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
public import Mettapedia.GSLT.Control.PatternTerms
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.RuleDomains

/-!
# Unknowns of two sorts on tree values

A rule over tree values needs unknowns. An unknown is a node whose tag is a one-bit string; the tag of a
constructor is never one bit long, so the encoding of a source term contains no unknown and every substitution
fixes it. The bit is the unknown's sort: `true` ranges over every tree, `false` over values, the trees headed by a
value constructor of an evaluation declaration.

* `instantiate` replaces unknowns; `instantiate_tree` says an encoded source term is fixed.
* `valueLike` is the value test on trees; on an encoded term it is the declaration's (`valueLike_tree`).
* `frame` is the frame of sorted substitutions: one object, equality of trees, substitutions that send every
  value-sorted unknown to a value or to a value-sorted unknown. The identity substitution and composites are
  sorted (`valueLike_instantiate`).

Positive: `instantiate σ (unknown b n) = σ b n`. Negative: `tag s ≠ [b]`, so no constructor node is an unknown.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Interface (Frames)
open RuleSyntax (Extensions)
open RuleSyntax.Metagraph.RuleDomains (Values)

/-! ## Tags -/

/-- No constructor tag is one bit long. -/
theorem tag_ne_bit (s : String) (b : Bool) : tag s ≠ [b] := by
  intro same
  have length := congrArg List.length same
  rw [tag, Mettapedia.Algorithms.Compression.Framing.encodePadded_length] at length
  simp only [List.length_cons, List.length_nil] at length
  omega

/-- Constructor tags name their constructors. -/
theorem tag_injective : Function.Injective tag := by
  intro a b same
  have decoded := congrArg name same
  simpa using decoded

/-- No one-bit string names a constructor. -/
theorem name_bit (b : Bool) : name [b] = none := by
  have undecoded : Mettapedia.Algorithms.Compression.Framing.decodePadded [b] = none := by
    unfold Mettapedia.Algorithms.Compression.Framing.decodePadded
    split
    · rfl
    · simp
  simp [name, undecoded]

theorem tree_apply (c : String) (args : List Pattern) : tree (.apply c args) = .node (tag c) (args.map tree) := by
  rw [tree, trees_eq]

theorem node_inj {tg tg' : KolmogorovComplexity.BinString} {xs xs' : List Tree}
    (same : (.node tg xs : Tree) = .node tg' xs') : tg = tg' ∧ xs = xs' := by
  cases same
  exact ⟨rfl, rfl⟩

/-! ## Substitution -/

/-- The unknown of sort `b` named `n`. -/
def unknown (b : Bool) (n : List Tree) : Tree := .node [b] n

mutual
  /-- Replace every unknown by the tree assigned to it. Names are not instantiated. -/
  def instantiate (σ : Bool → List Tree → Tree) : Tree → Tree
    | .leaf w => .leaf w
    | .node tg xs =>
        if tg = [true] then σ true xs else if tg = [false] then σ false xs else .node tg (instantiateList σ xs)

  /-- Substitution in each tree of a list. -/
  def instantiateList (σ : Bool → List Tree → Tree) : List Tree → List Tree
    | [] => []
    | x :: xs => instantiate σ x :: instantiateList σ xs
end

theorem instantiateList_eq (σ : Bool → List Tree → Tree) : ∀ xs : List Tree,
    instantiateList σ xs = xs.map (instantiate σ)
  | [] => by simp [instantiateList]
  | x :: xs => by simp [instantiateList, instantiateList_eq σ xs]

@[simp] theorem instantiate_leaf (σ : Bool → List Tree → Tree) (w : KolmogorovComplexity.BinString) :
    instantiate σ (.leaf w) = .leaf w := by
  rw [instantiate]

/-- An unknown is replaced by its assignment. -/
@[simp] theorem instantiate_unknown (σ : Bool → List Tree → Tree) (b : Bool) (n : List Tree) :
    instantiate σ (unknown b n) = σ b n := by
  cases b <;> simp [instantiate, unknown]

/-- A constructor node keeps its tag; its children are instantiated. -/
theorem instantiate_node (σ : Bool → List Tree → Tree) (c : String) (xs : List Tree) :
    instantiate σ (.node (tag c) xs) = .node (tag c) (xs.map (instantiate σ)) := by
  simp [instantiate, tag_ne_bit, instantiateList_eq]

mutual
  theorem instantiate_id : ∀ t : Tree, instantiate unknown t = t
    | .leaf _ => by simp
    | .node tg xs => by
        by_cases any : tg = [true]
        · subst any
          simp [instantiate, unknown]
        · by_cases val : tg = [false]
          · subst val
            simp [instantiate, unknown]
          · simp [instantiate, any, val, instantiateList_id xs]

  theorem instantiateList_id : ∀ xs : List Tree, instantiateList unknown xs = xs
    | [] => by simp [instantiateList]
    | x :: xs => by simp [instantiateList, instantiate_id x, instantiateList_id xs]
end

mutual
  theorem instantiate_comp (τ σ : Bool → List Tree → Tree) : ∀ t : Tree,
      instantiate (fun b n => instantiate τ (σ b n)) t = instantiate τ (instantiate σ t)
    | .leaf _ => by simp
    | .node tg xs => by
        by_cases any : tg = [true]
        · subst any
          simp [instantiate]
        · by_cases val : tg = [false]
          · subst val
            simp [instantiate]
          · simp [instantiate, any, val, instantiateList_comp τ σ xs]

  theorem instantiateList_comp (τ σ : Bool → List Tree → Tree) : ∀ xs : List Tree,
      instantiateList (fun b n => instantiate τ (σ b n)) xs = instantiateList τ (instantiateList σ xs)
    | [] => by simp [instantiateList]
    | x :: xs => by simp [instantiateList, instantiate_comp τ σ x, instantiateList_comp τ σ xs]
end

mutual
  /-- **An encoded source term contains no unknown**: every substitution fixes it. -/
  theorem instantiate_tree (σ : Bool → List Tree → Tree) : ∀ p : Pattern, instantiate σ (tree p) = tree p
    | .apply c args => by
        rw [tree, instantiate]
        simp [tag_ne_bit, instantiateList_trees σ args]
    | .bvar _ => by simp [tree]
    | .fvar _ => by simp [tree]
    | .lambda _ _ => by simp [tree]
    | .multiLambda _ _ _ => by simp [tree]
    | .subst _ _ => by simp [tree]
    | .collection _ _ _ => by simp [tree]

  theorem instantiateList_trees (σ : Bool → List Tree → Tree) : ∀ ps : List Pattern,
      instantiateList σ (trees ps) = trees ps
    | [] => by simp [trees, instantiateList]
    | p :: ps => by simp [trees, instantiateList, instantiate_tree σ p, instantiateList_trees σ ps]
end

/-! ## Values -/

variable (d : Declaration TermView.ofPattern)

/-- A tree that stands for a value: headed by a value constructor, or a value-sorted unknown. -/
def valueLike : Tree → Bool
  | .leaf _ => false
  | .node tg _ => tg == [false] || d.values.any (fun c => tag c == tg)

/-- **On an encoded term the value test is the declaration's.** -/
theorem valueLike_tree (p : Pattern) : valueLike d (tree p) = d.isValue p := by
  cases p with
  | apply c args =>
      have noBit : (tag c == [false]) = false := by simpa using tag_ne_bit c false
      have decided : d.values.any (fun c' => tag c' == tag c) = decide (c ∈ d.values) := by
        rw [Bool.eq_iff_iff]
        simp only [List.any_eq_true, beq_iff_eq, decide_eq_true_eq]
        exact ⟨fun ⟨c', member, same⟩ => tag_injective same ▸ member, fun member => ⟨c, member, rfl⟩⟩
      rw [tree_apply, valueLike, noBit, decided, Bool.false_or]
      exact (d.isValue_build c args).symm
  | bvar _ => simp [tree, valueLike, Declaration.isValue]
  | fvar _ => simp [tree, valueLike, Declaration.isValue]
  | lambda _ _ => simp [tree, valueLike, Declaration.isValue]
  | multiLambda _ _ _ => simp [tree, valueLike, Declaration.isValue]
  | subst _ _ => simp [tree, valueLike, Declaration.isValue]
  | collection _ _ _ => simp [tree, valueLike, Declaration.isValue]

/-- A substitution is sorted when every value-sorted unknown receives a value. -/
def Sorted (σ : Bool → List Tree → Tree) : Prop := ∀ n, valueLike d (σ false n) = true

theorem sorted_unknown : Sorted d unknown := fun n => by simp [valueLike, unknown]

variable {d}

/-- A sorted substitution sends values to values. -/
theorem valueLike_instantiate {τ : Bool → List Tree → Tree} (sorted : Sorted d τ) :
    ∀ {t : Tree}, valueLike d t = true → valueLike d (instantiate τ t) = true
  | .leaf _, h => by simp [valueLike] at h
  | .node tg xs, h => by
      by_cases any : tg = [true]
      · subst any
        simp [valueLike, tag_ne_bit] at h
      · by_cases val : tg = [false]
        · subst val
          simpa [instantiate] using sorted xs
        · simpa [instantiate, any, val, valueLike] using h

/-- **A tree that two sorted substitutions send to two different leaves is an unknown that ranges over every
tree.** A leaf and a constructor node keep their shape, and a value-sorted unknown receives no leaf. -/
theorem unknown_of_leaves {u₁ u₂ : Bool → List Tree → Tree} (sorted₁ : Sorted d u₁) {x : Tree}
    {w₁ w₂ : KolmogorovComplexity.BinString} (one : instantiate u₁ x = .leaf w₁)
    (two : instantiate u₂ x = .leaf w₂) (different : w₁ ≠ w₂) : ∃ n, x = unknown true n := by
  cases x with
  | leaf w =>
      rw [instantiate_leaf] at one two
      cases one
      cases two
      exact absurd rfl different
  | node tg xs =>
      by_cases any : tg = [true]
      · subst any
        exact ⟨xs, rfl⟩
      · by_cases val : tg = [false]
        · subst val
          have value := sorted₁ xs
          have assigned : instantiate u₁ (.node [false] xs) = u₁ false xs := by simp [instantiate]
          rw [assigned] at one
          rw [one] at value
          simp [valueLike] at value
        · simp [instantiate, any, val] at one

variable (d)

/-- The sorted substitutions. -/
abbrev Sub := {σ : Bool → List Tree → Tree // Sorted d σ}

/-- **The frame of sorted substitutions on tree values**: one object, equality of trees. -/
def frame : Frames (@Values Unit) (fun _ _ => Sub d) where
  E := Eq
  equivalence _ := ⟨Eq.refl, @Eq.symm _, @Eq.trans _⟩
  act σ t := instantiate σ.1 t
  id _ := ⟨unknown, sorted_unknown d⟩
  comp τ σ := ⟨fun b n => instantiate τ.1 (σ.1 b n), fun n => valueLike_instantiate τ.2 (σ.2 n)⟩
  act_id t := instantiate_id t
  act_comp g f t := instantiate_comp g.1 f.1 t
  preserves := by
    intro a b f s t same
    exact congrArg _ same

/-- Firings of this frame keep the frame: the opened unknowns are unknowns of the one object. -/
abbrev extensions := Extensions.identity.{0, 0, 0, 0} (frame d)

@[simp] theorem frame_act (σ : Sub d) (t : Tree) : (frame d).act (a := ()) (b := ()) σ t = instantiate σ.1 t := rfl

@[simp] theorem frame_id : ((frame d).id ()).1 = unknown := rfl

theorem frame_E (s t : Tree) : (frame d).E (a := ()) s t ↔ s = t := Iff.rfl

#print axioms instantiate_tree
#print axioms valueLike_tree
#print axioms unknown_of_leaves
#print axioms frame

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
