module

public import Mettapedia.GSLT.Compilation.BottomUp.ApplicationEmbedding

/-!
# An executable growth policy with fixed judgment inputs

Select a finite label for each token that can occur in an unfolded
form. Keep the head of a form in position zero, allow skipped arguments,
and descend in both. At a judgment compare operands pointwise. Only
the number of top-level input slots is bounded here. The exact keys
and their terms can both range over infinite sets.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Application

open Ranked Variadic

universe u v w
variable {L : Type u} {J : Type v} {K : Type w}

/-- Nonempty forms can couple at their first children. Skipping fields
is allowed only in their remaining tails. -/
theorem inside_iff {a b : L} {m n : ℕ} (f : Fin (m+1) → Form L) (g : Fin (n+1) → Form L) :
    Inside (.node (a,m+1) f) (.node (b,n+1) g) ↔
      (a = b ∧ Inside (f 0) (g 0) ∧ List.SublistForall₂ Inside
        (List.ofFn fun i : Fin m => f i.succ) (List.ofFn fun i : Fin n => g i.succ)) ∨
      ∃ i, Inside (.node (a,m+1) f) (g i) := by
  constructor
  · intro h
    cases h with
    | descend i part => exact Or.inr ⟨i, part⟩
    | spine _ mono head fields => exact Or.inl ⟨rfl, head, Fields.selected mono fields⟩
  rintro (⟨rfl, head, fields⟩ | ⟨i, part⟩)
  · exact coupled _ _ head fields
  · exact .descend i part

theorem size_check {xs ys : List (Form L)} (sub : List.Forall₂ Inside xs ys) :
    (xs.map Tree.nodes).sum ≤ (ys.map Tree.nodes).sum := by
  induction sub with
  | nil => exact Nat.le_refl _
  | cons h _ ih => exact Nat.add_le_add h.embeds.size ih

variable (head : K → J) (args : K → List (Form L))

def Earlier (x y : K) :=
  head x = head y ∧
  ((args x).map Tree.nodes).sum ≤ ((args y).map Tree.nodes).sum ∧
  List.Forall₂ Inside (args x) (args y)

/-- Keep a recurring judgment and arity. Its inputs form a finite
product of the relation with a distinguished head. -/
theorem questions [Finite L] [Finite J] (maxInputs : ℕ)
    (bound : ∀ k, (args k).length ≤ maxInputs) : WellQuasiOrdered (Earlier head args) := by
  intro f
  let tag (i : ℕ) : J × Fin (maxInputs+1) :=
    (head (f i), ⟨(args (f i)).length, Nat.lt_succ_of_le (bound _)⟩)
  obtain ⟨g, agree⟩ := (Finite.wellQuasiOrdered (@Eq (J × Fin (maxInputs+1)))).exists_monotone_subseq tag
  let n := (args (f (g 0))).length
  have length (i : ℕ) : n = (args (f (g i))).length :=
    congrArg (fun t => t.2.val) (agree 0 i (Nat.zero_le _))
  let row (i : ℕ) (k : Fin n) := (args (f (g i))).get (Fin.cast (length i) k)
  obtain ⟨i, j, lt, part⟩ := WellQuasiOrdered.pi (ι := Fin n)
    (r := fun _ => @Inside L) (fun _ => ordered) row
  have aligned : List.Forall₂ Inside (args (f (g i))) (args (f (g j))) := by
    refine List.forall₂_iff_get.mpr ⟨(length i).symm.trans (length j), fun k hi _ => ?_⟩
    exact part ⟨k, (length i).symm ▸ hi⟩
  exact ⟨_, _, g.strictMono lt, congrArg Prod.fst (agree i j lt.le), size_check aligned, aligned⟩

/-- Neither the guard nor the cache needs a global name for a variable.
Shape collisions on a memo miss can stop expansion but cannot authorize
substitution of the earlier function. -/
theorem finite [Finite L] [Finite J] (maxInputs : ℕ)
    (bound : ∀ k, (args k).length ≤ maxInputs) (calls : K → List K) (roots : List K) :
    WellFounded (Discovery.Extends (Earlier head args)) ∧
      ∃ result visits, Discovery.Paths.Walk (Earlier head args) calls []
          (Discovery.Paths.initial roots) result visits ∧
        ∀ table, result = .made table →
          table.Nodup ∧ (∀ q, q ∈ table ↔ Discovery.Reachable calls roots q) ∧
          visits = roots.length + Discovery.edges calls table := by
  have wqo := questions head args maxInputs bound
  obtain ⟨result, n, run, _⟩ := Discovery.Paths.terminates wqo calls [] (Discovery.Paths.initial roots)
  refine ⟨Discovery.finite_paths wqo, result, n, run, ?_⟩
  rintro table rfl
  have exactCount := run.share.visits List.nodup_nil
  exact ⟨exactCount.1, run.share.exactly, by simpa [Discovery.edges] using exactCount.2.1⟩

end Mettapedia.GSLT.Compilation.BottomUp.Application
