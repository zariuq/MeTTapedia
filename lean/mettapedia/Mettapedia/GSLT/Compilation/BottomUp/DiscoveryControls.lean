module

public import Mettapedia.GSLT.Compilation.BottomUp.Discovery
public import Mettapedia.GSLT.Compilation.BottomUp.RankedQuestions

/-!
# Termination and limits of question discovery

A local history may compare variable spellings as holes. The global
table additionally needs a finite number of spellings at each shape.
The examples distinguish growing depth from ever wider flat forms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Discovery

open Ranked

universe u v w
variable {K : Type u} {L : Type v} {J : Type w} {arity : L → ℕ} {inputs : J → ℕ}

theorem ranked [Finite L] [Finite J] (shape : K → Question arity inputs)
    (keys : ∀ q, {k | shape k = q}.Finite) (calls : K → List K) (roots : List K) :
    WellFounded (Extends (Question.Local shape)) ∧
    ∃ r n, Run (Question.Stop shape) calls [] roots r n ∧
      ∀ table, r = .made table →
        (∀ x, x ∈ table ↔ Reachable calls roots x) ∧ table.Nodup ∧
        n = roots.length + edges calls table ∧ table.length ≤ n := by
  obtain ⟨r, n, run⟩ := terminates (Question.stop_ordered shape keys) calls [] roots
  refine ⟨finite_paths (Question.local_ordered shape), r, n, run, ?_⟩
  rintro table rfl
  exact ⟨run.exactly, by simpa [edges] using run.visits List.nodup_nil⟩

namespace Limits

/-- A form of width n+1 over a single nullary token. -/
def flat (n : ℕ) : Tree (id : ℕ → ℕ) :=
  .node (n+1) fun _ => .node 0 Fin.elim0

private theorem misses_leaf (i : ℕ) :
    ¬Tree.Inside (flat i) (.node 0 Fin.elim0) := by
  unfold flat
  intro h
  cases h with
  | dive j _ => exact Fin.elim0 j

theorem widening {i j : ℕ} (lt : i < j) : ¬Tree.Inside (flat i) (flat j) := by
  unfold flat
  intro h
  cases h with
  | dive _ below => exact misses_leaf i below
  | couple => exact lt_irrefl _ lt

/-- The extension to unbounded widths fails even with no fresh variables. -/
theorem widths : ¬WellQuasiOrdered (Tree.Inside (arity := (id : ℕ → ℕ))) := by
  intro h
  obtain ⟨i, j, lt, part⟩ := h flat
  exact widening lt part

/-- Fresh constants also escape comparison, even at depth zero. -/
def fresh (n : ℕ) : Tree (fun _ : ℕ => 0) := .node n Fin.elim0

theorem constants : ¬WellQuasiOrdered (Tree.Inside (arity := fun _ : ℕ => 0)) := by
  intro h
  obtain ⟨i, j, lt, part⟩ := h fresh
  unfold fresh at part
  cases part with
  | dive k _ => exact Fin.elim0 k
  | couple => exact lt_irrefl _ lt

/-- Number the names of an open variable. Each has the same normalized
shape, a single argument with a hole. -/
def hole (_ : ℕ) : Question (fun _ : Bool => 0) (fun _ : Bool => 1) :=
  .ask true fun _ => .node false Fin.elim0

theorem fresh_holes :
    WellQuasiOrdered (Question.Local hole) ∧ ¬WellQuasiOrdered (Question.Stop hole) := by
  refine ⟨Question.local_ordered hole, ?_⟩
  intro h
  obtain ⟨i, j, lt, eq | ⟨grow, _⟩⟩ := h id
  · exact lt.ne eq
  · exact lt_irrefl _ grow

/-- An empty tail ends a finite expansion with sharing and mutual recursion. -/
def repeatCalls (x : Bool) : List Bool := if x then [false, false] else [true]

theorem shared : Run Eq repeatCalls [] [true] (.made [false, true]) 4 := by
  refine .expand (by simp) (by simp) ?_
  change Run Eq repeatCalls [true] [false, false] _ _
  refine .expand (by simp) (by simp) ?_
  exact .hit (by simp) (.hit (by simp) .done)

/-- Even a finite collection of roots can trigger a refusal. A stop
comparison provides no proof that an infinite path exists. -/
theorem independent :
    Run (· ≤ ·) (fun _ : ℕ => []) [] [1,2] (.refused 1 2) 2 := by
  refine .expand (by simp) (by simp) ?_
  exact .reject (by simp) (by simp) (by decide)

end Limits
end Mettapedia.GSLT.Compilation.BottomUp.Discovery
