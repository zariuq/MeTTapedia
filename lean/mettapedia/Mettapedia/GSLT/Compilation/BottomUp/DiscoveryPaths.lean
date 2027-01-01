module

public import Mettapedia.GSLT.Compilation.BottomUp.Discovery

/-!
# Comparing only ancestors during discovery

Comparing against the whole memo table may refuse two unrelated roots
of a perfectly finite program. The table still shares exact calls from
anywhere. A request carries its own path for growth comparisons.

Bound the work queue by the size of the unshared expansion forest cut at
the first embedding on each path. The upper bound can be much larger than
the real cost. Erasing paths on success recovers the *exact* occurrence
count of the shared traversal as well as its closure theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Discovery.Paths

universe u
variable {K : Type u} {stop : K → K → Prop}

structure Request (K : Type u) where
  key : K
  above : List K

def initial (roots : List K) := roots.map fun k => Request.mk k []

def children (calls : K → List K) (x : Request K) : List (Request K) :=
  (calls x.key).map fun child => ⟨child, x.key :: x.above⟩

def Allows (stop : K → K → Prop) (x : Request K) :=
  ∀ a ∈ x.above, ¬stop a x.key

variable (order : WellQuasiOrdered stop) (calls : K → List K)

open Classical in
noncomputable def tree : List K → K → ℕ :=
  (finite_paths order).fix fun above next key =>
    if fresh : ∀ a ∈ above, ¬stop a key then
      ((calls key).map (next (key :: above) ⟨key, rfl, fresh⟩)).sum + 1
    else 1

noncomputable def budget (todo : List (Request K)) : ℕ :=
  (todo.map fun x => tree order calls x.above x.key).sum

theorem single (x : Request K) (todo : List (Request K)) :
    budget order calls (x :: todo) = tree order calls x.above x.key + budget order calls todo := by
  simp [budget]

theorem paid (x : Request K) (todo : List (Request K)) :
    budget order calls todo < budget order calls (x :: todo) := by
  rw [single, tree, WellFounded.fix_eq]
  dsimp only
  split <;> omega

theorem expands (x : Request K) (todo : List (Request K)) (h : Allows stop x) :
    budget order calls (x :: todo) = budget order calls (todo ++ children calls x) + 1 := by
  rw [single]
  have add : tree order calls x.above x.key = budget order calls (children calls x) + 1 := by
    rw [tree, WellFounded.fix_eq]
    dsimp only
    unfold Allows at h
    rw [dite_eq_left h]
    simp only [budget, children, List.map_map, Function.comp_def, tree]
  rw [add]
  simp only [budget, List.map_append, List.sum_append]
  omega

inductive Walk (stop : K → K → Prop) (calls : K → List K) :
    List K → List (Request K) → Outcome K → ℕ → Prop where
  | done {seen} : Walk stop calls seen [] (.made seen) 0
  | hit {x : Request K} {seen todo result n} : x.key ∈ seen →
      Walk stop calls seen todo result n → Walk stop calls seen (x :: todo) result (n+1)
  | reject {x : Request K} {a seen todo} : x.key ∉ seen → a ∈ x.above → stop a x.key →
      Walk stop calls seen (x :: todo) (.refused a x.key) 1
  | expand {x : Request K} {seen todo result n} : x.key ∉ seen → Allows stop x →
      Walk stop calls (x.key :: seen) (todo ++ children calls x) result n →
      Walk stop calls seen (x :: todo) result (n+1)

include order in
theorem terminates (seen : List K) (todo : List (Request K)) :
    ∃ r n, Walk stop calls seen todo r n ∧ n ≤ budget order calls todo := by
  classical
  induction todo using (measure (budget order calls)).wf.induction generalizing seen with
  | h todo ih =>
    cases todo with
    | nil => exact ⟨_, _, .done, Nat.zero_le _⟩
    | cons x todo =>
      have smaller := paid order calls x todo
      by_cases hit : x.key ∈ seen
      · obtain ⟨r, n, walk, bound⟩ := ih todo smaller seen
        exact ⟨r, _, .hit hit walk, by omega⟩
      by_cases h : Allows stop x
      · have cost := expands order calls x todo h
        have less : budget order calls (todo ++ children calls x) < budget order calls (x :: todo) :=
          by omega
        obtain ⟨r, n, walk, bound⟩ := ih _ less (x.key :: seen)
        exact ⟨r, _, .expand hit h walk, by omega⟩
      unfold Allows at h
      push Not at h
      obtain ⟨a, above, blocks⟩ := h
      exact ⟨_, _, .reject hit above blocks, by omega⟩

variable {calls} {seen table : List K} {todo : List (Request K)} {n : ℕ}

theorem Walk.erase (h : Walk stop calls seen todo (.made table) n) :
    Run Eq calls seen (todo.map Request.key) (.made table) n := by
  generalize result : Outcome.made table = r at h
  induction h with
  | done => exact .done
  | hit mem _ ih => exact .hit mem (ih result)
  | reject => cases result
  | @expand x seen todo _ _ fresh _ _ ih =>
    refine .expand fresh (fun a ha eq => fresh (eq ▸ ha)) ?_
    simpa [children, Function.comp_def] using ih result

theorem Walk.share {roots : List K} (h : Walk stop calls [] (initial roots) (.made table) n) :
    Run Eq calls [] roots (.made table) n := by
  simpa [initial, Function.comp_def] using h.erase

/-- Two distinct roots neither of which generates any further calls.
They can be ordered by the growth comparison without a refusal. -/
theorem independent :
    Walk (· ≤ ·) (fun _ : ℕ => []) [] (initial [1,2]) (.made [2,1]) 2 := by
  apply Walk.expand (by simp) (by simp [Allows])
  apply Walk.expand (by simp) (by simp [Allows])
  exact .done

end Mettapedia.GSLT.Compilation.BottomUp.Discovery.Paths
