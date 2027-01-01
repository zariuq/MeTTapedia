module

public import Mathlib.Order.WellFounded
public import Mathlib.Order.WellQuasiOrder
public import Mathlib.Data.List.Nodup

/-!
# Finite discovery of residual functions

An expansion produces a finite list of calls, possibly containing the
same function many times. Exact calls already in the table are shared.
A separate comparison may stop discovery and request a different
specialization policy. The comparison need only be well-quasi-ordered.

A successful table is the least call-closed set containing the roots.
Every key is expanded once. The number of queue visits counts occurrences
including duplicates, independently of the cost of each expansion or
the data structure used for lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Discovery

universe u
variable {K : Type u}

/-- Every old key survives and the new key passed all comparisons. -/
def Extends (stop : K → K → Prop) (next seen : List K) : Prop :=
  ∃ x, next = x :: seen ∧ ∀ a ∈ seen, ¬stop a x

/-- This also applies to the ancestor stack of a single unfolding. -/
theorem finite_paths {stop : K → K → Prop} (order : WellQuasiOrdered stop) :
    WellFounded (Extends stop) := by
  rw [wellFounded_iff_isEmpty_descending_chain]
  constructor
  rintro ⟨stack, steps⟩
  choose x eq fresh using steps
  obtain ⟨i, j, lt, cut⟩ := order x
  have kept : x i ∈ stack j := by
    clear cut
    induction j, lt using Nat.le_induction with
    | base => rw [eq]; exact List.mem_cons_self
    | succ n _ ih =>
      rw [eq]
      exact List.mem_cons_of_mem _ ih
  exact fresh j _ kept cut

inductive Outcome (K : Type u) where
  | made (table : List K)
  | refused (earlier later : K)

variable {stop : K → K → Prop} {calls : K → List K}

/-- Process pending requests in arrival order. Only a new key invokes
the expansion function. -/
inductive Run (stop : K → K → Prop) (calls : K → List K) :
    List K → List K → Outcome K → ℕ → Prop where
  | done {seen} : Run stop calls seen [] (.made seen) 0
  | hit {x seen todo result n} : x ∈ seen →
      Run stop calls seen todo result n → Run stop calls seen (x :: todo) result (n+1)
  | reject {x a seen todo} : x ∉ seen → a ∈ seen → stop a x →
      Run stop calls seen (x :: todo) (.refused a x) 1
  | expand {x seen todo result n} : x ∉ seen → (∀ a ∈ seen, ¬stop a x) →
      Run stop calls (x :: seen) (todo ++ calls x) result n →
      Run stop calls seen (x :: todo) result (n+1)

/-- Emptying the queue or refusing is inevitable. This places no
termination requirement on the generated program itself. -/
theorem terminates (order : WellQuasiOrdered stop) (calls : K → List K)
    (seen todo : List K) : ∃ result n, Run stop calls seen todo result n := by
  classical
  induction seen using (finite_paths order).induction generalizing todo with
  | h seen extend =>
    induction todo with
    | nil => exact ⟨_, _, .done⟩
    | cons x todo rest =>
      by_cases hit : x ∈ seen
      · obtain ⟨r, n, run⟩ := rest
        exact ⟨_, _, .hit hit run⟩
      by_cases block : ∃ a ∈ seen, stop a x
      · obtain ⟨a, ha, step⟩ := block
        exact ⟨_, _, .reject hit ha step⟩
      have fresh : ∀ a ∈ seen, ¬stop a x := fun a ha bad => block ⟨a, ha, bad⟩
      obtain ⟨r, n, run⟩ := extend (x :: seen) ⟨x, rfl, fresh⟩ (todo ++ calls x)
      exact ⟨_, _, .expand hit fresh run⟩

def Closed (calls : K → List K) (S : K → Prop) : Prop :=
  ∀ x, S x → ∀ y ∈ calls x, S y

inductive Reachable (calls : K → List K) (roots : List K) : K → Prop where
  | root {x} : x ∈ roots → Reachable calls roots x
  | next {x y} : Reachable calls roots x → y ∈ calls x → Reachable calls roots y

variable {seen todo table : List K} {n : ℕ}

theorem Run.stays (run : Run stop calls seen todo (.made table) n)
    {S : K → Prop} (closed : Closed calls S)
    (earlier : ∀ x ∈ seen, S x) (queue : ∀ x ∈ todo, S x) :
    ∀ x ∈ table, S x := by
  generalize eq : Outcome.made table = result at run
  induction run with
  | done => cases eq; exact earlier
  | hit _ _ ih => exact ih earlier (fun x hx => queue x (List.mem_cons_of_mem _ hx)) eq
  | reject => cases eq
  | @expand x seen todo _ _ _ _ _ ih =>
    have here := queue x List.mem_cons_self
    apply ih _ _ eq
    · simpa only [List.mem_cons, forall_eq_or_imp] using And.intro here earlier
    intro y hy
    rcases List.mem_append.mp hy with left | right
    · exact queue y (List.mem_cons_of_mem _ left)
    · exact closed _ here _ right

theorem Run.covers (run : Run stop calls seen todo (.made table) n) :
    (∀ x ∈ seen, x ∈ table) ∧ (∀ x ∈ todo, x ∈ table) ∧
    (∀ x ∈ table, x ∉ seen → ∀ y ∈ calls x, y ∈ table) := by
  generalize eq : Outcome.made table = result at run
  induction run with
  | done => cases eq; exact ⟨fun _ h => h, by simp, fun _ h h' => (h' h).elim⟩
  | hit mem _ ih =>
    obtain ⟨s, t, c⟩ := ih eq
    exact ⟨s, by simp only [List.mem_cons, forall_eq_or_imp]; exact ⟨s _ mem, t⟩, c⟩
  | reject => cases eq
  | @expand x seen todo _ _ _ _ _ ih =>
    obtain ⟨s, t, c⟩ := ih eq
    refine ⟨fun y hy => s _ (List.mem_cons_of_mem _ hy), ?_, ?_⟩
    · simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨s _ List.mem_cons_self, fun y hy => t y (List.mem_append_left _ hy)⟩
    intro a ha fresh y hy
    by_cases same : a = x
    · subst a
      exact t y (List.mem_append_right _ hy)
    exact c a ha (by simp [fresh, same]) y hy

theorem Run.exactly (run : Run stop calls [] todo (.made table) n) (x : K) :
    x ∈ table ↔ Reachable calls todo x := by
  constructor
  · exact run.stays (S := Reachable calls todo) (fun _ hx _ hy => .next hx hy)
      (by simp) (fun _ h => .root h) x
  intro path
  induction path with
  | root h => exact run.covers.2.1 _ h
  | next _ hy ih => exact run.covers.2.2 _ ih (by simp) _ hy

def edges (calls : K → List K) : List K → ℕ
  | [] => 0
  | x :: xs => (calls x).length + edges calls xs

theorem Run.visits (run : Run stop calls seen todo (.made table) n) (unique : seen.Nodup) :
    table.Nodup ∧ n + edges calls seen = todo.length + edges calls table ∧
    table.length ≤ n + seen.length := by
  generalize eq : Outcome.made table = result at run
  induction run with
  | done => cases eq; simp [unique]
  | hit _ _ ih =>
    obtain ⟨nd, count, bound⟩ := ih unique eq
    refine ⟨nd, ?_, ?_⟩
    · rw [List.length_cons]; omega
    · omega
  | reject => cases eq
  | expand fresh _ _ ih =>
    obtain ⟨nd, count, bound⟩ := ih (List.nodup_cons.mpr ⟨fresh, unique⟩) eq
    simp only [edges, List.length_append, List.length_cons] at count bound
    refine ⟨nd, ?_, ?_⟩
    · rw [List.length_cons]; omega
    · omega

end Mettapedia.GSLT.Compilation.BottomUp.Discovery
