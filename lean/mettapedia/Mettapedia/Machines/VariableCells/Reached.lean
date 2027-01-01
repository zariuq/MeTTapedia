module

public import Mettapedia.Machines.VariableCells.Branches
public import Mettapedia.Logic.Relation.StoreDependencies

/-!
# The variables that a term reaches

A term reaches a variable if the bindings lead from one of its variables to it (`Reaches`). The variables
that it reaches are the least set that holds the variables of the term and that no binding leaves
(`reaches_iff_least`). Such sets are the *out-closed* ones of `Logic.Relation.StoreDependencies`.

A branch finds them by a walk in rounds (`reached`). This is the saturation of
`Logic.Relation.BoundedReachability`, along the variables that a value mentions. With one round for each
variable of the branch **the walk finds exactly what the term reaches** (`mem_reached`), also if bindings are
cyclic.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VariableCells

open Mettapedia.Logic.Relation
open Mettapedia.Logic.Relation.StoreDependencies (OutClosed)

universe u v

variable {X : Type u} {T : Type v} {vars : T → List X} {σ : X → Option T}

/-! ## Where the bindings lead -/

/-- Following bindings of `σ` from a variable of `L` never leaves `L`. -/
abbrev Stays (vars : T → List X) (σ : X → Option T) (L : X → Prop) : Prop :=
  OutClosed (Image := fun _ => T) vars σ L

/-- **`t` reaches `x`**: the bindings lead from a variable of `t` to `x`, in any number of steps. A step goes
from a bound variable to a variable that its value mentions. -/
def Reaches (vars : T → List X) (σ : X → Option T) (t : T) (x : X) : Prop :=
  ∃ y ∈ vars t, Relation.ReflTransGen (fun a b => ∃ u, σ a = some u ∧ b ∈ vars u) y x

theorem Reaches.of_mem {t : T} {x : X} (occurs : x ∈ vars t) : Reaches vars σ t x := ⟨x, occurs, .refl⟩

theorem Reaches.trans {t u : T} {y x : X} (first : Reaches vars σ t y) (bound : σ y = some u)
    (rest : Reaches vars σ u x) : Reaches vars σ t x := by
  obtain ⟨a, mem, path⟩ := first
  obtain ⟨b, occurs, onward⟩ := rest
  exact ⟨a, mem, (path.tail ⟨u, bound, occurs⟩).trans onward⟩

/-- No binding leaves what a term reaches. -/
theorem stays_reaches (t : T) : Stays vars σ (Reaches vars σ t) :=
  fun _ _ bound reach _ occurs => reach.trans bound (.of_mem occurs)

/-- Whatever holds of the variables of `t` and passes on along bindings holds of all that `t`
reaches. -/
theorem Reaches.mem {t : T} {x : X} {L : X → Prop} (reach : Reaches vars σ t x) (stays : Stays vars σ L)
    (starts : ∀ y ∈ vars t, L y) : L x := by
  obtain ⟨y, mem, path⟩ := reach
  induction path with
  | refl => exact starts y mem
  | tail _ step ih =>
    obtain ⟨u, bound, occurs⟩ := step
    exact stays _ u bound ih _ occurs

/-- **What a term reaches is the least set that holds its variables and that no binding leaves.** -/
theorem reaches_iff_least {t : T} {x : X} : Reaches vars σ t x ↔
    ∀ L : X → Prop, Stays vars σ L → (∀ y ∈ vars t, L y) → L x :=
  ⟨fun reach _ => reach.mem, fun least => least _ (stays_reaches t) fun _ => .of_mem⟩

/-- **Part by part**: a term reaches its own variables, and what their values reach. -/
theorem part_by_part {t : T} {x : X} :
    Reaches vars σ t x ↔ x ∈ vars t ∨ ∃ y ∈ vars t, ∃ u, σ y = some u ∧ Reaches vars σ u x := by
  constructor
  · rintro ⟨y, mem, path⟩
    rcases Relation.ReflTransGen.cases_head path with rfl | ⟨z, ⟨u, bound, occurs⟩, onward⟩
    · exact .inl mem
    · exact .inr ⟨y, mem, u, bound, z, occurs, onward⟩
  · rintro (occurs | ⟨y, mem, u, bound, reach⟩)
    · exact .of_mem occurs
    · exact (Reaches.of_mem mem).trans bound reach

/-- With fewer bindings a term reaches less. -/
theorem Reaches.of_sub {τ : X → Option T} {t : T} {x : X} (reach : Reaches vars σ t x)
    (fewer : ∀ y u, σ y = some u → τ y = some u) : Reaches vars τ t x :=
  reach.mem (fun y u bound mem _ occurs => mem.trans (fewer y u bound) (.of_mem occurs)) fun _ => .of_mem

/-! ## The walk -/

variable [DecidableEq X] {look : X → Option (Option T)}

/-- The bindings that a branch finds when it asks. -/
abbrev bindings (look : X → Option (Option T)) (x : X) : Option T := (look x).join

/-- Following a binding that a branch finds never leaves `L`. -/
abbrev Closed (vars : T → List X) (look : X → Option (Option T)) (L : X → Prop) : Prop :=
  Stays vars (bindings look) L

theorem mem_onward {x y : X} : y ∈ onward vars look x ↔ ∃ u, bindings look x = some u ∧ y ∈ vars u := by
  simp only [onward, bindings, List.mem_toFinset]
  cases (look x).join <;> simp

private theorem onward_subset {K : List X} (closed : Closed vars look (· ∈ K)) :
    ∀ x ∈ K.toFinset, onward vars look x ⊆ K.toFinset := fun x mem y occurs => by
  obtain ⟨u, bound, inside⟩ := mem_onward.1 occurs
  exact List.mem_toFinset.2 (closed x u bound (List.mem_toFinset.1 mem) y inside)

/-- **What the walk finds is closed**, if the variables of the branch are, and there is a round for
each of them. -/
theorem closed_reached {K : List X} (closed : Closed vars look (· ∈ K)) {t : T}
    (inside : ∀ y ∈ vars t, y ∈ K) {rounds : ℕ} (enough : K.length ≤ rounds) :
    Closed vars look (· ∈ reached vars look rounds t) := by
  have fixed : saturateStep (onward vars look) (reached vars look rounds t) = reached vars look rounds t :=
    saturateStep_saturate_of_carrier _ K.toFinset (onward_subset closed) rounds _
      (fun y mem => List.mem_toFinset.2 (inside y (List.mem_toFinset.1 mem)))
      ((List.toFinset_card_le K).trans (enough.trans (Nat.le_add_right _ _)))
  intro x u bound mem y occurs
  rw [← fixed]
  exact mem_saturateStep.2 (.inr ⟨x, mem, mem_onward.2 ⟨u, bound, occurs⟩⟩)

theorem reached_subset {K : List X} (closed : Closed vars look (· ∈ K)) {t : T}
    (inside : ∀ y ∈ vars t, y ∈ K) (rounds : ℕ) : ∀ y ∈ reached vars look rounds t, y ∈ K := fun _ mem =>
  List.mem_toFinset.1 (saturate_subset_of_closed (onward_subset closed) rounds _
    (fun y mem => List.mem_toFinset.2 (inside y (List.mem_toFinset.1 mem))) mem)

theorem vars_subset_reached (t : T) (rounds : ℕ) : ∀ y ∈ vars t, y ∈ reached vars look rounds t :=
  fun _ mem => subset_saturate _ _ (List.mem_toFinset.2 mem)

/-- **The walk finds exactly what the term reaches.** -/
theorem mem_reached {K : List X} (closed : Closed vars look (· ∈ K)) {t : T}
    (inside : ∀ y ∈ vars t, y ∈ K) {rounds : ℕ} (enough : K.length ≤ rounds) {y : X} :
    y ∈ reached vars look rounds t ↔ Reaches vars (bindings look) t y := by
  classical
  refine ⟨fun mem => ?_, fun reach =>
    reach.mem (closed_reached closed inside enough) (vars_subset_reached t rounds)⟩
  have within := saturate_subset_of_closed (next := onward vars look)
    (t := K.toFinset.filter (Reaches vars (bindings look) t)) (fun x here z occurs => ?_) rounds
    (vars t).toFinset (fun z occurs => ?_) mem
  · exact (Finset.mem_filter.1 within).2
  · obtain ⟨known, reach⟩ := Finset.mem_filter.1 here
    obtain ⟨u, bound, inside⟩ := mem_onward.1 occurs
    exact Finset.mem_filter.2 ⟨onward_subset closed x known occurs, reach.trans bound (.of_mem inside)⟩
  · have occurs := List.mem_toFinset.1 occurs
    exact Finset.mem_filter.2 ⟨List.mem_toFinset.2 (inside z occurs), .of_mem occurs⟩

end Mettapedia.Machines.VariableCells
