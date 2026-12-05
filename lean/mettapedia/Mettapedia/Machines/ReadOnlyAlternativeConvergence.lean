module

public import Mettapedia.Machines.ReadOnlyAlternativeClosure

/-! Convergence of positive read layers on a finite inventory. The
inventory must bound the actual reads and newly witnessed answers; a
stable-looking poll is not a convergence test. At sufficient depth the
executable finite table check succeeds. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

open ReadOnlyQuery (run)

variable {Key Value : Type*} (body : Key → Layer Key Value)

theorem evaluate_grows (depth : Nat) (key : Key) {answer : Value}
    (seen : answer ∈ evaluate body depth key) : answer ∈ evaluate body (depth + 1) key := by
  induction depth generalizing key answer with
  | zero => cases seen
  | succ depth ih =>
    have witness := (Layer.mem_lower (evaluate body depth) (body key) answer).mp seen
    exact (Layer.mem_lower (evaluate body (depth + 1)) (body key) answer).mpr
      ((body key).monotone (fun k _ present => ih k present) witness)

theorem evaluate_monotone {depth more : Nat} (enough : depth ≤ more) (key : Key) {answer : Value}
    (seen : answer ∈ evaluate body depth key) : answer ∈ evaluate body more key := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction extra with
  | zero => exact seen
  | succ extra ih => exact evaluate_grows body (depth + extra) key ih

theorem list_threshold {A : Type*} (items : List A) (known : A → Nat → Prop)
    (keeps : ∀ item {n m}, n ≤ m → known item n → known item m) :
    ∃ bound, ∀ item ∈ items, (∃ depth, known item depth) → known item bound := by
  classical
  induction items with
  | nil => exact ⟨0, fun _ never => by cases never⟩
  | cons head tail ih =>
    obtain ⟨bound, remaining⟩ := ih
    by_cases existsHead : ∃ depth, known head depth
    · obtain ⟨found, witnessed⟩ := existsHead
      refine ⟨max found bound, fun item listed accepted => ?_⟩
      rcases List.mem_cons.mp listed with rfl | later
      · exact keeps _ (Nat.le_max_left _ _) witnessed
      · exact keeps item (Nat.le_max_right _ _) (remaining item later accepted)
    · refine ⟨bound, fun item listed accepted => ?_⟩
      rcases List.mem_cons.mp listed with rfl | later
      · exact (existsHead accepted).elim
      · exact remaining item later accepted

variable [DecidableEq Key]

theorem fetch_sample_absent (keys : List Key) (depth : Nat) (key : Key) (absent : key ∉ keys) :
    fetch (sample body keys depth) key = [] := by
  induction keys with
  | nil => rfl
  | cons first rest ih =>
    have differs : key ≠ first := fun same => absent (same ▸ List.mem_cons_self)
    have unequal : (key == first) = false := by simp [differs]
    simp only [sample, fetch, List.map_cons, List.lookup, unequal]
    exact ih (fun member => absent (List.mem_cons_of_mem _ member))

theorem sample_only_witnessed (keys : List Key) (depth : Nat) (key : Key) {answer : Value}
    (seen : answer ∈ fetch (sample body keys depth) key) : answer ∈ evaluate body depth key := by
  by_cases present : key ∈ keys
  · rwa [fetch_sample body keys depth key present] at seen
  · rw [fetch_sample_absent body keys depth key present] at seen
    cases seen

theorem answer_from_sample (keys : List Key) (depth : Nat) (key : Key) {answer : Value}
    (seen : answer ∈ (run (fetch (sample body keys depth)) (body key).lower).answer) :
    answer ∈ evaluate body (depth + 1) key := by
  have related := (Layer.mem_lower _ _ _).mp seen
  exact (Layer.mem_lower _ _ _).mpr ((body key).monotone (fun req _ member => sample_only_witnessed body keys depth req member) related)

variable [DecidableEq Value]

/-- A finite inventory of reachable reads and answers yields a common
depth at which the executable closure certificate succeeds. The theorem
does not require a decreasing rank on individual reads, so finite cycles
are included. -/
theorem closed_eventually (keys : List Key) (values : List Value)
    (reads : ∀ depth key, key ∈ keys → ∀ read ∈ (run (fetch (sample body keys depth)) (body key).lower).reads,
      read.1 ∈ keys)
    (outputs : ∀ depth key, key ∈ keys → ∀ answer ∈ evaluate body depth key, answer ∈ values) :
    ∃ bound, ∀ depth, bound ≤ depth → closed body keys depth = true := by
  let candidates := keys.flatMap (fun key => values.map (Prod.mk key))
  obtain ⟨bound, witnessed⟩ := list_threshold candidates
    (fun (candidate : Key × Value) depth => candidate.2 ∈ evaluate body depth candidate.1)
    (fun candidate {_ _} enough seen => evaluate_monotone body enough candidate.1 seen)
  refine ⟨bound, fun depth enough => ?_⟩
  apply List.all_eq_true.mpr
  intro key registered
  apply Bool.and_eq_true_iff.mpr
  constructor
  · exact List.all_eq_true.mpr (fun read present => List.contains_iff_mem.mpr (reads depth key registered read present))
  · apply List.all_eq_true.mpr
    intro answer listed
    apply List.contains_iff_mem.mpr
    rw [fetch_sample body keys depth key registered]
    have atNext := answer_from_sample body keys depth key listed
    have bounded := outputs (depth + 1) key registered answer atNext
    have present : (key, answer) ∈ candidates := List.mem_flatMap.mpr ⟨key, registered, List.mem_map_of_mem bounded⟩
    exact evaluate_monotone body enough key (witnessed (key, answer) present ⟨depth + 1, atNext⟩)

end Mettapedia.Machines.ReadOnlyAlternatives
