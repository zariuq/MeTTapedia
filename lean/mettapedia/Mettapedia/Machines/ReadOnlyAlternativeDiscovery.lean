module

public import Mettapedia.Machines.ReadOnlyAlternativeBounds
public import Mettapedia.Machines.ReadOnlyAlternativeQuotient

/-! The adaptive footprint of bounded positive read layers eventually
contains every required table seat. A seat is a key, even when its answer
is empty. Convergence needs no externally supplied closed table. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

open ReadOnlyQuery (run run_bind run_map run_flatTraverse_reads)

variable {Key Value : Type*}

namespace Layer

theorem bounded_recode (keys : Key → Key) (values : Value → Value)
    {request before : Key → Prop} {reply after : Value → Prop}
    (read : ∀ q, request q → before (keys q)) (write : ∀ v, reply v → after (values v))
    (receive : ∀ v, after v → reply v)
    (layer : Layer Key Value) (bounded : layer.Bounded request reply) :
    (layer.recode keys values).Bounded before after := by
  induction layer with
  | reject => exact trivial
  | give v => exact write v bounded
  | either _ _ ihLeft ihRight => exact ⟨ihLeft bounded.1, ihRight bounded.2⟩
  | ask q _ ih => exact ⟨read q bounded.1, fun v allowed => ih v (bounded.2 v (receive v allowed))⟩

def readKeys (store : Key → List Value) (layer : Layer Key Value) : List Key :=
  (run store layer.lower).reads.map Prod.fst

theorem readKeys_monotone {first second : Key → List Value} (keeps : ∀ q, first q ⊆ second q)
    (layer : Layer Key Value) : layer.readKeys first ⊆ layer.readKeys second := by
  induction layer with
  | reject | give _ => intro _ never; cases never
  | either _ _ ihFirst ihSecond =>
    intro q present
    simp only [readKeys, lower, run_bind, run_map, List.map_append, List.mem_append] at present ⊢
    exact present.elim (fun seen => .inl (ihFirst seen)) (fun seen => .inr (ihSecond seen))
  | ask key next ih =>
    intro q present
    simp only [readKeys, lower, ReadOnlyQuery.run, run_flatTraverse_reads, List.map_cons, List.map_flatMap,
      List.mem_cons, List.mem_flatMap] at present ⊢
    rcases present with rfl | ⟨answer, used, seen⟩
    · exact .inl rfl
    · exact .inr ⟨answer, keeps _ used, ih answer seen⟩

end Layer

variable (body : Key → Layer Key Value)

theorem footprint_step (depth : Nat) (root reached : Key) :
    reached ∈ footprint body (depth + 1) root ↔
      reached = root ∨ ∃ next ∈ (body root).readKeys (evaluate body depth), reached ∈ footprint body depth next := by
  simp only [footprint, List.mem_cons, List.mem_flatMap, Layer.readKeys, List.mem_map]
  constructor
  · rintro (rfl | ⟨seen, visited, reached⟩)
    · exact .inl rfl
    · exact .inr ⟨seen.1, ⟨seen, visited, rfl⟩, reached⟩
  · rintro (rfl | ⟨_, ⟨seen, visited, rfl⟩, reached⟩)
    · exact .inl rfl
    · exact .inr ⟨seen, visited, reached⟩

theorem footprint_grows (depth : Nat) (root : Key) : footprint body depth root ⊆ footprint body (depth + 1) root := by
  induction depth generalizing root with
  | zero =>
    intro reached seen
    obtain rfl := List.mem_singleton.mp seen
    exact mem_footprint body _ _
  | succ depth ih =>
    intro reached seen
    rcases (footprint_step body depth root reached).mp seen with rfl | ⟨next, visited, below⟩
    · exact mem_footprint body _ _
    · have keeps (k : Key) : evaluate body depth k ⊆ evaluate body (depth + 1) k :=
        fun _ present => evaluate_grows body depth k present
      exact (footprint_step body (depth + 1) root reached).mpr
        (.inr ⟨next, (body root).readKeys_monotone keeps visited, ih next below⟩)

theorem footprint_monotone {n m : Nat} (enough : n ≤ m) (root : Key) : footprint body n root ⊆ footprint body m root := by
  obtain ⟨extra, rfl⟩ := Nat.exists_eq_add_of_le enough
  clear enough
  induction extra with
  | zero => exact fun _ present => present
  | succ extra ih => exact fun _ present => footprint_grows body (n + extra) root (ih present)

theorem footprint_reaches_read {path depth : Nat} {root seat requested : Key}
    (reached : seat ∈ footprint body path root)
    (consulted : requested ∈ (body seat).readKeys (evaluate body depth)) :
    requested ∈ footprint body (path + depth + 1) root := by
  induction path generalizing root with
  | zero =>
    obtain rfl := List.mem_singleton.mp reached
    simpa only [Nat.zero_add] using
      (footprint_step body depth seat requested).mpr (.inr ⟨requested, consulted, mem_footprint ..⟩)
  | succ path ih =>
    rcases (footprint_step body path root seat).mp reached with rfl | ⟨next, visited, retained⟩
    · exact footprint_monotone body (by omega) seat
        ((footprint_step body depth seat requested).mpr (.inr ⟨requested, consulted, mem_footprint ..⟩))
    · have keeps (q : Key) : evaluate body path q ⊆ evaluate body (path + depth + 1) q :=
        fun _ present => evaluate_monotone body (by omega) q present
      rw [show path.succ + depth + 1 = (path + depth + 1) + 1 by omega]
      exact (footprint_step body (path + depth + 1) root requested).mpr
        (.inr ⟨next, (body root).readKeys_monotone keeps visited, ih retained⟩)

theorem footprint_bound (keys : List Key) (values : List Value)
    (branches : ∀ key ∈ keys, (body key).Bounded (· ∈ keys) (· ∈ values)) :
    ∀ depth root, root ∈ keys → footprint body depth root ⊆ keys := by
  intro depth
  induction depth with
  | zero =>
    intro root found q present
    obtain rfl := List.mem_singleton.mp present
    exact found
  | succ depth ih =>
    intro root found q present
    rcases (footprint_step body depth root q).mp present with rfl | ⟨next, read, later⟩
    · exact found
    · obtain ⟨stored, used, rfl⟩ := List.mem_map.mp read
      have reply : ∀ k ∈ keys, ∀ answer ∈ evaluate body depth k, answer ∈ values :=
        evaluate_bound body (· ∈ keys) (· ∈ values) branches depth
      exact ih _ ((body root).read_bound _ reply (branches root found) _ used) later

variable [DecidableEq Key] [DecidableEq Value]

theorem closed_same_keys (keys others : List Key) (same : ∀ k, k ∈ keys ↔ k ∈ others) (depth : Nat) :
    closed body keys depth = true ↔ closed body others depth = true := by
  have identical : fetch (sample body keys depth) = fetch (sample body others depth) := by
    funext key
    by_cases present : key ∈ keys
    · rw [fetch_sample body keys depth key present, fetch_sample body others depth key ((same key).mp present)]
    · rw [fetch_sample_absent body keys depth key present,
        fetch_sample_absent body others depth key (fun found => present ((same key).mpr found))]
  simp only [closed, identical, List.all_eq_true, Bool.and_eq_true, List.contains_iff_mem, same]

/-- The implementation samples just the footprint. A finite inventory is
used to prove a sufficient allowance, not passed to the implementation. -/
theorem footprint_closed_eventually (keys : List Key) (values : List Value)
    (branches : ∀ key ∈ keys, (body key).Bounded (· ∈ keys) (· ∈ values)) (root : Key) (entered : root ∈ keys) :
    ∃ bound, ∀ depth, bound ≤ depth → closed body (footprint body depth root).eraseDups depth = true := by
  have grows (q : Key) {n m : Nat} (enough : n ≤ m) (present : q ∈ footprint body n root) : q ∈ footprint body m root :=
    footprint_monotone body enough root present
  obtain ⟨first, allSeen⟩ := list_threshold keys (fun q depth => q ∈ footprint body depth root) grows
  let reached := footprint body first root
  have scope : reached ⊆ keys := footprint_bound body keys values branches first root entered
  have reads (depth : Nat) (q : Key) (used : q ∈ reached) (read : Key × List Value)
      (visited : read ∈ (run (fetch (sample body reached depth)) (body q).lower).reads) : read.1 ∈ reached := by
    have keeps (k : Key) : fetch (sample body reached depth) k ⊆ evaluate body depth k :=
      fun _ member => sample_only_witnessed body reached depth k member
    have next := (body q).readKeys_monotone keeps (List.mem_map_of_mem (f := Prod.fst) visited)
    have listed := footprint_reaches_read body used next
    exact allSeen _ (footprint_bound body keys values branches _ root entered listed) ⟨_, listed⟩
  obtain ⟨needed, done⟩ := closed_eventually body reached values reads
    (fun depth key listed => evaluate_bound body (· ∈ keys) (· ∈ values) branches depth key (scope listed))
  refine ⟨max first needed, fun depth enough => ?_⟩
  have carried : ∀ k, k ∈ reached ↔ k ∈ (footprint body depth root).eraseDups := by
    intro k
    rw [List.mem_eraseDups]
    exact ⟨grows k (Nat.le_trans (Nat.le_max_left ..) enough),
      fun now => allSeen k (footprint_bound body keys values branches depth root entered now) ⟨depth, now⟩⟩
  exact (closed_same_keys body _ _ carried depth).mp (done depth (Nat.le_trans (Nat.le_max_right ..) enough))

/-- The finite enumerations are proof bounds. Only seats discovered by
the evaluator are sampled, and replies outside the invariant are not
assumed possible when checking the branches. -/
theorem footprint_closed_of_inventory {request : Key → Prop} {answer : Value → Prop}
    (keys : List Key) (values : List Value)
    (keyBound : ∀ q, request q → q ∈ keys) (valueBound : ∀ v, answer v → v ∈ values)
    (branches : ∀ q, request q → (body q).Bounded request answer) (root : Key) (entered : request root) :
    ∃ bound, ∀ depth, bound ≤ depth → closed body (footprint body depth root).eraseDups depth = true := by
  classical
  let requests := keys.filter (fun q => decide (request q))
  let replies := values.filter (fun v => decide (answer v))
  have requests_iff (q : Key) : q ∈ requests ↔ request q := by
    simp only [requests, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨keyBound q h, h⟩⟩
  have replies_iff (v : Value) : v ∈ replies ↔ answer v := by
    simp only [replies, List.mem_filter, decide_eq_true_eq]
    exact ⟨And.right, fun h => ⟨valueBound v h, h⟩⟩
  apply footprint_closed_eventually body requests replies _ root ((requests_iff root).mpr entered)
  simp only [requests_iff, replies_iff]
  exact branches

end Mettapedia.Machines.ReadOnlyAlternatives
