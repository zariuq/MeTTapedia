module

public import Mettapedia.Machines.ReadOnlyAlternatives

/-! A finite table can close a recursive read layer even when depth coverage
would keep unfolding its cycles. Sample only witnessed answers, then check
every read stays in the table and every generated answer is already stored.
The closure check certifies absence; repeated empty polls alone do not. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyAlternatives

open ReadOnlyQuery (run)
open Mettapedia.Algorithms.ExhaustiveSearch (Cover)

variable {Key Value : Type*}
variable (body : Key → Layer Key Value)

def footprint : Nat → Key → List Key
  | 0, key => [key]
  | fuel + 1, key =>
    key :: (run (evaluate body fuel) (body key).lower).reads.flatMap (fun read => footprint fuel read.1)

@[simp] theorem mem_footprint (fuel : Nat) (key : Key) : key ∈ footprint body fuel key := by
  cases fuel <;> exact List.mem_cons_self

def sample (keys : List Key) (depth : Nat) : List (Key × List Value) :=
  keys.map fun key => (key, evaluate body depth key)

variable [DecidableEq Key]

def fetch (table : List (Key × List Value)) (key : Key) : List Value := (table.lookup key).getD []

theorem fetch_sample (keys : List Key) (depth : Nat) (key : Key) (present : key ∈ keys) :
    fetch (sample body keys depth) key = evaluate body depth key := by
  induction keys with
  | nil => cases present
  | cons first rest ih =>
    rcases List.mem_cons.mp present with rfl | later
    · simp [fetch, sample]
    · by_cases same : key = first
      · subst first
        simp [fetch, sample]
      · have different : (key == first) = false := by simp [same]
        simp only [fetch, sample, List.map_cons, List.lookup, different]
        exact ih later

variable [DecidableEq Value]

/-- Check a whole finite post-fixed table. Closure requires a seat for an
empty dependency too, rather than treating a missing seat as an empty answer. -/
def closed (keys : List Key) (depth : Nat) : Bool :=
  let table := sample body keys depth
  keys.all fun key =>
    let observed := run (fetch table) (body key).lower
    observed.reads.all (fun read => keys.contains read.1) && observed.answer.all (fetch table key).contains

theorem closed_contains (keys : List Key) (depth : Nat) (steady : closed body keys depth = true) :
    ∀ fuel key, key ∈ keys → ∀ answer, answer ∈ evaluate body fuel key → answer ∈ fetch (sample body keys depth) key := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ impossible; cases impossible
  | succ fuel ih =>
    intro key registered answer present
    let fetched := fetch (sample body keys depth)
    have tested := List.all_eq_true.mp steady key registered
    obtain ⟨slots, accounted⟩ := Bool.and_eq_true_iff.mp tested
    have current : (body key).Yields (fun req reply => reply ∈ evaluate body fuel req) answer :=
      (Layer.mem_lower _ _ _).mp present
    have inside : (body key).Yields (fun req reply => reply ∈ fetched req) answer := by
      refine Layer.yields_at_covered_reads fetched _ _ current ?_
      intro read used value produced
      rw [← ReadOnlyQuery.run_agrees fetched (body key).lower read used]
      have licensed : read.1 ∈ keys := List.contains_iff_mem.mp (List.all_eq_true.mp slots read used)
      exact ih read.1 licensed value produced
    have read : answer ∈ (run fetched (body key).lower).answer := (Layer.mem_lower _ _ _).mpr inside
    exact List.contains_iff_mem.mp (List.all_eq_true.mp accounted answer read)

def certifyClosure {R : Key → Value → Prop}
    (sound : ∀ depth key v, v ∈ evaluate body depth key → R key v)
    (witnessed : ∀ key v, R key v → ∃ depth, v ∈ evaluate body depth key)
    (keys : List Key) (depth : Nat) (key : Key) : Option (Cover (R key)) :=
  if listed : key ∈ keys then
    if ready : closed body keys depth = true then
      some ⟨evaluate body depth key, fun v => ⟨sound depth key v, fun legal => by
        obtain ⟨fuel, found⟩ := witnessed key v legal
        rw [← fetch_sample body keys depth key listed]
        exact closed_contains body keys depth ready fuel key listed v found⟩⟩
    else none
  else none

end Mettapedia.Machines.ReadOnlyAlternatives
