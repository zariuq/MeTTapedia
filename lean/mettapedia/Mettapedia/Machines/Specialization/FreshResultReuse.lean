module

public import Mettapedia.Machines.ReadOnlyQuery
public import Mettapedia.Machines.Specialization.Validity
public import Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame

/-!
# Replaying local result templates across calls

A fixed pure query produces a complete ordered batch of templates for a
closed input. Every variable of the batch is local to the firing. The
consumer can observe sharing both within a result and across the batch.
Separate firings must use disjoint scopes. Reuse transports templates,
never bindings of an earlier consumer.

This contract requires a translation to a read-only query that covers
all dependencies. An effectful source, an incomplete result or a free
variable belonging to a caller needs other evidence. Input equality
alone cannot authorize this transformation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Machines.Specialization.FreshResultReuse

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra (Subst subst empty vars)
open Mettapedia.Languages.MeTTa.PeTTa.LibTransformStep (rename tag withLocal)
open Mettapedia.Languages.MeTTa.PeTTa.ActivationReadsThroughFrame
  (readThrough readThrough_eq_rename readThrough_withLocal_other locals_disjoint)
open Mettapedia.GSLT.Dynamics.CacheCoherence (Notifies execute)
open ReadOnlyQuery (Program Observation run checkReads checkReads_iff run_eq_of_agrees)

variable {K V Input Answer : Type}

/-- The implementation stores the observation. The source world and input
are explicit here to state how the entry was constructed. -/
def replay (saved : Observation K V (List Atom)) (ρ : Subst) (n : Nat) :=
  saved.answer.map (readThrough ρ n)

/-- An independent run materializes each renamed template before applying
the consumer environment. -/
def ordinary (code : Input → Program K V (List Atom)) (world : K → V)
    (input : Input) (ρ : Subst) (n : Nat) :=
  ((run world (code input)).answer.map (rename n)).map (subst ρ)

theorem materialize (templates : List Atom) (ρ : Subst) (n : Nat) :
    templates.map (readThrough ρ n) = (templates.map (rename n)).map (subst ρ) := by
  rw [List.map_map]
  apply List.map_congr_left
  intro t _
  exact readThrough_eq_rename ρ n t

theorem replay_current (code : Input → Program K V (List Atom)) (old now : K → V)
    (input : Input) (ρ : Subst) (n : Nat)
    (valid : ReadOnlyQuery.Agrees now (run old (code input)).reads) :
    replay (run old (code input)) ρ n = ordinary code now input ρ n := by
  unfold ordinary replay
  rw [run_eq_of_agrees old now _ valid]
  exact materialize ..

/-- A version history is enough to reuse a completed observation. There
is no requirement that unrelated parts of the world stayed the same. -/
theorem reuse_after_edits {World Edit : Type}
    {publish : World → Edit → World} {inv : World → Prop}
    {clock : World → K → Nat} {read : World → K → V}
    (law : Notifies publish inv clock read) {origin : World} (start : inv origin)
    (changes : List Edit) (code : Input → Program K V (List Atom))
    (input : Input) (ρ : Subst) (n : Nat)
    (kept : ∀ r ∈ (run (read origin) (code input)).reads,
      clock (execute publish origin changes) r.1 = clock origin r.1)
    (consumer : List Atom → Answer) :
    consumer (replay (run (read origin) (code input)) ρ n) =
      consumer (ordinary code (read (execute publish origin changes)) input ρ n) := by
  apply congrArg consumer
  apply replay_current
  intro r hr
  exact (law.observe_execute_of_counter_eq start changes r.1 (kept r hr)).trans
    (ReadOnlyQuery.run_agrees (read origin) (code input) r hr)

def lookup [DecidableEq Input] [DecidableEq V]
    (code : Input → Program K V (List Atom)) (now : K → V) (key : Input)
    (saved : Observation K V (List Atom)) (input : Input) (ρ : Subst) (n : Nat) :=
  if key = input ∧ checkReads now saved.reads then replay saved ρ n
  else ordinary code now input ρ n

theorem lookup_exact [DecidableEq Input] [DecidableEq V]
    (code : Input → Program K V (List Atom)) (old now : K → V)
    (key input : Input) (ρ : Subst) (n : Nat) :
    lookup code now key (run old (code key)) input ρ n =
      ordinary code now input ρ n := by
  unfold lookup
  split
  · rename_i h
    obtain ⟨rfl, agrees⟩ := h
    exact replay_current _ _ _ _ _ _ ((checkReads_iff ..).mp agrees)
  · rfl

/-- Binding a variable from one invocation cannot capture a variable
in a subsequent invocation of the very same saved templates. -/
theorem independent (saved : Observation K V (List Atom)) (ρ σ : Subst)
    {n m : Nat} (different : m ≠ n) :
    replay saved (withLocal ρ n σ) m = replay saved ρ m := by
  unfold replay
  exact List.map_congr_left fun a _ => readThrough_withLocal_other ρ σ different a

theorem disjoint {n m : Nat} (different : n ≠ m)
    (first later : List Atom) {a b : Atom} (ha : a ∈ first.map (rename n))
    (hb : b ∈ later.map (rename m)) {v : String} (left : v ∈ vars a) :
    v ∉ vars b := by
  obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
  exact locals_disjoint different x y left

def batch : Observation Nat Bool (List Atom) :=
  ⟨[.expression [.var "a", .var "a"], .var "a"], []⟩

theorem within_firing :
    replay batch empty 0 =
      [.expression [.var (tag 0 "a"), .var (tag 0 "a")], .var (tag 0 "a")] := by rfl

theorem reusing_the_old_firing_is_wrong :
    let bind : Subst := fun _ => some (.symbol "accepted")
    replay batch (withLocal empty 0 bind) 0 ≠ replay batch (withLocal empty 0 bind) 1 := by
  intro bind
  rw [independent batch empty bind (by decide : 1 ≠ 0)]
  intro h
  cases h

def program (key : Nat) : Program Nat Bool (List Atom) :=
  .read key (fun b => .pure (if b then [.var "a", .var "a"] else []))

theorem negative_read_changes_the_batch :
    let old := fun _ : Nat => false
    let now := fun n : Nat => n == 7
    replay (run old (program 7)) empty 0 ≠ ordinary program now 7 empty 0 := by
  intro old now h
  cases h

/-! ## Stopping before an effect

The read-only prefix may choose a different exit on each path. The exit
tag names a continuation and the batch supplies its local operands. The
continuation runs in the current world, observes remaining source credit
and may publish effects. Its own output is never part of a saved entry.
Here a read costs one source transition. A short allowance suspends with
the actual pending program, before the next read.
-/

variable {Exit : Type}

abbrev Segment (K V Exit : Type) := Program K V (Exit × List Atom)

def drive (world : K → V) (ρ : Subst) (n : Nat)
    (pause : Segment K V Exit → Answer) (enter : Exit → List Atom → Nat → Answer) :
    Segment K V Exit → Nat → Answer
  | .pure (tag, ts), fuel => enter tag ((ts.map (rename n)).map (subst ρ)) fuel
  | .read k next, 0 => pause (.read k next)
  | .read k next, fuel + 1 => drive world ρ n pause enter (next (world k)) fuel

theorem drive_enough (world : K → V) (ρ : Subst) (n : Nat)
    (pause : Segment K V Exit → Answer) (enter : Exit → List Atom → Nat → Answer)
    (p : Segment K V Exit) (fuel : Nat) (enough : (run world p).reads.length ≤ fuel) :
    drive world ρ n pause enter p fuel =
      enter (run world p).answer.1 ((run world p).answer.2.map (readThrough ρ n))
        (fuel - (run world p).reads.length) := by
  induction p generalizing fuel with
  | pure pair =>
    obtain ⟨exit, ts⟩ := pair
    simp [drive, run, materialize]
  | read k next ih =>
    cases fuel with
    | zero => simp [run] at enough
    | succ m =>
      simp only [run, List.length_cons, Nat.succ_le_succ_iff] at enough
      simpa only [drive, run, List.length_cons, Nat.succ_sub_succ_eq_sub] using
        ih (world k) m enough

/-- Validate before entry. The entry contains the selected exit and
templates, so a hit does not have to drive the prefix again. -/
def dispatch [DecidableEq Input] [DecidableEq V]
    (code : Input → Segment K V Exit) (now : K → V)
    (key : Input) (saved : Observation K V (Exit × List Atom))
    (input : Input) (ρ : Subst) (n : Nat) (fuel : Nat)
    (pause : Segment K V Exit → Answer) (enter : Exit → List Atom → Nat → Answer) :=
  if key = input ∧ saved.reads.length ≤ fuel ∧ checkReads now saved.reads then
    enter saved.answer.1 (saved.answer.2.map (readThrough ρ n)) (fuel - saved.reads.length)
  else drive now ρ n pause enter (code input) fuel

theorem dispatch_exact [DecidableEq Input] [DecidableEq V]
    (code : Input → Segment K V Exit) (old now : K → V)
    (key input : Input) (ρ : Subst) (n fuel : Nat)
    (pause : Segment K V Exit → Answer) (enter : Exit → List Atom → Nat → Answer) :
    dispatch code now key (run old (code key)) input ρ n fuel pause enter =
      drive now ρ n pause enter (code input) fuel := by
  unfold dispatch
  split
  · rename_i h
    obtain ⟨rfl, enough, valid⟩ := h
    have same := run_eq_of_agrees old now (code key) ((checkReads_iff ..).mp valid)
    rw [drive_enough now ρ n pause enter _ _ (by rwa [same]), same]
  · rfl

/-- A false guard exits without a write. A true guard reads the payload
before reaching a writer. -/
def guarded (k : Nat) : Segment Nat Bool Bool :=
  .read k fun go =>
    if go then .read (k + 1) fun x => .pure (true, [if x then .symbol "A" else .symbol "B"])
    else .pure (false, [])

def publish (write : Bool) (ts : List Atom) (credit : Nat) (history : List Atom) :=
  (if write then history ++ ts else history, credit)

theorem write_each_time :
    let world := fun _ : Nat => true
    let invoke := dispatch guarded world 0 (run world (guarded 0)) 0 empty 0 3
      (fun _ h => (h, 0)) publish
    invoke (invoke []).1 = ([.symbol "A", .symbol "A"], 1) := by decide

theorem insufficient_credit :
    let world := fun _ : Nat => true
    dispatch guarded world 0 (run world (guarded 0)) 0 empty 0 1
      (fun stuck => (run (fun _ => false) stuck).answer.2) (fun _ ts _ => ts)
      = [.symbol "B"] := by decide

end Mettapedia.Machines.Specialization.FreshResultReuse
