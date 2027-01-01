module

public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch
public import Mettapedia.GSLT.Control.ApproximatingSearch

/-!
# Finding an answer before the whole graph is covered

There are two independent allowances. The row reader may need more work
to reach a particular outgoing edge. The queue may need more visits to
reach a particular row. Increasing both in lockstep can keep moving a
desired row to the back of a longer queue.

A fair reference schedule retains every smaller allowance. A pass at
a fixed allowance can be resumed with one more visit by `run_add`.
We use the existing approximation theorem to get a finite depth and a
single allowance covering a witness. FIFO then reaches its last state,
even if the rest of the graph is infinite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Search

open Relation Control.FairOccurrenceEnumeration
universe u

variable {X : Type u} [DecidableEq X] {start x : X} {s : Search X}
    {read : X → Row X} {step : X → X → Prop}

/-- The order on the queue is FIFO. A particular queued state needs
one visit plus the length of the list in front of it. -/
theorem turn (read : X → Row X) (before after : List X)
    (position : s.queue = before ++ x :: after) :
    (x,read x) ∈ (run read (before.length+1) s).rows := by
  induction before generalizing s after with
  | nil => simp [run,visit,position]
  | cons y ys ih =>
    rw [List.length_cons,run]
    let fresh := (read y).targets.dedup.filter fun z => decide (z ∉ s.found)
    apply ih (after ++ fresh)
    simp [visit,position,fresh]

theorem retained (read : X → Row X) {p : X × Row X} {k n : Nat}
    (seen : p ∈ (run read k s).rows) (le : k ≤ n) : p ∈ (run read n s).rows := by
  induction le with
  | refl => exact seen
  | @step n _ ih =>
    rw [run_add read n 1 s]
    cases eq : (run read n s).queue <;> simp [run,visit,eq,ih]

private theorem supplied (read : X → Row X) (n : Nat) (s : Search X)
    (old : ∀ p ∈ s.rows, p.2 = read p.1) :
    ∀ p ∈ (run read n s).rows, p.2 = read p.1 := by
  induction n generalizing s with
  | zero => exact old
  | succ n ih =>
    rw [run]
    apply ih
    cases eq : s.queue with
    | nil => simpa [visit,eq] using old
    | cons x rest =>
      simp only [visit,eq,List.forall_mem_cons]
      exact ⟨trivial,old⟩

/-- A finished pass certifies its own reader at every discovered state. -/
theorem covered {n : Nat} (done : (run read n (beginAt start)).finished = true)
    (seen : x ∈ (run read n (beginAt start)).found) : (read x).complete = true := by
  obtain ⟨nil,full⟩ := finished_iff.mp done
  rw [found,nil,List.append_nil] at seen
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
  rw [← supplied read n (beginAt start) (by simp [beginAt]) p hp]
  exact full p hp

/-- Two things can keep a pass from finishing. Its visits
must cover the reachable states, and the reader must settle at those
states. Unreachable inputs may have permanently open rows. The cover
is used only in the proof. -/
theorem Valid.finish_iff_cover (seed : Valid step start s) (empty : s.rows = [])
    (ok : ∀ x, (read x).Valid step x) (n : ℕ) :
    (Search.run read n s).finished = true ↔
      (∃ states : List X, states.length ≤ n ∧ ∀ x, ReflTransGen step start x → x ∈ states) ∧
      ∀ x, ReflTransGen step start x → (read x).complete = true := by
  have v := seed.run ok n
  have here := supplied read n s (by simp [empty])
  constructor
  · intro done
    have includes := fun x => (v.reached done x).mpr
    refine ⟨⟨_,?_,includes⟩,?_⟩
    · rw [found,(finished_iff.mp done).1,List.append_nil,List.length_map]
      simpa [empty] using visit_bound read n s
    · intro x path
      have seen := includes x path
      rw [found,(finished_iff.mp done).1,List.append_nil] at seen
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
      rw [← here p hp]
      exact (finished_iff.mp done).2 p hp
  · rintro ⟨⟨states,small,spans⟩,settles⟩
    refine finished_iff.mpr ⟨seed.drains ok states spans n (by simpa [empty] using small),?_⟩
    intro p recorded
    rw [here p recorded]
    exact settles _ (v.paths _ (visited recorded))

theorem finish_iff_cover (ok : ∀ x, (read x).Valid step x) (n : ℕ) :
    (Search.run read n (beginAt start)).finished = true ↔
      (∃ states : List X, states.length ≤ n ∧ ∀ x, ReflTransGen step start x → x ∈ states) ∧
      ∀ x, ReflTransGen step start x → (read x).complete = true :=
  initial.finish_iff_cover rfl ok n

/-- An informed first queue and a singleton queue finish on the same
visit allowances, even if some reachable inputs have incomplete rows. -/
theorem Valid.finishes_as_fresh (seed : Valid step start s) (empty : s.rows = [])
    (ok : ∀ x, (read x).Valid step x) (n : ℕ) :
    (Search.run read n s).finished = true ↔ (Search.run read n (beginAt start)).finished = true :=
  (seed.finish_iff_cover empty ok n).trans (Search.finish_iff_cover ok n).symm

private theorem rows_iff {n : ℕ} (seed : Valid step start s) (empty : s.rows = [])
    (ok : ∀ x, (read x).Valid step x) (done : (Search.run read n s).finished = true)
    (p : X × Row X) :
    p ∈ (Search.run read n s).rows ↔ ReflTransGen step start p.1 ∧ p.2 = read p.1 := by
  have v := seed.run ok n
  have rows := supplied read n s (by simp [empty])
  refine ⟨fun h => ⟨v.paths _ (visited h),rows _ h⟩,?_⟩
  rintro ⟨path,e⟩
  have hit := (v.reached done p.1).mpr path
  rw [found,(finished_iff.mp done).1,List.append_nil] at hit
  obtain ⟨q,hq,eq⟩ := List.mem_map.mp hit
  have same : q = p := Prod.ext eq (by rw [rows q hq,eq,e])
  exact same ▸ hq

/-- A rescan preserves whole rows including repeated targets. Only
the order in which the sources were visited can differ. -/
theorem Valid.rows_as_fresh {n : ℕ} (seed : Valid step start s) (empty : s.rows = [])
    (ok : ∀ x, (read x).Valid step x) (done : (Search.run read n s).finished = true) :
    (Search.run read n s).rows.Perm (Search.run read n (beginAt start)).rows := by
  have fresh := (seed.finishes_as_fresh empty ok n).mp done
  have once : ∀ {w : Search X}, Valid step start w → w.rows.Nodup :=
    fun v => (List.nodup_append.mp v.unique).1.of_map _
  apply (List.perm_ext_iff_of_nodup (once (seed.run ok n)) (once (initial.run ok n))).mpr
  exact fun p => (rows_iff seed empty ok done p).trans (rows_iff initial rfl ok fresh p).symm

/-- The budget is sharp even if some unrelated input cannot be read. -/
theorem finish_iff_size (ok : ∀ x, (read x).Valid step x)
    (states : List X) (once : states.Nodup)
    (exactly : ∀ x, x ∈ states ↔ ReflTransGen step start x) (n : ℕ) :
    (run read n (beginAt start)).finished = true ↔
      states.length ≤ n ∧ ∀ x ∈ states, (read x).complete = true := by
  rw [finish_iff_cover ok]
  refine and_congr ?_ ?_
  · exact ⟨fun ⟨xs,le,all⟩ =>
      (once.length_le_of_subset (show states ⊆ xs from fun {x} h => all x ((exactly x).mp h))).trans le,
      fun le => ⟨states,le,fun x => (exactly x).mpr⟩⟩
  · simp only [exactly]

/-- A completed pass reveals its own minimal visit allowance. A runtime
does not need to guess it from the number of edges or paths. -/
theorem sharp (ok : ∀ x, (read x).Valid step x) {n : ℕ}
    (done : (run read n (beginAt start)).finished = true) (m : ℕ) :
    (run read m (beginAt start)).finished = true ↔
      (run read n (beginAt start)).found.length ≤ m := by
  have v := initial.run (start := start) ok n
  exact (finish_iff_size ok _ v.unique (v.reached done) m).trans
    (and_iff_left (fun _ seen => covered done seen))

private theorem next_visit {n : Nat}
    (inQueueOrSeen : x ∈ (run read n (beginAt start)).found) :
    ∃ k, (x,read x) ∈ (run read k (beginAt start)).rows := by
  rcases List.mem_append.mp inQueueOrSeen with seen | waiting
  · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp seen
    have same := supplied read n (beginAt start) (by simp [beginAt]) p hp
    exact ⟨n,by rw [← same]; exact hp⟩
  · obtain ⟨before,after,pos⟩ := List.append_of_mem waiting
    exact ⟨n+(before.length+1),by rw [run_add]; exact turn _ before after pos⟩

theorem at_depth {d : Nat} (ok : ∀ y, (read y).Valid step y)
    (h : AtDepth (fun y z => z ∈ (read y).targets) [start] d x) :
    ∃ k, (x,read x) ∈ (run read k (beginAt start)).rows := by
  induction h with
  | root h =>
    obtain rfl := List.mem_singleton.mp h
    exact next_visit (n := 0) (initial (step := step)).root
  | @advance d y z _ edge ih =>
    obtain ⟨n,hr⟩ := ih
    exact next_visit ((initial.run ok n).recorded (y,read y) hr z edge)

variable {rows : Nat → X → Row X}

/-- A pass is indexed by the fixed allowance of its local reader.
The union is by state, with no counting of proofs across allowances. -/
def reports (rows : Nat → X → Row X) (start : X) (n : Nat) : List X :=
  ((List.range (n+1)).flatMap fun b =>
    (run (rows b) n (beginAt start)).forms).dedup

/-- Only the terminal row has to become complete. The other rows along
a path need only reveal their particular edge eventually. -/
theorem reports_exact (ok : ∀ b y, (rows b y).Valid step y)
    (more : ∀ y, Enumerates (fun b => (rows b y).targets) (step y))
    (endings : ∀ y, (¬∃ z, step y z) → ∃ k, ∀ b ≥ k, (rows b y).complete = true)
    (start : X) :
    Enumerates (reports rows start)
      (fun y => ReflTransGen step start y ∧ ¬∃ z, step y z) := by
  constructor
  · intro n y hit
    obtain ⟨b,_,h⟩ := List.mem_flatMap.mp (List.mem_dedup.mp hit)
    exact (initial.run (ok b) n).form h
  · rintro y ⟨path,normal⟩
    let edges := fun b x => (rows b x).targets
    obtain ⟨a,found⟩ := (endpoints_enumerate (next := edges) more start).complete y path
    obtain ⟨c,closed⟩ := endings y normal
    let b := max a c
    have full := closed b (le_max_right _ _)
    have empty : (rows b y).targets = [] := by
      exact List.eq_nil_iff_forall_not_mem.mpr fun z e => normal ⟨z,(ok b y).sound z e⟩
    obtain ⟨d,_,inLayer⟩ := List.mem_flatMap.mp (found b (le_max_left _ _))
    have atD := (mem_layer_iff (step := fun x z => z ∈ (rows b x).targets)
      (edges b) (fun _ _ => Iff.rfl) [start] d y).mp inLayer
    obtain ⟨k,seen⟩ := at_depth (ok b) atD
    refine ⟨max b k,?_⟩
    intro n budget
    exact List.mem_dedup.mpr (List.mem_flatMap.mpr ⟨b,List.mem_range.mpr (by omega),
      mem_forms.mpr ⟨rows b y,retained _ seen (by omega),full,empty⟩⟩)

end Mettapedia.GSLT.Compilation.BottomUp.ReferenceSearch.Search
