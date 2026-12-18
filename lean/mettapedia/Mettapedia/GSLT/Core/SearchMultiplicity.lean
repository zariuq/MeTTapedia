module

public import Mettapedia.GSLT.Core.InferenceControl
public import Mathlib.Data.Multiset.Bind

/-!
# Multiplicity in open search

Each state determines one finite list of successors and an optional answer.
Expansion order and controller state are unrestricted. Compare an actual
run with the finite depth approximations of the branching system. A test
asks for a finite submultiset, not for frontier closure or order.

The scheduler need not identify individual copies to preserve counts.
After every cut, it must eventually serve at least the pending multiplicity
of each state. This condition is exact for observing all state counts;
a particular answer projection may require less.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Core.SearchMultiplicity

open InferenceControl
open BranchingTemporal (BranchingSystem optionBag eventBag Scheduler)

variable {X Y M : Type*}

theorem bind_mono {l r : Multiset X} (h : l ≤ r) (f : X → Multiset Y) :
    l.bind f ≤ r.bind f := by
  obtain ⟨t,rfl⟩ := exists_add_of_le h
  rw [Multiset.add_bind]
  exact le_self_add

variable (B : BranchingSystem X Y)

def children (x : X) : Multiset X := B.successors x

def answers (x : X) := optionBag (B.emit x)

/-- One depth iteration of the equation for the multiset of all visits. -/
def generated (roots : List X) (v : Multiset X) : Multiset X :=
  (roots : Multiset X) + v.bind (children B)

theorem generated_mono (roots : List X) :
    Monotone (generated B roots) :=
  fun _ _ h => add_le_add_right (bind_mono h _) _

def levels (roots : List X) : ℕ → Multiset X
  | 0 => 0
  | n+1 => generated B roots (levels roots n)

variable (C : Controller X Y M) (roots : List X)

def cut (n : ℕ) := Snapshot.run B C n (Snapshot.initial C roots)

def waiting (n : ℕ) : Multiset X := (cut B C roots n).search.frontier

def served : ℕ → Multiset X
  | 0 => 0
  | n+1 => served n + optionBag (Snapshot.selected C (cut B C roots n))

def issued (n : ℕ) := eventBag (cut B C roots n).search.events

theorem one_tick (s : Snapshot X Y M) :
    let a := optionBag (Snapshot.selected C s)
    let t := Snapshot.tick B C s
    (a + (t.search.frontier : Multiset X) =
      (s.search.frontier : Multiset X) + a.bind (children B)) ∧
    eventBag t.search.events = eventBag s.search.events + a.bind (answers B) := by
  let q := C.scheduler s.memory
  have he : (q.reorder s.search.frontier : Multiset X) = s.search.frontier :=
    Quot.sound (q.reorder_complete _)
  have hevent (x : X) :
      eventBag (BranchingTemporal.eventFor x (B.emit x)) = answers B x := by
    unfold answers
    cases B.emit x <;> rfl
  change (optionBag (q.reorder s.search.frontier).head? +
      ((BranchingTemporal.tick B q s.search).frontier : Multiset X) = _) ∧
    eventBag (BranchingTemporal.tick B q s.search).events = _
  unfold BranchingTemporal.tick
  change (_ = _ + (optionBag (q.reorder s.search.frontier).head?).bind (children B)) ∧
    _ = _ + (optionBag (q.reorder s.search.frontier).head?).bind (answers B)
  cases ord : q.reorder s.search.frontier with
  | nil => simp [optionBag]
  | cons x tail =>
    rw [ord] at he
    have hi : (q.integrate tail (B.successors x) : Multiset X) =
        (tail ++ B.successors x : List X) := Quot.sound (q.integrate_complete ..)
    simp only [List.head?_cons,optionBag,Multiset.singleton_bind,hi,
      BranchingTemporal.eventBag_append,hevent]
    rw [← he]
    exact ⟨rfl, trivial⟩

theorem balance (n : ℕ) :
    served B C roots n + waiting B C roots n = generated B roots (served B C roots n) ∧
    issued B C roots n = (served B C roots n).bind (answers B) := by
  induction n with
  | zero => simp [served,waiting,cut,generated,issued,Snapshot.run,Snapshot.initial,
                  BranchingTemporal.initial,eventBag]
  | succ n ih =>
    obtain ⟨debt,out⟩ := one_tick B C (cut B C roots n)
    have e : cut B C roots (n+1) = Snapshot.tick B C (cut B C roots n) := rfl
    simp only [served,generated,Multiset.add_bind]
    refine ⟨?_,?_⟩
    · rw [add_assoc,waiting,e,debt,← add_assoc,← add_assoc]
      exact congrArg (· + _) ih.1
    · rw [issued,e,out,← ih.2]
      rfl

theorem served_mono : Monotone (served B C roots) :=
  monotone_nat_of_le_succ fun i => by rw [served]; exact le_self_add

theorem levels_mono : Monotone (levels B roots) := by
  apply monotone_nat_of_le_succ
  intro i
  induction i with
  | zero => exact Multiset.zero_le _
  | succ i ih => exact generated_mono B roots ih

theorem within_cut (n : ℕ) :
    served B C roots (n+1) ≤ generated B roots (served B C roots n) := by
  rw [← (balance B C roots n).1,served]
  apply add_le_add_right
  change optionBag ((C.scheduler (cut B C roots n).memory).reorder
    (cut B C roots n).search.frontier).head? ≤ _
  let q := C.scheduler (cut B C roots n).memory
  have perm : (q.reorder (cut B C roots n).search.frontier : Multiset X) =
      waiting B C roots n := Quot.sound (q.reorder_complete _)
  rw [← perm]
  change optionBag (q.reorder _).head? ≤ _
  cases q.reorder (cut B C roots n).search.frontier with
  | nil => exact le_rfl
  | cons x xs =>
    change ({x} : Multiset X) ≤ x ::ₘ (xs : Multiset X)
    simp

theorem sound (n : ℕ) : served B C roots n ≤ levels B roots n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (within_cut B C roots n).trans (generated_mono B roots ih)

/-- No ordering of equal copies is required. At some later cut, the
extra service covers the entire old frontier, with multiplicity. -/
def clears :=
  ∀ n, ∃ t, n ≤ t ∧ served B C roots n + waiting B C roots n ≤ served B C roots t

theorem clears_iff :
    clears B C roots ↔ ∀ d, ∃ n, levels B roots d ≤ served B C roots n := by
  constructor
  · intro h d
    induction d with
    | zero => exact ⟨0,le_rfl⟩
    | succ d ih =>
      obtain ⟨n,nd⟩ := ih
      obtain ⟨t,_,ok⟩ := h n
      rw [(balance B C roots n).1] at ok
      exact ⟨t,(generated_mono B roots nd).trans ok⟩
  intro enough n
  obtain ⟨t,ht⟩ := enough (n+1)
  rw [(balance B C roots n).1]
  exact ⟨max n t,le_max_left ..,
    ((generated_mono B roots (sound B C roots n)).trans ht).trans
      (served_mono B C roots (le_max_right ..))⟩

/-- All finite positive bag observations on a sequence of prefixes.
This does not assert that a bound is the last one attained. -/
def observations {A : Type*} (seq : ℕ → Multiset A) : Set (Multiset A) :=
  {p | ∃ n, p ≤ seq n}

theorem exact_visits :
    observations (served B C roots) = observations (levels B roots) ↔ clears B C roots := by
  constructor
  · intro e
    apply (clears_iff ..).mpr
    intro d
    have mem : levels B roots d ∈ observations (levels B roots) := ⟨d,le_rfl⟩
    rw [← e] at mem
    exact mem
  intro h
  exact Set.ext fun _ =>
    ⟨fun ⟨n,le⟩ => ⟨n,le.trans (sound B C roots n)⟩, fun ⟨d,le⟩ => by
      obtain ⟨n,enough⟩ := (clears_iff ..).mp h d
      exact ⟨n,le.trans enough⟩⟩

def meaning := observations fun d => (levels B roots d).bind (answers B)

theorem output_sound : observations (issued B C roots) ⊆ meaning B roots := by
  rintro p ⟨n,ok⟩
  rw [(balance B C roots n).2] at ok
  exact ⟨n,ok.trans (bind_mono (sound B C roots n) _)⟩

theorem output_exact (h : clears B C roots) :
    observations (issued B C roots) = meaning B roots := by
  refine Set.Subset.antisymm (output_sound ..) ?_
  rintro p ⟨d,ok⟩
  obtain ⟨n,enough⟩ := (clears_iff ..).mp h d
  refine ⟨n,?_⟩
  rw [(balance B C roots n).2]
  exact ok.trans (bind_mono enough _)

theorem fifo_prefix (n k : ℕ)
    (bound : k ≤ (cut B (Controller.fixed Scheduler.breadthFirst) roots n).search.frontier.length) :
    let F : Controller X Y Unit := Controller.fixed Scheduler.breadthFirst
    served B F roots (n+k) =
      served B F roots n + ((cut B F roots n).search.frontier.take k : Multiset X) := by
  let F : Controller X Y Unit := Controller.fixed Scheduler.breadthFirst
  change served B F roots (n+k) = _
  induction k with
  | zero => simp [F]
  | succ k ih =>
    have inside : k < (cut B F roots n).search.frontier.length := bound
    have order : Snapshot.selected F (cut B F roots (n+k)) =
        some (cut B F roots n).search.frontier[k] := by
      unfold cut
      rw [Snapshot.run_add]
      exact Snapshot.fifo_serves_admitted_position B _ k inside
    rw [Nat.add_succ,served,ih (le_of_lt inside),order]
    rw [List.take_succ_eq_append_getElem inside,add_assoc]
    rfl

theorem fifo_clears : clears B (Controller.fixed Scheduler.breadthFirst) roots := by
  intro n
  let k := (cut B (Controller.fixed Scheduler.breadthFirst) roots n).search.frontier.length
  refine ⟨n+k,Nat.le_add_right ..,?_⟩
  rw [fifo_prefix B roots n k le_rfl]
  simp [k,waiting]

theorem same_as_fifo (h : clears B C roots) :
    observations (issued B C roots) =
      observations (issued B (Controller.fixed Scheduler.breadthFirst) roots) :=
  (output_exact B C roots h).trans (output_exact B _ roots (fifo_clears B roots)).symm

/-- Breadth first hits exactly the whole depth approximation at its
cardinality, whether the frontier then closes or stays open. -/
theorem fifo_levels (d : ℕ) :
    served B (Controller.fixed Scheduler.breadthFirst) roots (levels B roots d).card =
      levels B roots d := by
  induction d with
  | zero => rfl
  | succ d ih =>
    let F : Controller X Y Unit := Controller.fixed Scheduler.breadthFirst
    let n := (levels B roots d).card
    have e : levels B roots (d+1) = served B F roots n + waiting B F roots n := by
      rw [(balance B F roots n).1,levels,← ih]
    have len : (levels B roots (d+1)).card =
        n + (cut B F roots n).search.frontier.length := by
      rw [e,Multiset.card_add]
      have h : (served B F roots n).card = n := congrArg Multiset.card ih
      rw [h]
      rfl
    rw [len,fifo_prefix B roots n _ le_rfl]
    simpa [waiting] using e.symm

namespace Controls

/-- Two identical terminal requests with an infinite branch between them.
The branch may itself emit a copy of the terminal answer. -/
def system (extra : Bool) : BranchingSystem Bool Unit where
  emit x := if !x || extra then some () else none
  successors x := if x then [true] else []

def jobs := [false,true,false]

abbrev dfs : Controller Bool Unit Unit := Controller.fixed Scheduler.depthFirst

theorem label_fair (e : Bool) : Snapshot.FairFrom (system e) dfs jobs := by
  intro x _
  cases x
  · exact ⟨0,rfl⟩
  · exact ⟨1,rfl⟩

theorem stuck (e : Bool) (n : ℕ) :
    (cut (system e) dfs jobs (n+1)).search.frontier = [true,false] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (BranchingTemporal.tick (system e) Scheduler.depthFirst
      (cut (system e) dfs jobs (n+1)).search).frontier = _
    rw [BranchingTemporal.tick,ih]
    rfl

theorem selected_tail (e : Bool) (n : ℕ) :
    Snapshot.selected dfs (cut (system e) dfs jobs (n+1)) = some true := by
  change (cut (system e) dfs jobs (n+1)).search.frontier.head? = _
  rw [stuck]
  rfl

theorem visits (e : Bool) (n : ℕ) :
    served (system e) dfs jobs (n+1) =
      ({false} : Multiset Bool) + Multiset.replicate n true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [served,ih,selected_tail,add_assoc,add_comm _ (optionBag _),
        Multiset.replicate_succ]
    rfl

theorem no_service (e : Bool) : ¬ clears (system e) dfs jobs := by
  intro clear
  obtain ⟨n,h⟩ := (clears_iff ..).mp clear 1
  have two := Multiset.count_le_of_le false h
  change Multiset.count false (levels (system e) jobs 1) ≤ _ at two
  have want : Multiset.count false (levels (system e) jobs 1) = 2 := by rfl
  rw [want] at two
  cases n with
  | zero => simp [served] at two
  | succ n => simp [visits,Multiset.count_replicate] at two

theorem loses_copy :
    Snapshot.FairFrom (system false) dfs jobs ∧
      observations (issued (system false) dfs jobs) ≠ meaning (system false) jobs := by
  refine ⟨label_fair _,fun eq => ?_⟩
  have two : ({(),()} : Multiset Unit) ∈ meaning (system false) jobs :=
    ⟨1,le_rfl⟩
  rw [← eq] at two
  obtain ⟨n,h⟩ := two
  rw [(balance ..).2] at h
  have len := Multiset.card_le_card h
  cases n with
  | zero => simp [served] at len
  | succ n =>
    have silent : (Multiset.replicate n true).bind (answers (system false)) = 0 := by
      clear h len
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Multiset.replicate_succ,Multiset.cons_bind,ih,add_zero]
        rfl
    rw [visits,Multiset.add_bind,silent,add_zero] at len
    exact (by decide : ¬ 2 ≤ 1) len

theorem hidden :
    ¬ clears (system true) dfs jobs ∧
      observations (issued (system true) dfs jobs) = meaning (system true) jobs := by
  refine ⟨no_service _,Set.Subset.antisymm (output_sound ..) ?_⟩
  intro p _
  have full : ∀ n, issued (system true) dfs jobs n = Multiset.replicate n () := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [(balance ..).2,served,Multiset.add_bind,← (balance ..).2,ih,
        Multiset.replicate_succ,add_comm]
      cases n with
      | zero => rfl
      | succ n => rw [selected_tail]; rfl
  refine ⟨p.card,?_⟩
  rw [full]
  exact le_of_eq (Multiset.eq_replicate_card.mpr fun _ _ => Subsingleton.elim _ _)

end Controls

end Mettapedia.GSLT.Core.SearchMultiplicity
