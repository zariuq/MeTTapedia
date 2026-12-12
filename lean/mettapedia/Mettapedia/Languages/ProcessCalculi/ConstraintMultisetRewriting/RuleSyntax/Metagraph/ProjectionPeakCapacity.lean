module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionCapacityFault

/-! # Peak live occurrences during a private projection move
Minimal write count does not imply minimal transient occupancy. Count
live occurrences, not total bytes or space used by indexes. No observer
may read the intermediate private states when using the two-phase plan. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionPeakCapacity
open ProjectionMoveCost ProjectionMerge ProjectionMergeOptimal
variable {A : Type}

def peak (n : Nat) : List (Op A) → Nat
  | [] => n
  | .remove _ :: es => max n (peak (n-1) es)
  | .add _ :: es => max n (peak (n+1) es)

theorem initial_le (n : Nat) (es : List (Op A)) : n ≤ peak n es := by
  cases es with
  | nil => exact Nat.le_refl _
  | cons e es => cases e <;> exact Nat.le_max_left _ _

theorem endpoints_le [DecidableEq A] {s t : Multiset A} {es : List (Op A)}
    (ok : run s es = some t) : max s.card t.card ≤ peak s.card es := by
  refine max_le (initial_le ..) ?_
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    obtain ⟨mid,change,tail⟩ := Option.bind_eq_some_iff.mp ok
    have later := ih tail
    cases e with
    | add a =>
      cases change
      exact (by simpa using later : t.card ≤ peak (s.card+1) es) |>.trans (Nat.le_max_right ..)
    | remove a =>
      change (if a ∈ s then some (s.erase a) else none) = some mid at change
      split at change
      · cases change
        exact (by simpa [Multiset.card_erase_of_mem ‹_›] using later :
          t.card ≤ peak (s.card-1) es) |>.trans (Nat.le_max_right ..)
      · contradiction

theorem add_peak (n : Nat) (xs : List A) : peak n (xs.map Op.add) = n+xs.length := by
  induction xs generalizing n with
  | nil => rfl
  | cons a xs ih => simp only [List.map_cons,peak,ih,List.length_cons]; omega

theorem phases_peak (n : Nat) (drop put : List A) (enough : drop.length ≤ n) :
    peak n (drop.map Op.remove ++ put.map Op.add) = max n (n-drop.length+put.length) := by
  induction drop generalizing n with
  | nil => simp [add_peak]
  | cons a xs ih =>
    have room : xs.length ≤ n-1 := by simp only [List.length_cons] at enough; omega
    simp only [List.map_cons,List.cons_append,peak,ih (n-1) room,List.length_cons]
    omega

def losses (es : List (Op A)) : List A := es.filterMap fun | .remove a => some a | _ => none
def gains (es : List (Op A)) : List A := es.filterMap fun | .add a => some a | _ => none
def twoPhase (es : List (Op A)) := (losses es).map Op.remove ++ (gains es).map Op.add

theorem counted [LinearOrder A] (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) :
    let es := expand (align xs ys)
    run (contents xs) (twoPhase es) = some (contents ys) ∧
      removes (twoPhase es) = removes es ∧ adds (twoPhase es) = adds es ∧
      peak (contents xs).card (twoPhase es) = max (contents xs).card (contents ys).card := by
  let es := expand (align xs ys)
  let common := contents xs ∩ contents ys
  obtain ⟨rm,ad⟩ := writes xs ys lx ly
  have oldEq : (↑(losses es) : Multiset A) + common = contents xs := by
    change removes es + common = _; rw [show removes es = _ from rm]; exact Multiset.sub_add_inter _ _
  have newEq : (↑(gains es) : Multiset A) + common = contents ys := by
    change adds es + common = _; rw [show adds es = _ from ad]
    simpa [common,Multiset.inter_comm] using Multiset.sub_add_inter (contents ys) (contents xs)
  have sizes := congrArg Multiset.card oldEq
  have sizes' := congrArg Multiset.card newEq
  simp only [Multiset.card_add,Multiset.coe_card] at sizes sizes'
  change run (contents xs) (twoPhase es) = _ ∧ _ ∧ _ ∧ peak (contents xs).card (twoPhase es) = _
  refine ⟨?_,?_,?_,?_⟩
  · rw [twoPhase,append,← oldEq,take_all,Option.bind_some,add_all,newEq]
  · simp [twoPhase,removes,losses,List.filterMap_map]; exact List.Perm.refl _
  · simp [twoPhase,adds,gains,List.filterMap_map]; exact List.Perm.refl _
  · rw [twoPhase,phases_peak _ _ _ (by omega)]; omega

/-- Two equal-length optimal moves, unequal peak occupancy. -/
theorem equal_writes_different_peaks :
    let es := expand (align ([(1,1)] : Form Nat) [(0,1)])
    run {1} es = some {0} ∧ run {1} (twoPhase es) = some {0} ∧
    es.length = 2 ∧ (twoPhase es).length = 2 ∧ peak 1 es = 2 ∧ peak 1 (twoPhase es) = 1 := by cbv

/-- In the occurrence-buffer model, enough room for every prefix means
that a valid move never calls the growth mechanism at all. The choice of
which growth would fail is irrelevant; there is no such request. -/
theorem no_growth [LinearOrder A] (initial : Nat) (deny : Option Nat)
    {es : List (Op A)} {b : ProjectionCapacityFault.Buffer A} {t : Multiset A}
    (valid : run (b.occurrences : Multiset A) es = some t) (fits : peak b.occurrences.length es ≤ b.capacity) :
    ∃ z, AcknowledgedBatchReplay.sequential (ProjectionCapacityFault.write initial deny) es b =
        ⟨es,.success z⟩ ∧ z.capacity = b.capacity ∧ z.growths = b.growths ∧ (z.occurrences : Multiset A) = t := by
  induction es generalizing b with
  | nil => cases valid; exact ⟨b,rfl,rfl,rfl,rfl⟩
  | cons e es ih =>
    obtain ⟨mid,one,tail⟩ := Option.bind_eq_some_iff.mp valid
    cases e with
    | add a =>
      cases one
      let next := {b with occurrences := b.occurrences ++ [a]}
      have room := (max_le_iff.mp fits).2
      have spare : b.occurrences.length < b.capacity := by
        have := (initial_le (b.occurrences.length+1) es).trans room; omega
      have accepted : ProjectionCapacityFault.write initial deny b (.add a) = (true,next) := by
        simp [ProjectionCapacityFault.write,spare,next]
      have moved : step (b.occurrences : Multiset A) (.add a) = some (next.occurrences : Multiset A) := by
        simpa only [accepted] using
          ProjectionCapacityFault.write_honest initial deny b (.add a) (by simp [accepted])
      have same := Option.some.inj moved
      obtain ⟨z,done,cap,g,contents⟩ := ih (b := next) (same ▸ tail)
        (by simpa [next] using room)
      exact ⟨z,by simp [AcknowledgedBatchReplay.sequential,accepted,done],cap,g,contents⟩
    | remove a =>
      change (if a ∈ (b.occurrences : Multiset A) then some ((b.occurrences : Multiset A).erase a) else none) = some mid at one
      split at one
      · rename_i mem
        cases one
        have hit : a ∈ b.occurrences := mem
        let next := {b with occurrences := b.occurrences.erase a}
        have room := (max_le_iff.mp fits).2
        have size : next.occurrences.length = b.occurrences.length-1 := by simp [next,List.length_erase_of_mem hit]
        obtain ⟨z,done,cap,g,contents⟩ := ih (b := next) tail (by rw [size]; exact room)
        have accepted : ProjectionCapacityFault.write initial deny b (.remove a) = (true,next) := by
          simp [ProjectionCapacityFault.write,hit,next]
        exact ⟨z,by simp [AcknowledgedBatchReplay.sequential,accepted,done],cap,g,contents⟩
      · contradiction

/-- The same counted schedule simultaneously minimizes the two resources
among all successful scripts on this interface; neither is traded for the other. -/
theorem minima [LinearOrder A] (xs ys : Form A) (lx : ordered xs) (ly : ordered ys)
    {other : List (Op A)} (ok : run (contents xs) other = some (contents ys))
    (put take : A → Nat) :
    let path := twoPhase (expand (align xs ys))
    cost put take path ≤ cost put take other ∧ peak (contents xs).card path ≤ peak (contents xs).card other := by
  obtain ⟨_,rm,ad,p⟩ := counted xs ys lx ly
  constructor
  · simpa only [cost,rm,ad] using
      (show cost put take (expand (align xs ys)) ≤ _ from optimal xs ys lx ly ok put take)
  · rw [p]; exact endpoints_le ok

theorem counted_no_growth [LinearOrder A] (initial : Nat) (deny : Option Nat)
    (xs ys : Form A) (lx : ordered xs) (ly : ordered ys) (b : ProjectionCapacityFault.Buffer A)
    (rep : (b.occurrences : Multiset A) = contents xs)
    (room : max (contents xs).card (contents ys).card ≤ b.capacity) :
    let es := twoPhase (expand (align xs ys))
    ∃ z, AcknowledgedBatchReplay.sequential (ProjectionCapacityFault.write initial deny) es b =
        ⟨es,.success z⟩ ∧ z.capacity = b.capacity ∧ z.growths = b.growths ∧ (z.occurrences : Multiset A) = contents ys := by
  obtain ⟨ok,_,_,p⟩ := counted xs ys lx ly
  apply no_growth
  · simpa only [rep] using ok
  · rw [show b.occurrences.length = (contents xs).card from congrArg Multiset.card rep,p]
    exact room

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionPeakCapacity
