module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.CommandViews
public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.PartialProgress

/-!
# Executable command synthesis on a covered region

A row lists possible commands and all the replies of each. Repeated
commands or replies do not affect sure reachability. A different observer
may still count them. A policy takes the first command which forces
progress to an earlier approximation. The bound is in command rounds.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands

open Mettapedia.GSLT.InevitableObservation

variable {X A : Type*}

structure Table (X A : Type*) where
  menu : X → List A
  replies : X → A → List X
  goal : X → Bool

namespace Table
variable (T : Table X A)

def step (x : X) (a : A) (y : X) := a ∈ T.menu x ∧ y ∈ T.replies x a

def Closed (region : List X) :=
  ∀ x ∈ region, ∀ a ∈ T.menu x, ∀ y ∈ T.replies x a, y ∈ region

variable [DecidableEq X]

def good (ys : List X) (x : X) (a : A) : Bool :=
  !(T.replies x a).isEmpty && (T.replies x a).all fun y => decide (y ∈ ys)

def test (ys : List X) (x : X) : Bool :=
  T.goal x || (T.menu x).any (T.good ys x)

def regionAt (region : List X) : ℕ → List X :=
  Listed.collect region T.test

theorem good_iff (ys : List X) (x : X) (a : A) :
    T.good ys x a = true ↔ (∃ y, y ∈ T.replies x a) ∧ ∀ y ∈ T.replies x a, y ∈ ys := by
  cases h : T.replies x a <;> simp [good,h,List.all_eq_true]

theorem exact_at (region : List X) (closed : T.Closed region) {x : X} (hx : x ∈ region) :
    x ∈ T.regionAt region region.length ↔
      x ∈ winning (protocol T.step) (fun y => T.goal y = true) := by
  apply Listed.mem_collect_iff _ _ _ _ hx
  intro ys Z agrees s inside
  rw [mem_advance]
  simp only [test,Bool.or_eq_true,List.any_eq_true,good_iff]
  apply or_congr_right
  constructor
  · rintro ⟨a,ma,⟨y,e⟩,all⟩
    exact ⟨a,⟨y,ma,e⟩,fun z edge =>
      (agrees z (closed s inside a ma z edge.2)).mp (all z edge.2)⟩
  · rintro ⟨a,⟨y,ma,e⟩,all⟩
    exact ⟨a,ma,⟨y,e⟩,fun z edge =>
      (agrees z (closed s inside a ma z edge)).mpr (all z ⟨ma,edge⟩)⟩

/-- Prefer the earlier decision whenever one already exists. -/
def choose (region : List X) (x : X) : ℕ → Option A
  | 0 => none
  | k+1 =>
    (choose region x k).or ((T.menu x).find? (T.good (T.regionAt region k) x))

theorem choice_persists (region : List X) (x : X) {a : A} {k m : ℕ}
    (h : T.choose region x k = some a) (le : k ≤ m) : T.choose region x m = some a := by
  induction le with
  | refl => exact h
  | step _ ih => simp [choose,ih]

theorem choose_spec (region : List X) (x : X) {k : ℕ}
    (h : x ∈ T.regionAt region (k+1)) (miss : T.goal x ≠ true) :
    ∃ a, T.choose region x (k+1) = some a ∧
      (∃ y, T.step x a y) ∧ ∀ y, T.step x a y → y ∈ T.regionAt region k := by
  have candidate : ∃ a, a ∈ T.menu x ∧ T.good (T.regionAt region k) x a = true := by
    change x ∈ region.filter (T.test (T.regionAt region k)) at h
    simpa [test,miss,List.any_eq_true] using (List.mem_filter.mp h).2
  have selected : ∀ i ≤ k+1, ∀ a, T.choose region x i = some a →
      ∃ j < i, a ∈ T.menu x ∧ T.good (T.regionAt region j) x a = true := by
    intro i le
    induction i with
    | zero => simp [choose]
    | succ i ih =>
      intro a pick
      rw [choose] at pick
      cases prev : T.choose region x i with
      | none =>
        have found : (T.menu x).find? (T.good (T.regionAt region i) x) = some a := by
          simpa [prev] using pick
        exact ⟨i,Nat.lt_succ_self _,List.mem_of_find?_eq_some found,List.find?_some found⟩
      | some b =>
        obtain rfl : b = a := by simpa [prev] using pick
        obtain ⟨j,hj,good⟩ := ih (Nat.le_of_succ_le le) b prev
        exact ⟨j,Nat.lt_succ_of_lt hj,good⟩
  have monotone : Monotone (fun i => {z | z ∈ T.regionAt region i}) := by
    apply monotone_nat_of_le_succ
    intro i
    induction i with
    | zero => simp [regionAt,Listed.collect]
    | succ i ih =>
      intro z
      simp only [Set.mem_ofPred_eq,regionAt,Listed.collect,List.mem_filter,test,
        Bool.or_eq_true,List.any_eq_true,good_iff]
      rintro ⟨inRegion,hit | ⟨b,mb,nonempty,all⟩⟩
      · exact ⟨inRegion,.inl hit⟩
      · refine ⟨inRegion,.inr ⟨b,mb,nonempty,fun y my => ?_⟩⟩
        simpa only [Set.mem_ofPred_eq,regionAt,Listed.collect,List.mem_filter,test,
          Bool.or_eq_true,List.any_eq_true,good_iff] using ih (all y my)
  cases pick : T.choose region x (k+1) with
  | none =>
    obtain ⟨a,ma,ga⟩ := candidate
    have nothing := (Option.or_eq_none_iff.mp (by simpa only [choose] using pick)).2
    exact absurd ga (by simpa using List.find?_eq_none.mp nothing a ma)
  | some a =>
    obtain ⟨j,hj,ma,good⟩ := selected _ le_rfl _ pick
    obtain ⟨⟨y,e⟩,all⟩ := (T.good_iff _ _ _).mp good
    exact ⟨a,rfl,⟨y,ma,e⟩,fun z m => monotone (Nat.le_of_lt_succ hj) (all z m.2)⟩

def policy (region : List X) : Policy (protocol T.step) :=
  fun x => T.choose region x region.length

/-- Iteration zero is empty. Iteration one contains exactly the states
already at the goal. The policy issued once at the last iteration is
early enough for every earlier entry. -/
theorem policy_within (region : List X) {k : ℕ} (le : k ≤ region.length) {x : X}
    (inside : x ∈ T.regionAt region k) :
    Within (plays (protocol T.step) (T.policy region)) (fun s => T.goal s = true) (k-1) x := by
  induction k generalizing x with
  | zero => simp [regionAt,Listed.collect] at inside
  | succ k ih =>
    by_cases hit : T.goal x = true
    · exact .hit hit
    obtain ⟨a,pick,⟨y,m⟩,all⟩ := T.choose_spec region x inside hit
    cases k with
    | zero =>
      have empty := all y m
      simp [regionAt,Listed.collect] at empty
    | succ k =>
      have chosen := T.choice_persists region x pick le
      refine .progress ⟨y,a,chosen,⟨y,m⟩,rfl⟩ ?_
      rintro z ⟨b,eq,⟨u,e⟩,rfl⟩
      have same : a = b := Option.some.inj (chosen.symm.trans eq)
      subst b
      exact ih (Nat.le_of_succ_le le) (all u e)

/-- A controller may carry memory. At each nonterminal step it has
to offer at least one enabled command and account for every reply to
that command. This condition permits extra steps with worse outcomes. -/
def CoversReplies {Y : Type*} (run : Y → Y → Prop) (read : Y → X) : Prop :=
  ∀ s, (∃ t, run s t) → ∃ a, (∃ y, T.step (read s) a y) ∧
    ∀ y, T.step (read s) a y → ∃ t, run s t ∧ read t = y

omit [DecidableEq X] in
theorem covers_policy (p : Policy (protocol T.step)) :
    T.CoversReplies (plays (protocol T.step) p) id := by
  rintro s ⟨_,a,pick,⟨y,e⟩,rfl⟩
  exact ⟨a,⟨y,e⟩,fun z m => ⟨z,⟨a,pick,⟨z,m⟩,rfl⟩,rfl⟩⟩

theorem entry_of_run (region : List X) (closed : T.Closed region)
    {Y : Type*} {run : Y → Y → Prop} {read : Y → X} (covers : T.CoversReplies run read)
    {s : Y} (hx : read s ∈ region) {n : ℕ}
    (win : Within run (fun t => T.goal (read t) = true) n s) :
    read s ∈ T.regionAt region (n+1) := by
  induction win with
  | @hit n t h =>
    change T.goal (read t) = true at h
    simp [regionAt,Listed.collect,test,h,hx]
  | @progress n t enabled _ ih =>
    obtain ⟨a,⟨y,e⟩,all⟩ := covers t enabled
    change read t ∈ region.filter (T.test (T.regionAt region (n+1)))
    apply List.mem_filter.mpr
    refine ⟨hx,?_⟩
    rw [test,Bool.or_eq_true,List.any_eq_true]
    refine .inr ⟨a,e.1,(good_iff ..).mpr ⟨⟨y,e.2⟩,?_⟩⟩
    intro z reply
    obtain ⟨u,move,rfl⟩ := all z ⟨e.1,reply⟩
    exact ih u move (closed _ hx _ e.1 _ reply)

theorem winning_of_entry (region : List X) {x : X} {k : ℕ}
    (entered : x ∈ T.regionAt region k) :
    x ∈ winning (protocol T.step) (fun y => T.goal y = true) := by
  induction k generalizing x with
  | zero => simp [regionAt,Listed.collect] at entered
  | succ k ih =>
    apply (advance _ _).map_lfp.le
    rw [mem_advance]
    by_cases hit : T.goal x = true
    · exact .inl hit
    obtain ⟨a,_,ok,all⟩ := T.choose_spec region x entered hit
    exact .inr ⟨a,ok,fun y e => ih (all y e)⟩

/-- A single full-information table meets every deadline attainable
even by a controller with arbitrary additional memory. -/
theorem optimal (region : List X) (closed : T.Closed region)
    {Y : Type*} {run : Y → Y → Prop} {read : Y → X} (covers : T.CoversReplies run read)
    {s : Y} (hx : read s ∈ region) {n : ℕ}
    (win : Within run (fun t => T.goal (read t) = true) n s) :
    Within (plays (protocol T.step) (T.policy region)) (fun x => T.goal x = true) n (read s) := by
  have reached := T.entry_of_run region closed covers hx win
  rcases le_total (n+1) region.length with le | le
  · exact T.policy_within region le reached
  · have entry := (T.exact_at region closed hx).mpr (T.winning_of_entry region reached)
    exact (T.policy_within region le_rfl entry).mono (by omega)

/-- The same positional policy meets every deadline attainable by a
positional controller. A longer deadline never needs a larger table. -/
theorem deadline_iff (region : List X) (closed : T.Closed region)
    {x : X} (hx : x ∈ region) (n : ℕ) :
    (∃ p, Within (plays (protocol T.step) p) (fun s => T.goal s = true) n x) ↔
      x ∈ T.regionAt region (min (n+1) region.length) := by
  constructor
  · rintro ⟨p,h⟩
    rcases le_total (n+1) region.length with le | le
    · rw [min_eq_left le]
      exact T.entry_of_run region closed (T.covers_policy p) hx h
    · rw [min_eq_right le]
      exact (T.exact_at region closed hx).mpr (wins_of_policy _ _ h.inevitable)
  · intro entry
    exact ⟨_,(T.policy_within region (min_le_right _ _) entry).mono (by omega)⟩

theorem policy_iff (region : List X) (closed : T.Closed region) {x : X} (inside : x ∈ region) :
    Inevitable (plays (protocol T.step) (T.policy region)) (fun s => T.goal s = true) x ↔
      ∃ p, Inevitable (plays (protocol T.step) p) (fun s => T.goal s = true) x := by
  rw [← winning_iff, ← T.exact_at region closed inside]
  exact ⟨fun h => (T.exact_at region closed inside).mpr (wins_of_policy _ _ h),
    fun h => (T.policy_within region le_rfl h).inevitable⟩

end Table
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.Commands
