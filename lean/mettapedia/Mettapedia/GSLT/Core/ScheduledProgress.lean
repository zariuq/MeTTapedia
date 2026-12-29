module

public import Mettapedia.GSLT.Core.InevitableRanks
public import Mettapedia.Logic.Relation.IndependentNormalization

/-!
# Termination bounds for schedules

A schedule can change the state representation and choose among enabled
steps. One relation describes which states correspond. It can allow
several representations of the same state and several readings of the
same representation. A strategy may keep any nonempty subset of legal
moves whenever the reference can step.

A single normalizing path with the one-step diamond law determines the
exact time to the final result under every such one-step schedule. A
schedule that groups positive finite paths retains the result and an
upper bound on the number of groups. It may skip intermediate states.
None of the bounds counts machine instructions or identifies proofs.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.InevitableObservation

open _root_.Relation
open Mettapedia.Logic.Relation (IsNormal)
open Mettapedia.Logic.Relation.IndependentNormalization (Normalizes OneStepDiamond)

variable {X Y Z : Type*} {step : X → X → Prop} {run : Y → Y → Prop}
    {rel : X → Y → Prop} {goal : X → Prop} {done : Y → Prop}
    {x x' v : X} {y : Y} {k n : ℕ}

def finished (step : X → X → Prop) (goal : X → Prop) (x : X) : Prop :=
  IsNormal step x ∧ goal x

/-- All schedules stop at exactly this depth with an acceptable value.
The successor clause excludes getting stuck early. -/
inductive FinishesIn (step : X → X → Prop) (goal : X → Prop) : ℕ → X → Prop where
  | stop {x : X} (normal : IsNormal step x) (ok : goal x) : FinishesIn step goal 0 x
  | move {n : ℕ} {x : X} (enabled : ∃ t, step x t)
      (next : ∀ t, step x t → FinishesIn step goal n t) : FinishesIn step goal (n+1) x

theorem FinishesIn.within (h : FinishesIn step goal n x) :
    Within step (finished step goal) n x := by
  induction h with
  | stop normal ok => exact .hit ⟨normal,ok⟩
  | move enabled _ ih => exact .progress enabled ih

theorem FinishesIn.least (h : FinishesIn step goal n x)
    (bound : Within step (finished step goal) k x) : n ≤ k := by
  induction h generalizing k with
  | stop => exact Nat.zero_le _
  | move enabled _ ih =>
    obtain ⟨t,e⟩ := enabled
    cases bound with
    | hit ok => exact (ok.1 t e).elim
    | progress _ next => exact Nat.succ_le_succ (ih t e (next t e))

theorem FinishesIn.within_iff (h : FinishesIn step goal n x) :
    Within step (finished step goal) k x ↔ n ≤ k :=
  ⟨h.least, h.within.mono⟩

theorem FinishesIn.leastBudget_eq (h : FinishesIn step goal n x) :
    leastBudget step (finished step goal) x = n :=
  Nat.le_antisymm h.within.least_le (h.least (leastBudget_spec ⟨n,h.within⟩))

theorem FinishesIn.realized (h : FinishesIn step goal n x) :
    ∃ t, Normalizes step x n t ∧ goal t := by
  induction h with
  | stop normal ok => exact ⟨_,.stop normal,ok⟩
  | move enabled _ ih =>
    obtain ⟨t,e⟩ := enabled
    obtain ⟨last,path,ok⟩ := ih t e
    exact ⟨last,.move e path,ok⟩

theorem FinishesIn.exact (h : FinishesIn step goal n x)
    (path : Normalizes step x k v) : n = k ∧ goal v := by
  induction h generalizing k with
  | stop normal ok =>
    cases path with
    | stop => exact ⟨rfl,ok⟩
    | move e => exact (normal _ e).elim
  | move enabled _ ih =>
    cases path with
    | stop normal =>
      obtain ⟨_,e⟩ := enabled
      exact (normal _ e).elim
    | move e tail =>
      obtain ⟨length,ok⟩ := ih _ e tail
      exact ⟨congrArg Nat.succ length,ok⟩

/-- A single normalizing path supplies the universal result, even if a
state has infinitely many possible successors. -/
theorem finishesIn_of_normalizes (diamond : OneStepDiamond step)
    (path : Normalizes step x n v) : FinishesIn step (· = v) n x := by
  induction n generalizing x with
  | zero =>
    cases path with
    | stop normal => exact .stop normal rfl
  | succ n ih =>
    refine .move ?_ ?_
    · cases path with
      | move e => exact ⟨_, e⟩
    · intro t e
      obtain ⟨_, eq, tail⟩ := diamond.descend path e
      cases Nat.succ.inj eq
      exact ih tail

/-- A scheduled step must have an explanation. The converse obligation
requires an enabled move, without prescribing which one. -/
structure Schedule (step : X → X → Prop) (run : Y → Y → Prop) (rel : X → Y → Prop) : Prop where
  enabled : ∀ ⦃x y⦄, rel x y → (∃ t, step x t) → ∃ z, run y z
  explain : ∀ ⦃x y z⦄, rel x y → run y z → ∃ t, step x t ∧ rel t z

namespace Schedule

variable (law : Schedule step run rel)
include law

theorem normal_iff (linked : rel x y) : IsNormal run y ↔ IsNormal step x := by
  constructor
  · intro terminal t e
    obtain ⟨z,m⟩ := law.enabled linked ⟨t,e⟩
    exact terminal z m
  · intro terminal z m
    obtain ⟨t,e,_⟩ := law.explain linked m
    exact terminal t e

theorem compose {lower : Z → Z → Prop} {second : Y → Z → Prop}
    (next : Schedule run lower second) :
    Schedule step lower (fun a c => ∃ b, rel a b ∧ second b c) where
  enabled := by
    rintro a c ⟨b,ab,bc⟩ active
    exact next.enabled bc (law.enabled ab active)
  explain := by
    rintro a c d ⟨b,ab,bc⟩ e
    obtain ⟨b',m,bd⟩ := next.explain bc e
    obtain ⟨a',s,matched⟩ := law.explain ab m
    exact ⟨a',s,b',matched,bd⟩

/-- Workers, priorities and search heuristics can choose a subrelation.
They must still make a move whenever one is available. -/
theorem select {policy : Y → Y → Prop}
    (live : ∀ ⦃u⦄, (∃ t, run u t) → ∃ t, policy u t)
    (legal : ∀ ⦃u w⦄, policy u w → run u w) : Schedule step policy rel :=
  ⟨fun _ _ linked active => live (law.enabled linked active),
    fun _ _ _ linked m => law.explain linked (legal m)⟩

theorem path {z : Y} (linked : rel x y) (moves : TransGen run y z) :
    ∃ t, TransGen step x t ∧ rel t z := by
  induction moves with
  | single e =>
    obtain ⟨t,m,h⟩ := law.explain linked e
    exact ⟨t,.single m,h⟩
  | tail _ e ih =>
    obtain ⟨t,p,h⟩ := ih
    obtain ⟨u,m,k⟩ := law.explain h e
    exact ⟨u,p.tail m,k⟩

/-- Arbitrary positive batches of scheduled transitions can be scheduled
again. No fixed partition of the state or number of workers is required. -/
theorem group {batch : Y → Y → Prop}
    (live : ∀ ⦃u⦄, (∃ t, run u t) → ∃ t, batch u t)
    (expands : ∀ ⦃u w⦄, batch u w → TransGen run u w) :
    Schedule (TransGen step) batch rel where
  enabled := by
    rintro a b linked ⟨t,p⟩
    obtain ⟨next,m,_⟩ := TransGen.head'_iff.mp p
    exact live (law.enabled linked ⟨next,m⟩)
  explain := fun _ _ _ linked m => law.path linked (expands m)

theorem exact (linked : rel x y) (h : FinishesIn step goal n x)
    (read : ∀ a b, rel a b → goal a → done b) : FinishesIn run done n y := by
  induction h generalizing y with
  | stop normal ok => exact .stop ((law.normal_iff linked).mpr normal) (read _ _ linked ok)
  | move active _ ih =>
    refine .move (law.enabled linked active) ?_
    intro z e
    obtain ⟨t,m,there⟩ := law.explain linked e
    exact ih t m there

end Schedule

/-- The bound ensures an actual result even when a scheduler has
infinitely many choices at some state. -/
theorem Within.result (h : Within step (finished step goal) n x) :
    ∃ k v, k ≤ n ∧ Normalizes step x k v ∧ goal v := by
  induction h with
  | hit h => exact ⟨0,_,Nat.zero_le _,.stop h.1,h.2⟩
  | progress active _ ih =>
    obtain ⟨t,e⟩ := active
    obtain ⟨k,v,le,path,ok⟩ := ih t e
    exact ⟨k+1,v,Nat.succ_le_succ le,.move e path,ok⟩

theorem Within.terminal (h : Within step (finished step goal) n x)
    (path : Normalizes step x k v) : k ≤ n ∧ goal v := by
  induction h generalizing k with
  | hit h =>
    cases path with
    | stop => exact ⟨Nat.zero_le _,h.2⟩
    | move e => exact (h.1 _ e).elim
  | progress active _ ih =>
    cases path with
    | stop normal =>
      obtain ⟨t,e⟩ := active
      exact (normal t e).elim
    | move e tail =>
      obtain ⟨le,ok⟩ := ih _ e tail
      exact ⟨Nat.succ_le_succ le,ok⟩

/-- A sharp lower bound for every completed path turns a uniform
upper bound into an exact observation, even with multiple final states. -/
theorem Within.exact_of_lower (h : Within step (finished step goal) n x)
    (lower : ∀ {k v}, Normalizes step x k v → goal v → n ≤ k) :
    FinishesIn step goal n x := by
  induction h with
  | hit h =>
    cases Nat.eq_zero_of_le_zero (lower (.stop h.1) h.2)
    exact .stop h.1 h.2
  | progress active _ ih =>
    refine .move active fun t e => ih t e ?_
    intro k v path ok
    exact Nat.le_of_succ_le_succ (lower (.move e path) ok)

theorem Within.consume (h : Within step (finished step goal) n x)
    (edge : step x x') : ∃ k, k < n ∧ Within step (finished step goal) k x' := by
  cases h with
  | hit ok => exact (ok.1 x' edge).elim
  | progress _ next => exact ⟨_, Nat.lt_succ_self _, next x' edge⟩

theorem Within.consume_path (h : Within step (finished step goal) n x)
    (path : TransGen step x x') : ∃ k, k < n ∧ Within step (finished step goal) k x' := by
  induction path with
  | single e => exact h.consume e
  | tail _ e ih =>
    obtain ⟨_,earlier,w⟩ := ih
    obtain ⟨_,later,rest⟩ := w.consume e
    exact ⟨_,lt_trans later earlier,rest⟩

theorem Schedule.normal_of_group (law : Schedule (TransGen step) run rel)
    (linked : rel x y) (normal : IsNormal step x) : IsNormal run y := by
  apply (law.normal_iff linked).mpr
  intro t e
  obtain ⟨_,first,_⟩ := TransGen.head'_iff.mp e
  exact normal _ first

/-- An implementation may take several reference steps at once. A
terminal observation cannot be skipped by any such block. -/
theorem Schedule.bound (law : Schedule (TransGen step) run rel)
    (linked : rel x y) (h : Within step (finished step goal) n x)
    (read : ∀ a b, rel a b → goal a → done b) :
    Within run (finished run done) n y := by
  induction n generalizing x y with
  | zero =>
    cases h with
    | hit hit => exact .hit ⟨law.normal_of_group linked hit.1, read _ _ linked hit.2⟩
  | succ n ih =>
    cases h with
    | hit hit => exact .hit ⟨law.normal_of_group linked hit.1, read _ _ linked hit.2⟩
    | progress enabled next =>
      obtain ⟨t,e⟩ := enabled
      refine .progress (law.enabled linked ⟨t,.single e⟩) ?_
      intro u m
      obtain ⟨x',path,there⟩ := law.explain linked m
      have current := Within.progress (goal := finished step goal) ⟨t,e⟩ next
      obtain ⟨_,lt,rest⟩ := current.consume_path path
      exact ih there (rest.mono (Nat.le_of_lt_succ lt))

end Mettapedia.GSLT.InevitableObservation
