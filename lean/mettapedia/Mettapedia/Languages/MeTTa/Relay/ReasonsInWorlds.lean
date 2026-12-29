module

public import Mettapedia.Algorithms.ExclusionSearch
public import Mettapedia.Languages.MeTTa.Relay.RetainedAnswers

/-!
# Alternative reasons for a conclusion about a partially known world

At a fixed world remember just the replies named by a finite support.
A reason decides the conclusion across completions. Existence matters:
agreement of an empty answer family is not a reason.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds

open Handler AllResults RetainedAnswers
open Mettapedia.Algorithms.ExclusionSearch

variable {Q A : Type} {R : Q → Type} [DecidableEq Q] {w v : ∀ q, R q}
    {s t : Finset Q} {law : Set (∀ q, R q)} {p : Program Q R A} {a : A}

def remember (w : ∀ q, R q) (s : Finset Q) : Known R :=
  fun i => if i ∈ s then some (w i) else none

theorem sufficient_input :
    Extends (remember w s) v ↔ ∀ i ∈ s, v i = w i := by
  constructor
  · intro h i hi
    exact h i _ (by simp [remember,hi])
  intro h i x seen
  by_cases hi : i ∈ s
  · simpa [remember, hi, h i hi] using seen
  simp [remember,hi] at seen

def Reason (law : Set (∀ q, R q)) (w : ∀ q, R q) (p : Program Q R A) (a : A)
    (s : Finset Q) := Decided law (remember w s) p a

theorem worlds : Reason law w p a s ↔
    ∀ x, (∃ v ∈ law, (∀ i ∈ s, v i = w i) ∧ Verdict.ok x ∈ observe (fixed v) p) ↔ x = a := by
  rw [Reason, Decided, Set.ext_iff]
  apply forall_congr'
  intro x
  change ((∃ v ∈ law, Extends (remember w s) v ∧ x ∈ complete v (run (remember w s) p)) ↔ x = a) ↔ _
  refine iff_congr ?_ Iff.rfl
  constructor
  · rintro ⟨v,hv,agree,answer⟩
    exact ⟨v,hv,sufficient_input.mp agree,(mem_complete v agree p x).mp answer⟩
  rintro ⟨v,hv,agree,answer⟩
  have original := sufficient_input.mpr agree
  exact ⟨v,hv,original,(mem_complete v original p x).mpr answer⟩

theorem Reason.after_edit (h : Reason law w p a s) (unchanged : ∀ i ∈ s, v i = w i) :
    Reason law v p a s := by
  have same : remember v s = remember w s := by
    funext i
    by_cases hi : i ∈ s <;> simp [remember,hi,unchanged]
  unfold Reason at *
  rwa [same]

/-- More information preserves the conclusion when the original
world itself attains the result. Without an attainment hypothesis
the last successful world can disappear. -/
theorem Reason.more (h : Reason law w p a s) (valid : w ∈ law)
    (attains : Verdict.ok a ∈ observe (fixed w) p) (included : s ⊆ t) :
    Reason law w p a t := by
  apply worlds.mpr
  intro x
  constructor
  · rintro ⟨v,hv,yes,answer⟩
    exact (worlds.mp h x).mp ⟨v,hv,fun i hi => yes i (included hi),answer⟩
  rintro rfl
  exact ⟨w,valid,fun _ _ => rfl,attains⟩

theorem retained {k} {b : Book Q} (search : Run (Reason law w p a) k b)
    (found : Found b s) (same : ∀ i ∈ s, v i = w i) :
    Reason law v p a s :=
  (search.sound found).after_edit same

namespace EqualOutputs

inductive Key | action | left | right deriving DecidableEq

open Key

def Answer : Key → Type
  | action => Nat → Nat
  | left | right => Nat

def world (f : Nat → Nat) (x y : Nat) : ∀ q, Answer q
  | action => f
  | left => x
  | right => y

def initial := world (fun _ => 0) 0 0

def test : Program Key Answer Bool :=
  .ask action fun f => .ask left fun x => .ask right fun y =>
    .ret (decide (f x = f y))

def Supports := Reason Set.univ initial test true

theorem observes (w : ∀ q, Answer q) (b : Bool) :
    Verdict.ok b ∈ observe (fixed w) test ↔ b = decide (w action (w left) = w action (w right)) := by
  simp only [test, observe_fixed_ask]
  simp [observe]

theorem determines {s} : Supports s ↔
    ∀ w : ∀ q, Answer q, (∀ k ∈ s, w k = initial k) → w action (w left) = w action (w right) := by
  constructor
  · intro sufficient w agree
    have result := (worlds.mp sufficient _).mp
      ⟨w,Set.mem_univ _,agree,(observes w _).mpr rfl⟩
    exact of_decide_eq_true result
  intro valid
  refine worlds.mpr fun b => ?_
  constructor
  · rintro ⟨w,_,agree,found⟩
    rw [(observes w _).mp found, decide_eq_true (valid w agree)]
  rintro rfl
  exact ⟨initial, Set.mem_univ _, fun _ _ => rfl, (observes initial _).mpr rfl⟩

/-- All completions of the fixed names are allowed. The two
explanations are exhaustive, even though no supplied proof finder
is assumed complete. -/
theorem alternatives (s : Finset Key) :
    Supports s ↔ action ∈ s ∨ left ∈ s ∧ right ∈ s := by
  rw [determines]
  constructor
  · intro valid
    by_cases acts : action ∈ s
    · exact .inl acts
    right
    constructor
    · by_contra miss
      have wrong := valid (world id 1 0) (by
        intro q h
        cases q <;> first | contradiction | rfl)
      exact Nat.one_ne_zero wrong
    · by_contra miss
      have wrong := valid (world id 0 1) (by
        intro q h
        cases q <;> first | contradiction | rfl)
      exact Nat.zero_ne_one wrong
  rintro (fixedAction | ⟨l,r⟩) w agree
  · rw [agree _ fixedAction]
    rfl
  rw [agree _ l, agree _ r]
  rfl

theorem no_least :
    ¬ ∃ s, Supports s ∧ ∀ t, Supports t → s ⊆ t := by
  rintro ⟨s,valid,least⟩
  have fn := least {action} (by simp [alternatives])
  have args := least {left, right} (by simp [alternatives])
  rcases (alternatives s).mp valid with h | h
  · have := args h
    simp at this
  have := fn h.1
  simp at this

theorem minimal (s : Finset Key) :
    (Supports s ∧ ∀ t, Supports t → t ⊆ s → t = s) ↔
      s = {action} ∨ s = {left,right} := by
  constructor
  · rintro ⟨yes,least⟩
    rcases (alternatives s).mp yes with h | ⟨l,r⟩
    · exact .inl (least _ (by simp [alternatives]) (Finset.singleton_subset_iff.mpr h)).symm
    · exact .inr (least _ (by simp [alternatives])
        (Finset.insert_subset l (Finset.singleton_subset_iff.mpr r))).symm
  rintro (rfl | rfl)
  · refine ⟨by simp [alternatives], fun t ht sub => Finset.Subset.antisymm sub ?_⟩
    rcases (alternatives t).mp ht with h | h
    · exact Finset.singleton_subset_iff.mpr h
    have := sub h.1
    simp at this
  refine ⟨by simp [alternatives], fun t ht sub => Finset.Subset.antisymm sub ?_⟩
  rcases (alternatives t).mp ht with h | h
  · have := sub h
    simp at this
  exact Finset.insert_subset h.1 (Finset.singleton_subset_iff.mpr h.2)

end EqualOutputs

end Mettapedia.Languages.MeTTa.Relay.ReasonsInWorlds
