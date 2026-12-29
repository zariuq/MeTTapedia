module

public import Mettapedia.Languages.MeTTa.Relay.ReplayMemory

/-!
# Reviewing two frontiers without evaluating a new continuation

For the mathematical request calculus, inspect leaf histories under
the proposed assignment. Distinguish invalidation before the consumer
from invalidation within the consumer. No decision executes a new reply.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.ReviewCut

open Handler AllResults RetainedAnswers RequestFrontier ContinuationFlow ReplayMemory

variable {Q A B : Type} {R : Q → Type} {old new : Known R}

def Valid (w : Known R) : Tree Q R A → Prop
  | .answer _ r | .noneLeft r | .wait _ _ r => Current w r
  | .both l r => Valid w l ∧ Valid w r

/-- An explicit witness of a changed or removed reply on one path. -/
def Stale (w : Known R) : Tree Q R A → Prop
  | .answer _ r | .noneLeft r | .wait _ _ r =>
    ∃ item ∈ r, w item.1 ≠ some item.2
  | .both l r => Stale w l ∨ Stale w r

theorem stale_iff (f : Tree Q R A) : Stale new f ↔ ¬ Valid new f := by
  induction f with
  | answer | noneLeft | wait => simp [Stale, Valid, Current]
  | both _ _ l r => rw [Valid, Stale, l, r]; tauto

theorem valid_iff (f : Tree Q R A) : Valid new f ↔ ∃ g, Resumes new f g := by
  induction f with
  | answer =>
    constructor
    · exact fun h => ⟨_, .keep h⟩
    · rintro ⟨_, t⟩; cases t with | keep h => exact h
  | noneLeft =>
    constructor
    · exact fun h => ⟨_, .still h⟩
    · rintro ⟨_, t⟩; cases t with | still h => exact h
  | wait q k r =>
    constructor
    · intro h
      obtain ⟨_, u⟩ := realizes new r (.ask q k)
      exact ⟨_, .wake h u⟩
    · rintro ⟨_, t⟩; cases t with | wake h => exact h
  | both _ _ l r =>
    rw [Valid, l, r]
    constructor
    · rintro ⟨⟨_, a⟩, ⟨_, b⟩⟩; exact ⟨_, .pair a b⟩
    · rintro ⟨_, t⟩; cases t with | pair a b => exact ⟨⟨_, a⟩, ⟨_, b⟩⟩

inductive Decision where
  | reusable | redoSource | redoConsumer

def Assess (new : Known R) (f : Tree Q R A) (g : Tree Q R B) : Decision → Prop
  | .reusable => Valid new f ∧ Valid new g
  | .redoSource => Stale new f
  | .redoConsumer => Valid new f ∧ Stale new g

def Review (new : Known R) (s : Snapshot old A) (c : Stack Q R A B) (d : Decision) : Prop :=
  ∃ g, Follow old c s.val g ∧ Assess new s.val g d

def Verdict (new : Known R) (s : Snapshot old A) (c : Stack Q R A B) : Decision → Prop
  | .reusable => CanReuse new s c
  | .redoSource => ¬ CurrentCut new s
  | .redoConsumer => CurrentCut new s ∧ ¬ CanReuse new s c

theorem correct (s : Snapshot old A) (c : Stack Q R A B) (d : Decision) :
    Review new s c d ↔ Verdict new s c d := by
  obtain ⟨p, hp⟩ := s.property
  obtain ⟨g, origin⟩ := realizes old [] (plug c p)
  have built := (follow_iff hp c).mpr origin
  have only (k : Tree Q R B) (t : Follow old c s.val k) : k = g :=
    unique ((follow_iff hp c).mp t) origin
  have check : Review new s c d ↔ Assess new s.val g d := by
    constructor
    · rintro ⟨k, a, b⟩
      exact only k a ▸ b
    · exact fun a => ⟨g, built, a⟩
  have use : CanReuse new s c ↔ Valid new g := by
    rw [valid_iff]
    constructor
    · rintro ⟨k, h, a, b⟩
      exact ⟨h, only k a ▸ b⟩
    · rintro ⟨h, a⟩; exact ⟨g, h, built, a⟩
  have base : Valid new s.val ↔ CurrentCut new s := valid_iff s.val
  rw [check]
  cases d with
  | reusable =>
    rw [Assess, Verdict, base, ← use, reuse_iff]
    tauto
  | redoSource => rw [Assess, Verdict, stale_iff, base]
  | redoConsumer => rw [Assess, Verdict, stale_iff, base, use]

theorem unique_decision (s : Snapshot old A) (c : Stack Q R A B) :
    ∃! d, Review new s c d := by
  by_cases h : CurrentCut new s
  · by_cases used : CanReuse new s c
    · refine ⟨.reusable, (correct s c _).mpr used, ?_⟩
      intro d t
      cases d <;> simp_all [correct, Verdict]
    · refine ⟨.redoConsumer, (correct s c _).mpr ⟨h, used⟩, ?_⟩
      intro d t
      cases d <;> simp_all [correct, Verdict]
  · refine ⟨.redoSource, (correct s c _).mpr h, ?_⟩
    intro d t
    cases d <;> simp_all [correct, Verdict, reuse_iff]

/-- The extra diagnostic distinction is free if the readout already
answers yes/no for *every* stack. Ask once with the empty stack. -/
theorem same_profiles (s t : Snapshot old A) :
    (∀ (B : Type) (c : Stack Q R A B) (d : Decision),
      Review new s c d ↔ Review new t c d) ↔
    (tests old new A).PolicyEquivalent s t := by
  constructor
  · intro h
    rintro ⟨B, c⟩
    change CanReuse new s c = CanReuse new t c
    exact propext (by simpa only [correct, Verdict] using h B c .reusable)
  · intro h
    have same (B : Type) (c : Stack Q R A B) :
        CanReuse new s c ↔ CanReuse new t c := Iff.of_eq (h ⟨B,c⟩)
    have base : CurrentCut new s ↔ CurrentCut new t := by
      simpa [reuse_iff, StableAtAnswers, plug, Preserves] using same A .here
    intro B c d
    rw [correct, correct]
    cases d <;> simp only [Verdict, base, same]

end Mettapedia.Languages.MeTTa.Relay.ReviewCut
