module

public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences

/-!
# Small theories in which a change breaks something

States are numbers. The rule `(a, b)` leads from `a` to `b` and nowhere else, so that a theory is a set of arrows
(`arrow`). Where an old and a new theory are given, the rules in both stay, and the others go and come.

| | old theory | new theory | what breaks |
|---|---|---|---|
| `adding_breaks_never` | `0→1` | `0→1`, `1→2` | a new rule goes on where the old theory had to stop |
| `adding_breaks_eventually` | `0→1` | `0→1`, `0→2` | a new rule leads into a dead end |
| `removing_breaks_can`, `removing_breaks_eventually` | `0→1` | none | the way is gone |
| `splitting_breaks_next`, `splitting_breaks_never`, `splitting_breaks_eventually` | `0→2`, `1→3` | `0→1`, `1→2`, `1→3` | a rule in two halves: its end is not next any more, the state in between can be seen, and another rule can come in between |
| `replacing_breaks_can` | `0→1`, `1→2` | `0→1`, `1→3` | what the replaced rule could do; the shared run to `1` stays |

Then the conditions in `Recheck`, one by one. Each example has all of them except the one named, and the statement fails.

| | old theory | new theory | the missing condition |
|---|---|---|---|
| `never_needs_added_keep` | `0→1` | `0→1`, `1→2` | the added rule keeps the invariant |
| `never_needs_invariant` | `1→2` | `1→2`, `0→1` | the shared rule keeps it, too; that the old theory never got to a state where the rule breaks it is not enough |
| `safe_before_and_after_but_not_across` | `0→1` | `1→2` | the invariant of the new theory holds where the old one has got to |
| `eventually_needs_not_up` | `0→1`, `1→2` | `0→1`, `1→2`, `1→0` | the added rule never raises the measure |
| `eventually_needs_ends` | `0→1` | `0→1`, `0→0` | the added rule comes to an end by itself |
| `eventually_needs_inside` | `0→1` | `0→1`, `0→5` | the added rule stays among the states that the measure is about |
| `eventually_needs_go_on` | `2→1`, `1→0` | `2→1`, `2→0` | some rule can still fire; the removed one was the only one at `1` |
| `changed_for_ever` | `0→1` | the same, again and again | the changes come to an end |

At the end, two changes that go well although more than necessary was asked for (`level_step_is_fine`,
`goal_kept_not_all`), and two changes in a row that cancel out and yet leave a trace (`whole_forgets_middle`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange.Controls

open Mettapedia.GSLT.Dynamics.RuleChange.Book

/-- The rule `(a, b)` leads from `a` to `b`. -/
def arrow : Book (ℕ × ℕ) ℕ := fun r s t => r = (s, t)

section Reading

variable {A : Set (ℕ × ℕ)} {I P : ℕ → Prop} {μ : ℕ → ℕ} {s t : ℕ}

theorem step_iff : arrow.Step A s t ↔ (s, t) ∈ A := by simp [Step, arrow]

theorem keeps_iff : arrow.Keeps A I ↔ ∀ s t, (s, t) ∈ A → I s → I t :=
  ⟨fun h _ _ inA => h _ inA rfl, fun h _ inA _ _ fired => h _ _ (fired ▸ inA)⟩

theorem lowers_iff : arrow.Lowers A I P μ ↔ ∀ s t, (s, t) ∈ A → I s → ¬ P s → I t ∧ μ t < μ s :=
  ⟨fun h _ _ inA => h _ inA rfl, fun h _ inA _ _ fired => h _ _ (fired ▸ inA)⟩

theorem goesOn_iff : arrow.GoesOn A I P ↔ ∀ s, I s → ¬ P s → ∃ t, (s, t) ∈ A := by simp [GoesOn, step_iff]

theorem one (inA : (s, t) ∈ A) : arrow.Reach A s t := .single (step_iff.mpr inA)

/-- A check of "never" by an invariant. -/
theorem never_by (I : ℕ → Prop) (keeps : ∀ s t, (s, t) ∈ A → I s → I t) (start : I s) (excludes : ∀ t, I t → ¬ P t) :
    arrow.Never A P s := never_of_keeps (keeps_iff.mpr keeps) start excludes

/-- A check of "in the end" by a measure. -/
theorem eventually_by (I : ℕ → Prop) (μ : ℕ → ℕ) (lowers : ∀ s t, (s, t) ∈ A → I s → ¬ P s → I t ∧ μ t < μ s)
    (goes : ∀ s, I s → ¬ P s → ∃ t, (s, t) ∈ A) (start : I s) : arrow.Eventually A P s :=
  eventually_of_lowers (lowers_iff.mpr lowers) (goesOn_iff.mpr goes) start

/-- A check of "not in the end": in `J` the theory is stuck or can stay. -/
theorem not_eventually_by (J : ℕ → Prop) (missing : ∀ s, J s → ¬ P s)
    (stays : ∀ s, J s → (∀ t, (s, t) ∉ A) ∨ ∃ t, (s, t) ∈ A ∧ J t) (start : J s) : ¬ arrow.Eventually A P s :=
  not_eventually_of_trap J missing (by simpa [step_iff] using stays) start

end Reading

/-- Read off the arrows, then compare numbers. -/
local macro "arrows" : tactic =>
  `(tactic| (intros; simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq, Set.mem_empty_iff_false,
      and_true, and_false, or_false, false_or] at * <;> omega))

/-! ## The table -/

/-- **Adding a rule breaks "never".** -/
theorem adding_breaks_never : arrow.Never {(0, 1)} (· = 2) 0 ∧ ¬ arrow.Never {(0, 1), (1, 2)} (· = 2) 0 :=
  ⟨never_by (· < 2) (by arrows) (by omega) (by omega),
    fun never => never 2 ((one (t := 1) (by simp)).trans (one (by simp))) rfl⟩

/-- **Adding a rule breaks "in the end".** -/
theorem adding_breaks_eventually :
    arrow.Eventually {(0, 1)} (· = 1) 0 ∧ ¬ arrow.Eventually {(0, 1), (0, 2)} (· = 1) 0 := by
  refine ⟨eventually_by (· < 2) (1 - ·) (by arrows) (fun s _ _ => ⟨1, by arrows⟩) (by omega),
    not_eventually_by (fun s => s = 0 ∨ s = 2) (by omega) ?_ (by omega)⟩
  rintro s (rfl | rfl)
  · exact .inr ⟨2, by simp⟩
  · exact .inl (by simp)

/-- **Taking a rule away breaks "can".** -/
theorem removing_breaks_can : arrow.Can {(0, 1)} (· = 1) 0 ∧ ¬ arrow.Can ∅ (· = 1) 0 :=
  ⟨⟨1, one (by simp), rfl⟩, never_iff_not_can.mp (never_by (· = 0) (by arrows) rfl (by omega))⟩

/-- **Taking a rule away breaks "in the end"**: the theory is stuck. -/
theorem removing_breaks_eventually : arrow.Eventually {(0, 1)} (· = 1) 0 ∧ ¬ arrow.Eventually ∅ (· = 1) 0 :=
  ⟨eventually_by (· < 2) (1 - ·) (by arrows) (fun s _ _ => ⟨1, by arrows⟩) (by omega),
    not_eventually_by (· = 0) (by omega) (fun _ _ => .inl (by simp)) rfl⟩

/-- **Splitting a rule keeps "can"**, here in two steps instead of one. -/
theorem splitting_keeps_can : arrow.Within {(0, 2), (1, 3)} 1 0 2 ∧ arrow.Within {(0, 1), (1, 2), (1, 3)} 2 0 2 := by
  have before : arrow.Within {(0, 2), (1, 3)} 1 0 2 := .inr ⟨2, step_iff.mpr (by simp), rfl⟩
  refine ⟨before, within_of_split (.keepAll _ _) one_le_two ?_ before⟩
  rintro _ goes s t rfl
  obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 2 := by
    simp [Change.removed, Change.keepAll] at goes
    omega
  exact .inr ⟨1, step_iff.mpr (by simp), .inr ⟨2, step_iff.mpr (by simp), rfl⟩⟩

/-- **Splitting a rule breaks "next"**: where it led is not one step away any more. -/
theorem splitting_breaks_next :
    arrow.Step {(0, 2), (1, 3)} 0 2 ∧ ¬ arrow.Step {(0, 1), (1, 2), (1, 3)} 0 2 := by simp [step_iff]

/-- **Splitting a rule breaks "never"**: the state in between can be seen. -/
theorem splitting_breaks_never :
    arrow.Never {(0, 2), (1, 3)} (· = 1) 0 ∧ ¬ arrow.Never {(0, 1), (1, 2), (1, 3)} (· = 1) 0 :=
  ⟨never_by (· ≠ 1) (by arrows) (by omega) (by omega), fun never => never 1 (one (by simp)) rfl⟩

/-- **Splitting a rule breaks "in the end"**: another rule can come in between. -/
theorem splitting_breaks_eventually :
    arrow.Eventually {(0, 2), (1, 3)} (· = 2) 0 ∧ ¬ arrow.Eventually {(0, 1), (1, 2), (1, 3)} (· = 2) 0 := by
  refine ⟨eventually_by (fun s => s = 0 ∨ s = 2) (2 - ·) (by arrows) (fun s _ _ => ⟨2, by arrows⟩) (by omega),
    not_eventually_by (fun s => s = 0 ∨ s = 1 ∨ s = 3) (by omega) ?_ (by omega)⟩
  rintro s (rfl | rfl | rfl)
  · exact .inr ⟨1, by simp⟩
  · exact .inr ⟨3, by simp⟩
  · exact .inl (by simp)

/-- **Putting one rule in the place of another breaks "can"** for the runs that used it. The run of the shared rule
stays. -/
theorem replacing_breaks_can :
    arrow.Can {(0, 1), (1, 2)} (· = 2) 0 ∧ ¬ arrow.Can {(0, 1), (1, 3)} (· = 2) 0 ∧
      arrow.Can {(0, 1), (1, 3)} (· = 1) 0 :=
  ⟨⟨2, (one (t := 1) (by simp)).trans (one (by simp)), rfl⟩,
    never_iff_not_can.mp (never_by (· ≠ 2) (by arrows) (by omega) (by omega)), ⟨1, one (by simp), rfl⟩⟩

/-! ## The conditions for "never" -/

/-- **The added rule leaves the invariant.** The old theory keeps it, and the start is in it. -/
theorem never_needs_added_keep :
    arrow.Keeps {(0, 1)} (· < 2) ∧ ¬ arrow.Keeps {(1, 2)} (· < 2) ∧
      ¬ arrow.Never {(0, 1), (1, 2)} (fun t => ¬ t < 2) 0 :=
  ⟨keeps_iff.mpr (by arrows), fun keeps => absurd (keeps_iff.mp keeps 1 2 (by simp) (by omega)) (by omega),
    fun never => never 2 ((one (t := 1) (by simp)).trans (one (by simp))) (by omega)⟩

/-- **True so far is not the same as kept.** "Not at `2`" is true wherever the old theory gets to, and the added rule
keeps it. The shared rule does not: it only never had the occasion, and the added one gives it. -/
theorem never_needs_invariant :
    arrow.Never {(1, 2)} (· = 2) 0 ∧ arrow.Keeps {(0, 1)} (· ≠ 2) ∧ ¬ arrow.Keeps {(1, 2)} (· ≠ 2) ∧
      ¬ arrow.Never {(1, 2), (0, 1)} (· = 2) 0 :=
  ⟨never_by (· = 0) (by arrows) rfl (by omega), keeps_iff.mpr (by arrows),
    fun keeps => keeps_iff.mp keeps 1 2 (by simp) (by omega) rfl,
    fun never => never 2 ((one (t := 1) (by simp)).trans (one (by simp))) rfl⟩

/-- **Safe before, safe after, and not safe across the change.** From `0` neither theory ever gets to `2`. But if the
change comes when the old theory has got to `1`, the new one goes there. -/
theorem safe_before_and_after_but_not_across :
    arrow.Never {(0, 1)} (· = 2) 0 ∧ arrow.Never {(1, 2)} (· = 2) 0 ∧
      ∃ m, arrow.Reach {(0, 1)} 0 m ∧ ¬ arrow.Never {(1, 2)} (· = 2) m :=
  ⟨never_by (· < 2) (by arrows) (by omega) (by omega), never_by (· = 0) (by arrows) rfl (by omega),
    1, one (by simp), fun never => never 2 (one (by simp)) rfl⟩

/-! ## The conditions for "in the end" -/

/-- One firing, and then no other, comes to an end. -/
theorem ends_of_single {P : ℕ → Prop} {a b : ℕ} (differ : a ≠ b) (s : ℕ) : arrow.Ends {(a, b)} P s := by
  have after : ∀ x, x ≠ a → arrow.Ends {(a, b)} P x := fun x other =>
    .intro x fun y step => (other (by simpa using congrArg Prod.fst (step_iff.mp step.2))).elim
  refine .intro s fun y step => after y ?_
  have : (s, y) = (a, b) := step_iff.mp step.2
  simp only [Prod.mk.injEq] at this
  omega

/-- **The added rule raises the measure**, `2 - s`. By itself it comes to an end. -/
theorem eventually_needs_not_up :
    arrow.Lowers {(0, 1), (1, 2)} (· ≤ 2) (· = 2) (2 - ·) ∧ (∀ s, arrow.Ends {(1, 0)} (· = 2) s) ∧
      arrow.GoesOn {(0, 1), (1, 2), (1, 0)} (· ≤ 2) (· = 2) ∧
      ¬ arrow.Eventually {(0, 1), (1, 2), (1, 0)} (· = 2) 0 := by
  refine ⟨lowers_iff.mpr (by arrows), ends_of_single (by omega), goesOn_iff.mpr fun s _ _ => ⟨s + 1, by arrows⟩,
    not_eventually_by (· < 2) (by omega) (fun s _ => .inr ⟨1 - s, by arrows⟩) (by omega)⟩

/-- **The added rule goes on for ever.** It leaves the measure as it is. -/
theorem eventually_needs_ends :
    arrow.Lowers {(0, 1)} (· ≤ 1) (· = 1) (1 - ·) ∧
      (∀ s t, (s, t) ∈ ({(0, 0)} : Set (ℕ × ℕ)) → s ≤ 1 → t ≤ 1 ∧ 1 - t ≤ 1 - s) ∧
      arrow.GoesOn {(0, 1), (0, 0)} (· ≤ 1) (· = 1) ∧ ¬ arrow.Eventually {(0, 1), (0, 0)} (· = 1) 0 := by
  refine ⟨lowers_iff.mpr (by arrows), by arrows, goesOn_iff.mpr fun s _ _ => ⟨1, by arrows⟩,
    not_eventually_by (· = 0) (by omega) (fun s _ => .inr ⟨0, by arrows⟩) rfl⟩

/-- **The added rule leads out of the states that the measure is about.** The number falls, from `10` to `5`. But at `5`
the old proof says nothing, and there the theory is stuck. -/
theorem eventually_needs_inside :
    arrow.Lowers {(0, 1)} (· ≤ 1) (· = 1) (10 - ·) ∧
      (∀ s t, (s, t) ∈ ({(0, 5)} : Set (ℕ × ℕ)) → 10 - t < 10 - s) ∧
      arrow.GoesOn {(0, 1), (0, 5)} (· ≤ 1) (· = 1) ∧ ¬ arrow.Eventually {(0, 1), (0, 5)} (· = 1) 0 := by
  refine ⟨lowers_iff.mpr (by arrows), by arrows, goesOn_iff.mpr fun s _ _ => ⟨1, by arrows⟩,
    not_eventually_by (fun s => s = 0 ∨ s = 5) (by omega) ?_ (by omega)⟩
  rintro s (rfl | rfl)
  · exact .inr ⟨5, by simp⟩
  · exact .inl (by simp)

/-- **The removed rule was the only one that could fire at `1`.** The added rule lowers the measure, and the old theory
went on until it was done. -/
theorem eventually_needs_go_on :
    arrow.Lowers {(2, 1), (1, 0)} (· ≤ 2) (· = 0) id ∧ arrow.GoesOn {(2, 1), (1, 0)} (· ≤ 2) (· = 0) ∧
      arrow.Lowers {(2, 0)} (· ≤ 2) (· = 0) id ∧ ¬ arrow.Eventually {(2, 1), (2, 0)} (· = 0) 2 := by
  refine ⟨lowers_iff.mpr (by simp only [id]; arrows), goesOn_iff.mpr fun s _ _ => ⟨s - 1, by arrows⟩,
    lowers_iff.mpr (by simp only [id]; arrows), not_eventually_by (fun s => s = 2 ∨ s = 1) (by omega) ?_ (by omega)⟩
  rintro s (rfl | rfl)
  · exact .inr ⟨1, by simp⟩
  · exact .inl (by simp)

/-! ## Changes in a row -/

/-- A change after which everything is as before. -/
def Idle ⦃A B : Set (ℕ × ℕ)⦄ (c : Change A B) (_ : ℕ) : Prop := c.added = ∅ ∧ c.removed = ∅

/-- **Changed for ever.** Each admitted change meets both conditions, since it changes nothing. But if they follow each
other without an end, no rule ever fires. -/
theorem changed_for_ever :
    (∀ ⦃A B⦄ (c : Change A B) s, Idle c s → arrow.GoesOn A (· ≤ 1) (· = 1) →
      arrow.Lowers c.added (· ≤ 1) (· = 1) (1 - ·) ∧ arrow.GoesOn B (· ≤ 1) (· = 1)) ∧
      arrow.Lowers {(0, 1)} (· ≤ 1) (· = 1) (1 - ·) ∧ arrow.GoesOn {(0, 1)} (· ≤ 1) (· = 1) ∧
      ¬ (evolving arrow Idle).Eventually Set.univ (fun x => x.2 = 1) ({(0, 1)}, 0) := by
  refine ⟨fun A B c s idle goes => ⟨?_, ?_⟩, lowers_iff.mpr (by arrows), goesOn_iff.mpr fun s _ _ => ⟨1, by arrows⟩,
    not_eventually_of_trap (fun x => x.2 = 0) (fun x h => by omega) ?_ rfl⟩
  · rw [idle.1]; exact fun _ h => h.elim
  · have before : c.shared = A := by simpa [idle.2] using c.shared_union_removed
    have after : c.shared = B := by simpa [idle.1] using c.shared_union_added
    exact (before.symm.trans after) ▸ goes
  · rintro ⟨A, s⟩ (rfl : s = 0)
    exact .inr ⟨(A, 0), ⟨.change, trivial, rfl, .same A, by simp [Idle, Change.same, Change.added, Change.removed]⟩, rfl⟩

/-- **Two changes that cancel out, and yet leave a trace.** The second takes out what the first added. The whole adds and
removes nothing, and the theory at both ends never gets to `2`. But in between the system has been there. -/
theorem whole_forgets_middle :
    ∃ (c : Change {(0, 1)} {(0, 1), (1, 2)}) (d : Change {(0, 1), (1, 2)} {(0, 1)}),
      (c.andThen d).added = ∅ ∧ (c.andThen d).removed = ∅ ∧ arrow.Never {(0, 1)} (· = 2) 0 ∧
      ∃ m, arrow.Reach {(0, 1)} 0 m ∧ ¬ arrow.Never {(0, 1), (1, 2)} (· = 2) m :=
  ⟨⟨{(0, 1)}, by simp, by simp⟩, ⟨{(0, 1)}, by simp, by simp⟩, by simp [Change.andThen, Change.added],
    by simp [Change.andThen, Change.removed], adding_breaks_never.1, 0, .refl, adding_breaks_never.2⟩

/-! ## Less is enough -/

/-- **A level step is fine**: the added rule leaves the measure as it is, and comes to an end by itself. -/
theorem level_step_is_fine :
    arrow.Lowers {(0, 2), (1, 2)} (· ≤ 2) (· = 2) (fun s => (3 - s) / 2) ∧
      ¬ arrow.Lowers {(0, 1)} (· ≤ 2) (· = 2) (fun s => (3 - s) / 2) ∧
      arrow.Eventually {(0, 2), (1, 2), (0, 1)} (· = 2) 0 := by
  have old : arrow.Lowers {(0, 2), (1, 2)} (· ≤ 2) (· = 2) (fun s => (3 - s) / 2) := lowers_iff.mpr (by arrows)
  refine ⟨old, fun lowers => absurd (lowers_iff.mp lowers 0 1 (by simp) (by omega) (by omega)) (by omega), ?_⟩
  let c : Change {(0, 2), (1, 2)} {(0, 2), (1, 2), (0, 1)} := ⟨{(0, 2), (1, 2)}, subset_rfl, by intro; simp; tauto⟩
  have added : c.added = {(0, 1)} := by ext ⟨a, b⟩; simp [c, Change.added]; omega
  refine eventually_after_of_ends c old ?_ ?_ (goesOn_iff.mpr fun s _ _ => ⟨2, by arrows⟩) (by omega)
  · rintro ⟨a, b⟩ isNew s t fired
    rw [added] at isNew
    simp only [arrow, Prod.mk.injEq, Set.mem_singleton_iff] at fired isNew
    omega
  · rw [added]; exact fun s _ => ends_of_single (by omega) s

/-- **One goal is kept, another isn't.** The way to `2` was over `1` and is now direct. -/
theorem goal_kept_not_all :
    (∀ s, arrow.Can {(0, 1), (1, 2)} (· = 2) s → arrow.Can {(0, 2), (1, 2)} (· = 2) s) ∧
      arrow.Can {(0, 1), (1, 2)} (· = 1) 0 ∧ ¬ arrow.Can {(0, 2), (1, 2)} (· = 1) 0 := by
  refine ⟨(can_goal_kept_iff (.keepAll _ _) _).mpr ?_, ⟨1, one (by simp), rfl⟩,
    never_iff_not_can.mp (never_by (· ≠ 1) (by arrows) (by omega) (by omega))⟩
  rintro ⟨a, b⟩ goes s t fired - -
  simp only [Change.removed, Change.keepAll, arrow, Prod.mk.injEq, Set.mem_sdiff, Set.mem_inter_iff,
    Set.mem_insert_iff, Set.mem_singleton_iff] at goes fired
  obtain rfl : s = 0 := by omega
  exact ⟨2, one (by simp), rfl⟩

#print axioms adding_breaks_eventually
#print axioms splitting_breaks_eventually
#print axioms safe_before_and_after_but_not_across
#print axioms eventually_needs_go_on
#print axioms changed_for_ever
#print axioms level_step_is_fine
#print axioms goal_kept_not_all

end Mettapedia.GSLT.Dynamics.RuleChange.Controls
