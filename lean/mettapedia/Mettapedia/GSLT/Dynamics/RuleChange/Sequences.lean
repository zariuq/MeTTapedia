module

public import Mettapedia.GSLT.Dynamics.RuleChange.Recheck

/-!
# Changes one after another, and systems that change their own rules

**Two changes in a row.** What was checked for each part need not be checked again for the whole: the rules that the
whole adds are among those that the parts add (`keeps_andThen`, `lowers_andThen`), and a run that makes up for a removed
rule can itself be made up for (`replaced_andThen`). Whether the new theory goes on is a question about the last theory
alone.

The other direction fails. The whole may be harmless although a part of it was not: a bad rule that the first change adds
and the second takes out again is not in the whole at all. That is right for the two theories at the ends. But a system
that ran in between has been where the bad rule led it (`Controls.whole_forgets_middle`).

**Change as a rule.** So look at the running system itself. Its state holds the theory in force beside the state proper,
and it has two moves: `fire` a rule of the theory in force, or `change` that theory by an admitted change, which leaves
the state proper alone (`evolving`). This is again a book, and everything said about adding rules can be said about
adding the rule `change`:

* The invariant holds for ever, through all changes, if each admitted change adds only rules that keep it
  (`never_evolving`), and only then (`never_evolving_iff`).
* The goal is reached in the end, through all changes, if each admitted change meets the two conditions of
  `Recheck` and there are no endless changes without a firing (`eventually_evolving`). The rule `change` never raises the
  measure, so it only has to come to an end by itself. It is needed: a system that is changed for ever does nothing else
  (`Controls.changed_for_ever`).

For systems that change themselves and are to keep their goals see B. Goertzel, *Metagoals endowing self-modifying AGI
systems with goal stability or moderated goal evolution*, arXiv:2412.16559, 2024. Here a goal is a set of states to stay
in, or a set of states to reach.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B C : Set Rule} {I P : State → Prop} {s : State}

namespace Book

/-! ## Two changes in a row -/

/-- **The whole keeps the invariant** if each part does. -/
theorem keeps_andThen (c : Change A B) (d : Change B C) (first : fires.Keeps c.added I)
    (second : fires.Keeps d.added I) : fires.Keeps (c.andThen d).added I := by
  intro r isNew
  rw [Change.added_andThen] at isNew
  exact isNew.elim (second r) fun h => first r h.1

/-- **The whole lowers the measure** if each part does. -/
theorem lowers_andThen {W : Type w} [Preorder W] {μ : State → W} (c : Change A B) (d : Change B C)
    (first : fires.Lowers c.added I P μ) (second : fires.Lowers d.added I P μ) :
    fires.Lowers (c.andThen d).added I P μ := by
  intro r isNew
  rw [Change.added_andThen] at isNew
  exact isNew.elim (second r) fun h => first r h.1

/-- **The whole makes up for the removed rules** if each part does. -/
theorem replaced_andThen (c : Change A B) (d : Change B C)
    (first : ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Reach B s t)
    (second : ∀ r ∈ d.removed, ∀ s t, fires r s t → fires.Reach C s t) :
    ∀ r ∈ (c.andThen d).removed, ∀ s t, fires r s t → fires.Reach C s t :=
  (can_kept_iff (c.andThen d)).mp fun P s can =>
    (can_kept_iff d).mpr second P s ((can_kept_iff c).mpr first P s can)

/-- Where two changes leave the steps as they are, so does the whole. -/
theorem sameSteps_trans (first : fires.SameSteps A B I) (second : fires.SameSteps B C I) : fires.SameSteps A C I :=
  fun _ old t => ⟨(first old t).1.trans (second old t).1, (first old t).2⟩

/-! ## A system that changes its own rules -/

end Book

/-- The moves of a system that changes its own rules. -/
inductive Move
  /-- A rule of the theory in force fires. -/
  | fire
  /-- The theory in force is changed. -/
  | change
  deriving DecidableEq

/-- **A system that changes its own rules**, as a book. A state is the theory in force and the state proper; `admits` says
which changes may be made at which states. -/
def evolving (fires : Book Rule State) (admits : ∀ ⦃A B : Set Rule⦄, Change A B → State → Prop) :
    Book Move (Set Rule × State)
  | .fire, x, y => x.1 = y.1 ∧ fires.Step x.1 x.2 y.2
  | .change, x, y => x.2 = y.2 ∧ ∃ c : Change x.1 y.1, admits c x.2

namespace Evolving

variable {admits : ∀ ⦃A B : Set Rule⦄, Change A B → State → Prop}

/-- The system without changes becomes the system with them: the rule `change` is added. -/
def allowChange : Change {Move.fire} Set.univ := ⟨{Move.fire}, subset_rfl, Set.subset_univ _⟩

theorem mem_added {m : Move} : m ∈ allowChange.added ↔ m = .change := by
  cases m <;> simp [allowChange, Change.added]

/-- **The invariant holds for ever**, whatever rules come and go, if each admitted change adds only rules that keep it. -/
theorem never_evolving
    (checked : ∀ ⦃A B⦄ (c : Change A B) s, admits c s → fires.Keeps A I → I s → fires.Keeps c.added I)
    (old : fires.Keeps A I) (start : I s) :
    (evolving fires admits).Never Set.univ (fun x => ¬ I x.2) (A, s) := by
  refine Book.never_after (I := fun x => I x.2 ∧ fires.Keeps x.1 I) allowChange ?_ ?_ ⟨start, old⟩
    fun _ inside => not_not.mpr inside.1
  · rintro _ rfl ⟨A, s⟩ ⟨B, t⟩ ⟨(rfl : A = B), r, inA, fired⟩ ⟨inside, keeps⟩
    exact ⟨keeps r inA fired inside, keeps⟩
  · intro m isNew
    obtain rfl := mem_added.mp isNew
    rintro ⟨A, s⟩ ⟨B, t⟩ ⟨(rfl : s = t), c, admitted⟩ ⟨inside, keeps⟩
    exact ⟨inside, (Book.keeps_new_iff c keeps).mpr (checked c s admitted keeps inside)⟩

/-- **Nothing less is enough**, when changes are admitted without a look at the state. -/
theorem never_evolving_iff {admits : ∀ ⦃A B : Set Rule⦄, Change A B → Prop} :
    (∀ A s, fires.Keeps A I → I s →
      (evolving fires fun _ _ c _ => admits c).Never Set.univ (fun x => ¬ I x.2) (A, s)) ↔
      ∀ ⦃A B⦄ (c : Change A B), admits c → fires.Keeps A I → fires.Keeps c.added I := by
  constructor
  · intro safe A B c admitted keeps r isNew a b fired inside
    refine not_not.mp (safe A a keeps inside (B, b) (.tail (.single (b := (B, a)) ?_) ?_))
    · exact ⟨.change, trivial, rfl, c, admitted⟩
    · exact ⟨.fire, trivial, rfl, r, isNew.1, fired⟩
  · exact fun checked A s keeps inside => never_evolving (fun _ _ c _ admitted old _ => checked c admitted old) keeps inside

/-- **The goal is reached in the end**, whatever rules come and go, if each admitted change meets the two conditions of
`eventually_after`, and at no state changes can follow each other for ever. -/
theorem eventually_evolving {W : Type w} [Preorder W] [WellFoundedLT W] {μ : State → W}
    (checked : ∀ ⦃A B⦄ (c : Change A B) s, admits c s → I s → fires.Lowers A I P μ → fires.GoesOn A I P →
      fires.Lowers c.added I P μ ∧ fires.GoesOn B I P)
    (ends : ∀ s A, Acc (fun B A => ∃ c : Change A B, admits c s) A)
    (old : fires.Lowers A I P μ) (goes : fires.GoesOn A I P) (start : I s) :
    (evolving fires admits).Eventually Set.univ (fun x => P x.2) (A, s) := by
  refine Book.eventually_after_of_ends (W := W) (μ := fun x => μ x.2)
    (I := fun x => I x.2 ∧ fires.Lowers x.1 I P μ ∧ fires.GoesOn x.1 I P) allowChange ?_ ?_ ?_ ?_ ⟨start, old, goes⟩
  · rintro _ rfl ⟨A, s⟩ ⟨B, t⟩ ⟨(rfl : A = B), r, inA, fired⟩ ⟨inside, lowers, goes⟩ missing
    obtain ⟨there, falls⟩ := lowers r inA fired inside missing
    exact ⟨⟨there, lowers, goes⟩, falls⟩
  · intro m isNew
    obtain rfl := mem_added.mp isNew
    rintro ⟨A, s⟩ ⟨B, t⟩ ⟨(rfl : s = t), c, admitted⟩ ⟨inside, lowers, goes⟩ _
    obtain ⟨added, goes'⟩ := checked c s admitted inside lowers goes
    exact ⟨⟨inside, (Book.lowers_new_iff c lowers).mpr added, goes'⟩, le_rfl⟩
  · intro x inside
    clear inside
    obtain ⟨A, s⟩ := x
    have chain := ends s A
    induction chain with
    | intro A _ ih =>
        refine .intro (A, s) ?_
        rintro ⟨B, t⟩ ⟨_, m, isNew, moved⟩
        obtain rfl := mem_added.mp isNew
        obtain ⟨(rfl : s = t), c, admitted⟩ := moved
        exact ih B ⟨c, admitted⟩
  · rintro ⟨A, s⟩ ⟨inside, _, goes⟩ missing
    obtain ⟨t, step⟩ := goes inside missing
    exact ⟨(A, t), .fire, trivial, rfl, step⟩

end Evolving

#print axioms Book.replaced_andThen
#print axioms Evolving.never_evolving_iff
#print axioms Evolving.eventually_evolving

end Mettapedia.GSLT.Dynamics.RuleChange
