module

public import Mettapedia.GSLT.Dynamics.RuleChange.Meanings

/-!
# Two changes that were checked separately

Two people change the same system at the same time. Each of them has looked at the version that was in force, and has
found the own change to be good. Now both changes are made (`Change.both`). Nobody has looked at the two together. Which
of the checks are still worth something?

| what was checked for each change alone | for both together |
|---|---|
| the added rules keep the invariant | is enough (`never_both`) |
| the added rules lower the measure | is enough (`lowers_both`) |
| the new theory goes on; there is a run in the place of each removed rule | is not enough (`Twins.both_gone`): what stands in for a rule that the one removes may be what the other removes |
| the new rules read what the old ones wrote as it was meant | is enough for what the old ones wrote; what the one adds may still misread what the other adds (`understands_both_iff`) |

So it matters what a check looks at.

* **One rule at a time**: does it keep this, does it lower that? Such a check can be made early, by whoever writes the
  rule, and it stays good whatever else is changed.
* **Two rules at a time**, one that writes and one that reads. Each side has looked at the pairs that it knew. Left are
  only the pairs of a rule that the one adds and a rule that the other adds.
* **The whole theory**: is there still a rule for this case? Such a check holds for this one theory. It has to be made
  for the version that will be in force, and made again when another version has come into force in the meantime.

Often one word from the other side is enough, and that is which rules the other change removes. What stands in for a
removed rule must not be among them (`goesOn_both`, `can_both`).

## Literature

* To put two versions of a program together that were made from the same one, if they don't get in each other's way:
  S. Horwitz, J. Prins and T. Reps, *Integrating noninterfering versions of programs*, ACM Transactions on Programming
  Languages and Systems 11(3), 1989.
* Two transactions of a database each look at two entries and then change one of them, the first this one and the
  second that one. Each keeps a condition on the pair, and together they break it. H. Berenson, P. Bernstein, J. Gray,
  J. Melton, E. O'Neil and P. O'Neil call this write skew: *A critique of ANSI SQL isolation levels*, SIGMOD 1995,
  arXiv:cs/0701157.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

namespace Change

variable {Rule : Type u} {A B C : Set Rule}

/-- **Both changes together**: what both keep stays, and what either of them adds comes. -/
def both (c : Change A B) (d : Change A C) : Change A (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) :=
  ⟨c.shared ∩ d.shared, Set.inter_subset_left.trans c.old, Set.subset_union_left⟩

variable (c : Change A B) (d : Change A C)

theorem added_both : (c.both d).added = c.added ∪ d.added := by
  ext r
  simp only [added, both, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
  tauto

theorem removed_both : (c.both d).removed = c.removed ∪ d.removed := by
  ext r
  simp only [removed, both, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
  tauto

/-- It is the same theory in either order. -/
theorem both_comm : c.shared ∩ d.shared ∪ (c.added ∪ d.added) = d.shared ∩ c.shared ∪ (d.added ∪ c.added) := by
  rw [Set.inter_comm, Set.union_comm c.added]

/-- The second change when the first has been made already: it still removes and adds the same rules. -/
def after : Change B (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) where
  shared := c.shared ∩ d.shared ∪ c.added
  old := Set.union_subset (Set.inter_subset_left.trans c.new) Set.sdiff_subset
  new := Set.union_subset_union_right _ Set.subset_union_left

/-- **One after the other is both together.** -/
theorem andThen_after : c.andThen (c.after d) = c.both d := by
  ext r
  simp only [andThen, after, both, added, Set.mem_sdiff, Set.mem_inter_iff, Set.mem_union]
  tauto

/-- What the first change leaves, without what the second one removes, is there in the end. -/
theorem kept_by_both : B \ d.removed ⊆ c.shared ∩ d.shared ∪ (c.added ∪ d.added) := by
  rintro r ⟨inB, stays⟩
  by_cases shared : r ∈ c.shared
  · exact .inl ⟨shared, by_contra fun gone => stays ⟨c.old shared, gone⟩⟩
  · exact .inr (.inl ⟨inB, shared⟩)

end Change

namespace Book

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B C : Set Rule} {I P : State → Prop} {s : State}
  (c : Change A B) (d : Change A C)

/-! ## Checks that look at one rule at a time -/

/-- **"Never" needs no second look**: each side has checked its own rules. -/
theorem never_both (old : fires.Keeps A I) (first : fires.Keeps c.added I) (second : fires.Keeps d.added I)
    (start : I s) (excludes : ∀ t, I t → ¬ P t) :
    fires.Never (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) P s := by
  refine never_after (c.both d) old ?_ start excludes
  rw [Change.added_both]
  rintro r (isNew | isNew)
  · exact first r isNew
  · exact second r isNew

/-- **A measure that the added rules of each side lower** is lowered by those of both. -/
theorem lowers_both {W : Type w} [Preorder W] {μ : State → W} (old : fires.Lowers A I P μ)
    (first : fires.Lowers c.added I P μ) (second : fires.Lowers d.added I P μ) :
    fires.Lowers (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) I P μ := by
  refine (lowers_new_iff (c.both d) old).mpr ?_
  rw [Change.added_both]
  rintro r (isNew | isNew)
  · exact first r isNew
  · exact second r isNew

/-! ## Checks that look at the whole theory -/

/-- **The new theory goes on**, if one side has seen to that without the rules that the other side removes. -/
theorem goesOn_both (goes : fires.GoesOn (B \ d.removed) I P) :
    fires.GoesOn (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) I P := fun _ inside missing =>
  (goes inside missing).imp fun _ step => Step.mono (c.kept_by_both d) step

/-- **"Can" is kept entirely**, if each side has runs in the place of the rules that it removes, and these runs don't
use what the other side removes. -/
theorem can_both (first : ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Reach (B \ d.removed) s t)
    (second : ∀ r ∈ d.removed, ∀ s t, fires r s t → fires.Reach (C \ c.removed) s t) :
    ∀ P s, fires.Can A P s → fires.Can (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) P s := by
  refine (can_kept_iff (c.both d)).mpr ?_
  rw [Change.removed_both]
  rintro r (goes | goes) s t fired
  · exact Reach.mono (c.kept_by_both d) (first r goes s t fired)
  · exact Change.both_comm d c ▸ Reach.mono (d.kept_by_both c) (second r goes s t fired)

end Book

/-! ### Example: each of the two is gone because of the other -/

namespace Twins

/-- One of the two rules that do the same stays, and the other one goes. -/
def keepOne (b : Bool) : Change (Set.univ : Set Bool) {b} := .keepAll _ _

/-- **Both gone.** The one change takes the first rule away, since there is the second. The other change takes the
second away, since there is the first. Each of them alone changes no step at all, so it keeps every modal statement.
After both nothing can fire. -/
theorem both_gone : (∀ b, twin.SameSteps Set.univ {b} fun _ => True) ∧ ∀ s t, ¬ twin.Step
    ((keepOne true).shared ∩ (keepOne false).shared ∪ ((keepOne true).added ∪ (keepOne false).added)) s t := by
  refine ⟨fun b s _ t => ⟨by simp [Book.Step, twin], fun _ => trivial⟩, ?_⟩
  rintro s t ⟨r, among, -⟩
  simp [keepOne, Change.keepAll, Change.added] at among

end Twins

/-! ## Checks that look at two rules at a time -/

/-- **Do the rules of both understand each other?** Each side has looked at its own version. To check is only what the
one side adds with what the other side adds. -/
theorem Meanings.understands_both_iff {Rule : Type u} {Fact : Type v} {Meaning : Type w}
    {meanings : Meanings Rule Fact Meaning} {table : Table Rule Fact} {A B C : Set Rule} (c : Change A B)
    (d : Change A C) (first : meanings.Understands table B B) (second : meanings.Understands table C C) :
    meanings.Understands table (c.shared ∩ d.shared ∪ (c.added ∪ d.added))
        (c.shared ∩ d.shared ∪ (c.added ∪ d.added)) ↔
      meanings.Understands table c.added d.added ∧ meanings.Understands table d.added c.added := by
  constructor
  · exact fun all => ⟨fun r isNew r' isNew' => all r (.inr (.inl isNew)) r' (.inr (.inr isNew')),
      fun r isNew r' isNew' => all r (.inr (.inr isNew)) r' (.inr (.inl isNew'))⟩
  · rintro ⟨leftRight, rightLeft⟩ r (stays | isNew | isNew) r' (stays' | isNew' | isNew')
    · exact first r (c.new stays.1) r' (c.new stays'.1)
    · exact first r (c.new stays.1) r' isNew'.1
    · exact second r (d.new stays.2) r' isNew'.1
    · exact first r isNew.1 r' (c.new stays'.1)
    · exact first r isNew.1 r' isNew'.1
    · exact leftRight r isNew r' isNew'
    · exact second r isNew.1 r' (d.new stays'.2)
    · exact rightLeft r isNew r' isNew'
    · exact second r isNew.1 r' isNew'.1

#print axioms Change.andThen_after
#print axioms Book.never_both
#print axioms Twins.both_gone
#print axioms Book.goesOn_both
#print axioms Book.can_both
#print axioms Meanings.understands_both_iff

end Mettapedia.GSLT.Dynamics.RuleChange
