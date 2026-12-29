module

public import Mettapedia.GSLT.Dynamics.RuleChange.Bags

/-!
# A part of the state that a change leaves alone

Some facts matter more than others: the evidence on which somebody judges, and the verdicts. Let `F` be such a set of
facts, and `part F s` the facts of the bag `s` that lie in it. What becomes of them when rules are changed elsewhere?

A rule **leaves `F` alone** if after each firing the same facts of `F` are there as before (`Table.Leaves`). It may read
them, and it may do with all the other facts whatever it likes.

* **Exactly these rules keep every property of the part** (`keeps_every_iff`). So if all added rules leave `F` alone,
  every invariant that speaks of `F` only is kept, and there is nothing to check (`never_after_elsewhere`).
* **Seen from `F`** a rule does only what it does there. What it needs from elsewhere may be there or not (`seen`).
  What can never happen in this view can't happen, whatever the others do elsewhere, and nothing less is enough
  (`never_whatever_elsewhere_iff`).

## Verdicts

Let the rules in `J` look at nothing but `F`: a judge, with its evidence and its verdicts. Let all the other rules
leave `F` alone. Then `F` goes its own way, as if the others were not there (`can_part_iff`). What the judge can say
depends on the evidence, and on nothing else. So **every verdict stays, whatever is changed elsewhere**
(`verdict_kept_iff`).

*When* the verdict comes is another question. An added rule that fires again and again may never leave the judge a turn
(`Table.Controls.starved` in `OpenFacts`).

If the change does touch `F`, or the judge, a verdict can turn (`UntouchedControls`): a new rule makes evidence
(`forged`), another judge sits there (`waved`), or a new rule takes evidence away (`cleared`). In the last case no
wrong verdict is given. The right one doesn't come any more, and nobody says so. And if the judge needs something that
isn't in `F`, a new rule can turn the verdict without touching `F` (`brought`).

## Literature

What one group of users does has no effect on what another one sees: this is called noninterference by J. A. Goguen and
J. Meseguer, *Security policies and security models*, IEEE Symposium on Security and Privacy, 1982.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v

open Classical in
/-- **The facts of the bag that lie in `F`.** -/
noncomputable def part {Fact : Type v} (F : Set Fact) (s : Multiset Fact) : Multiset Fact := s.filter (· ∈ F)

section Part

variable {Fact : Type v} {F : Set Fact} {f : Fact} {s t : Multiset Fact}

@[simp] theorem part_zero : part F 0 = 0 := by simp [part]

@[simp] theorem part_add : part F (s + t) = part F s + part F t := by simp [part]

@[simp] theorem mem_part : f ∈ part F s ↔ f ∈ s ∧ f ∈ F := by simp [part]

theorem part_eq_self : part F s = s ↔ ∀ f ∈ s, f ∈ F := by simp [part]

theorem part_eq_zero : part F s = 0 ↔ ∀ f ∈ s, f ∉ F := by simp [part, Multiset.filter_eq_nil]

@[simp] theorem part_part : part F (part F s) = part F s := part_eq_self.mpr fun _ there => (mem_part.mp there).2

/-- A bag is its part and the rest of it. -/
theorem part_add_part_compl (F : Set Fact) (s : Multiset Fact) : part F s + part Fᶜ s = s := by
  classical
  simp only [part, Set.mem_compl_iff]
  exact Multiset.filter_add_not (· ∈ F) s

theorem part_part_compl : part F (part Fᶜ s) = 0 := part_eq_zero.mpr fun _ there => (mem_part.mp there).2

end Part

namespace Table

variable {Rule : Type u} {Fact : Type v} (table : Table Rule Fact) (F : Set Fact) {A B J : Set Rule}
  {s t : Multiset Fact} {I P : Multiset Fact → Prop}

/-- **The rule leaves `F` alone**: in each of its ways to fire, the facts of `F` that it makes are those that it
takes. -/
def Leaves (r : Rule) : Prop := ∀ takes makes, table r takes makes → part F makes = part F takes

/-- **The rule looks at nothing but `F`.** -/
def Inside (r : Rule) : Prop := ∀ takes makes, table r takes makes → (∀ f ∈ takes, f ∈ F) ∧ ∀ f ∈ makes, f ∈ F

variable {table F}

theorem Leaves.same {r : Rule} (leaves : table.Leaves F r) (fired : table.book r s t) : part F t = part F s := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  simp [leaves takes makes row]

/-! ## Properties of the part -/

/-- **Exactly the rules that leave `F` alone keep every property of the part.** -/
theorem keeps_every_iff :
    (∀ P : Multiset Fact → Prop, table.book.Keeps A fun s => P (part F s)) ↔ ∀ r ∈ A, table.Leaves F r := by
  constructor
  · intro keeps r inA takes makes row
    exact keeps (· = part F takes) r inA ⟨takes, makes, 0, row, (add_zero _).symm, (add_zero _).symm⟩ rfl
  · intro leaves P r inA s t fired holds
    exact ((leaves r inA).same fired).symm ▸ holds

/-- **An invariant that speaks of `F` only is kept** if all added rules leave `F` alone. -/
theorem never_after_elsewhere (c : Change A B) (old : table.book.Keeps A fun s => I (part F s))
    (elsewhere : ∀ r ∈ c.added, table.Leaves F r) (start : I (part F s)) (excludes : ∀ t, I t → ¬ P t) :
    table.book.Never B (fun t => P (part F t)) s :=
  Book.never_after c old (keeps_every_iff.mpr elsewhere I) start fun t => excludes (part F t)

/-! ## The view from the part -/

variable (table F) in
/-- **The rules as they look from `F`**: what they take there and what they make there. What they need from elsewhere is
left out. -/
def seen : Table Rule Fact := fun r takes makes =>
  ∃ takes' makes', table r takes' makes' ∧ takes = part F takes' ∧ makes = part F makes'

theorem seen_of_book {r : Rule} (fired : table.book r s t) : (table.seen F).book r (part F s) (part F t) := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  exact ⟨_, _, part F rest, ⟨takes, makes, row, rfl, rfl⟩, part_add, part_add⟩

/-- **Whatever the others do elsewhere.** Let `N` stand for all that others may do, as long as it leaves `F` alone. The
part of the state never gets to `P`, whatever `N` is, exactly if it doesn't in the view from `F`. -/
theorem never_whatever_elsewhere_iff :
    (∀ N : Multiset Fact → Multiset Fact → Prop, (∀ a b, N a b → part F b = part F a) →
      ∀ t, Relation.ReflTransGen (fun a b => table.book.Step A a b ∨ N a b) s t → ¬ P (part F t)) ↔
      (table.seen F).book.Never A P (part F s) := by
  constructor
  · intro safe e run
    suffices reached : ∃ t, part F t = e ∧ Relation.ReflTransGen
        (fun a b => table.book.Step A a b ∨ part F b = part F a) s t by
      obtain ⟨t, rfl, run'⟩ := reached
      exact safe (fun a b => part F b = part F a) (fun _ _ same => same) t run'
    induction run with
    | refl => exact ⟨s, rfl, .refl⟩
    | tail _ step ih =>
        obtain ⟨t, same, run⟩ := ih
        obtain ⟨r, inA, _, _, rest, ⟨takes, makes, row, rfl, rfl⟩, rfl, rfl⟩ := step
        have beside : part F rest = rest := part_eq_self.mpr fun f there =>
          (mem_part.mp (same ▸ Multiset.mem_add.mpr (.inr there) : f ∈ part F t)).2
        refine ⟨makes + rest, by rw [part_add, beside], (run.tail (.inr ?_)).tail
          (.inl ⟨r, inA, takes, makes, rest, row, rfl, rfl⟩)⟩
        rw [part_add, beside, same]
  · intro never N leaves t run
    refine never _ ?_
    induction run with
    | refl => exact .refl
    | tail _ step ih =>
        rcases step with ⟨r, inA, fired⟩ | other
        · exact ih.tail ⟨r, inA, seen_of_book fired⟩
        · exact leaves _ _ other ▸ ih

/-- **What can't happen in the view of the old theory can't happen in the new one**, if all added rules leave `F`
alone. -/
theorem never_after_seen (c : Change A B) (elsewhere : ∀ r ∈ c.added, table.Leaves F r)
    (never : (table.seen F).book.Never A P (part F s)) : table.book.Never B (fun t => P (part F t)) s := by
  intro t run
  refine never_whatever_elsewhere_iff.mpr never (table.book.Step c.added)
    (fun a b ⟨r, isNew, fired⟩ => (elsewhere r isNew).same fired) t (Relation.ReflTransGen.mono ?_ s t run)
  exact fun a b step => (c.step_new_iff.mp step).imp_left (Book.Step.mono c.old)

/-! ## A judge that looks at the part only -/

theorem Inside.on_part {r : Rule} (inside : table.Inside F r) (fired : table.book r s t) :
    table.book r (part F s) (part F t) := by
  obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
  obtain ⟨before, after⟩ := inside takes makes row
  exact ⟨takes, makes, part F rest, row, by rw [part_add, part_eq_self.mpr before],
    by rw [part_add, part_eq_self.mpr after]⟩

/-- **What the judge can say depends on the evidence only.** The rules in `J` look at nothing but `F`, and all the
others leave `F` alone. Then the part `F` can get to `P` exactly if the judge can bring it there on its own. -/
theorem can_part_iff (judge : ∀ r ∈ J, table.Inside F r) (among : J ⊆ A)
    (others : ∀ r ∈ A, r ∉ J → table.Leaves F r) :
    table.book.Can A (fun t => P (part F t)) s ↔ table.book.Can J P (part F s) := by
  constructor
  · rintro ⟨t, run, holds⟩
    refine ⟨part F t, ?_, holds⟩
    clear holds
    induction run with
    | refl => exact .refl
    | tail _ step ih =>
        obtain ⟨r, inA, fired⟩ := step
        by_cases inJ : r ∈ J
        · exact ih.tail ⟨r, inJ, (judge r inJ).on_part fired⟩
        · exact (others r inA inJ).same fired ▸ ih
  · rintro ⟨e, run, holds⟩
    have all : part F e = e := by
      have keeps : table.book.Keeps J fun x => part F x = x := by
        intro r inJ x y fired same
        obtain ⟨takes, makes, rest, row, rfl, rfl⟩ := fired
        refine part_eq_self.mpr fun f there => ?_
        rcases Multiset.mem_add.mp there with made | beside
        · exact (judge r inJ takes makes row).2 f made
        · exact part_eq_self.mp same f (Multiset.mem_add.mpr (.inr beside))
      exact keeps.reach run part_part
    have same : part F (e + part Fᶜ s) = e := by rw [part_add, all, part_part_compl, add_zero]
    refine ⟨e + part Fᶜ s, ?_, (congrArg P same).mpr holds⟩
    have beside := Book.Reach.mono among (reach_frame run (part Fᶜ s))
    rwa [part_add_part_compl] at beside

/-- **Every verdict stays, whatever is changed elsewhere.** The judge's rules are shared, the other old rules leave its
facts alone, and so do the added ones. -/
theorem verdict_kept_iff (c : Change A B) (judge : ∀ r ∈ J, table.Inside F r) (stays : J ⊆ c.shared)
    (old : ∀ r ∈ A, r ∉ J → table.Leaves F r) (new : ∀ r ∈ c.added, table.Leaves F r) :
    table.book.Can A (fun t => P (part F t)) s ↔ table.book.Can B (fun t => P (part F t)) s := by
  refine (can_part_iff judge (stays.trans c.old) old).trans (can_part_iff judge (stays.trans c.new) ?_).symm
  intro r inB notInJ
  by_cases shared : r ∈ c.shared
  · exact old r (c.old shared) notInJ
  · exact new r ⟨inB, shared⟩

/-! ## How a verdict turns -/

namespace UntouchedControls

/-- The result of a test, a verdict, and the program that was tested. -/
inductive Thing
  | passed | failed
  | accepted | refused
  | program
  deriving DecidableEq

inductive Name
  /-- The judge accepts what has passed. -/
  | accept
  /-- The judge refuses what has failed. -/
  | refuse
  /-- Somebody looks at the result and works on the program. -/
  | work
  /-- Somebody writes "passed" where "failed" was. -/
  | forge
  /-- Somebody clears the result away. -/
  | clear
  /-- Another judge accepts what has failed. -/
  | wave
  /-- A judge that accepts what has passed, but only when the program is there. -/
  | acceptHere
  /-- Somebody brings the program. -/
  | bring
  deriving DecidableEq

open Thing

inductive Row : Name → Multiset Thing → Multiset Thing → Prop
  | accept : Row .accept {passed} {accepted}
  | refuse : Row .refuse {failed} {refused}
  | work : Row .work {failed, program} {failed, program}
  | forge : Row .forge {failed} {passed}
  | clear : Row .clear {failed} 0
  | wave : Row .wave {failed} {accepted}
  | acceptHere : Row .acceptHere {passed, program} {accepted, program}
  | bring : Row .bring 0 {program}

abbrev court : Book Name (Multiset Thing) := Table.book Row

/-- The judge's facts: results and verdicts. -/
def record : Set Thing := {passed, failed, accepted, refused}

def judges : Set Name := {.accept, .refuse}

theorem judges_inside : ∀ r ∈ judges, Table.Inside Row record r := by
  rintro r among takes makes row
  cases row <;> simp [judges, record] at among ⊢

/-- **Whoever works on the program beside turns no verdict**, although the rule looks at the result. -/
theorem verdicts_stay (P : Multiset Thing → Prop) (s : Multiset Thing) :
    court.Can judges (fun t => P (part record t)) s ↔
      court.Can (judges ∪ {.work}) (fun t => P (part record t)) s := by
  refine verdict_kept_iff ⟨judges, subset_rfl, Set.subset_union_left⟩ judges_inside subset_rfl
    (fun _ inA notInJ => (notInJ inA).elim) ?_
  rintro r ⟨among | rfl, isNew⟩ _ _ row
  · exact (isNew among).elim
  · cases row
    rfl

/-- **Before the change**, what has failed is never accepted, and in the end it is refused. -/
theorem before : court.Never judges (accepted ∈ ·) {failed} ∧ court.Eventually judges (refused ∈ ·) {failed} := by
  constructor
  · refine Book.never_of_keeps (I := fun s => passed ∉ s ∧ accepted ∉ s) (Table.keeps_iff.mpr ?_) (by simp)
      fun _ inside => inside.2
    rintro r among takes makes row rest
    cases row <;> simp [judges] at among ⊢
  · refine .progress ⟨{refused}, .refuse, .inr rfl, _, _, 0, .refuse, by simp, by simp⟩ ?_
    rintro _ ⟨r, among, takes, makes, rest, row, same, rfl⟩
    cases row <;> simp [judges] at among
    · exact absurd (same ▸ by simp : passed ∈ ({failed} : Multiset Thing)) (by simp)
    · exact .hit (by simp)

/-- **A new rule makes evidence**: what has failed can be accepted. -/
theorem forged : court.Can (judges ∪ {.forge}) (accepted ∈ ·) {failed} :=
  ⟨{accepted}, .tail (b := {passed}) (.single ⟨.forge, .inr rfl, _, _, 0, .forge, by simp, by simp⟩)
    ⟨.accept, .inl (.inl rfl), _, _, 0, .accept, by simp, by simp⟩, by simp⟩

/-- **A new rule takes evidence away**: still nothing is accepted that has failed, but it may never be refused. -/
theorem cleared : court.Never (judges ∪ {.clear}) (accepted ∈ ·) {failed} ∧
    ¬ court.Eventually (judges ∪ {.clear}) (refused ∈ ·) {failed} := by
  constructor
  · refine Book.never_of_keeps (I := fun s => passed ∉ s ∧ accepted ∉ s) (Table.keeps_iff.mpr ?_) (by simp)
      fun _ inside => inside.2
    rintro r among takes makes row rest
    cases row <;> simp [judges] at among ⊢
  · refine Book.not_eventually_of_trap (fun s => s = {failed} ∨ s = 0) ?_ ?_ (.inl rfl)
    · rintro _ (rfl | rfl) <;> simp
    · rintro _ (rfl | rfl)
      · exact .inr ⟨0, ⟨.clear, .inr rfl, _, _, 0, .clear, by simp, by simp⟩, .inr rfl⟩
      · refine .inl ?_
        rintro t ⟨r, among, takes, makes, rest, row, same, -⟩
        cases row <;> simp [judges] at among same

/-- **Another judge sits there**: what has failed can be accepted. -/
theorem waved : court.Can {.accept, .wave} (accepted ∈ ·) {failed} :=
  ⟨{accepted}, .single ⟨.wave, .inr rfl, _, _, 0, .wave, by simp, by simp⟩, by simp⟩

/-- **The judge needs something from elsewhere.** The new rule leaves the judge's facts alone, and yet the verdict
turns: it brings what the judge was waiting for. -/
theorem brought : Table.Leaves Row record .bring ∧ court.Never {.acceptHere} (accepted ∈ ·) {passed} ∧
    court.Can ({.acceptHere} ∪ {.bring}) (accepted ∈ ·) {passed} := by
  refine ⟨?_, ?_, {accepted, program}, ?_, by simp⟩
  · rintro _ _ ⟨⟩
    rw [part_zero, part_eq_zero]
    simp [record]
  · refine Book.never_of_keeps (I := fun s => program ∉ s ∧ accepted ∉ s) (Table.keeps_iff.mpr ?_) (by simp)
      fun _ inside => inside.2
    rintro _ rfl _ _ ⟨⟩ rest inside
    simp at inside
  · exact .tail (b := {program} + {passed}) (.single ⟨.bring, .inr rfl, _, _, {passed}, .bring, by simp, rfl⟩)
      ⟨.acceptHere, .inl rfl, _, _, 0, .acceptHere, by rw [add_zero]; exact add_comm _ _, by simp⟩

end UntouchedControls

end Table

#print axioms Table.keeps_every_iff
#print axioms Table.never_whatever_elsewhere_iff
#print axioms Table.never_after_seen
#print axioms Table.can_part_iff
#print axioms Table.verdict_kept_iff
#print axioms Table.UntouchedControls.verdicts_stay
#print axioms Table.UntouchedControls.before
#print axioms Table.UntouchedControls.cleared
#print axioms Table.UntouchedControls.brought

end Mettapedia.GSLT.Dynamics.RuleChange
