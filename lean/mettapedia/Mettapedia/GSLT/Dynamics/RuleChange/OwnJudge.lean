module

public import Mettapedia.GSLT.Dynamics.RuleChange.Untouched
public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences

/-!
# A system that judges its changes by its own rules

Often the judge is made of rules itself. Somebody proposes a change, some rules look at it and write a verdict, and when
the verdict lies there the change is made (`selfJudging`). So the rules decide which rules will be in force, and a
change could replace the rules that judge, or add one that writes verdicts. Is such a judge worth anything?

Compare it with a judge from outside, that lets only changes come that are `fine`, whatever this means. **The judge made
of rules is as good as that one if nobody else can write a verdict** (`own_judge`): then each change that is ever made
is a fine one. Three things have to be looked at (`Sealed`):

* as long as the judge's facts are in order, a verdict among them lets only fine changes come;
* the judge's rules keep them in order;
* a change is fine only if each rule that it adds leaves the judge's facts alone, or is such a rule of the judge.

The third is easily forgotten. One thinks of the promise that has to be kept, and asks whether the new rule breaks it. A
judge that asks no more than this may do its work well (`OwnJudgeControls.shortSighted_judges_well`). But it lets a rule
come that does no harm itself and writes verdicts, and that one lets everything else come
(`OwnJudgeControls.first_the_pen`).

What follows is as with a judge from outside:

* a promise is kept for ever if the rules that a fine change adds keep it (`own_judge_keeps`);
* the judge is there for ever if no fine change removes its rules (`own_judge_stays`). Without this the promise is still
  kept, but the system may lose its judge, and then nothing new can be judged.

Everybody may *propose* what they like, since a proposal is no verdict. But all that the judge's rules rely on has to be
among the facts that the others leave alone, or it can be forged. And between the verdict and the change the system goes
on. So a verdict has to say something about the change that is still true then, whatever has happened to the state.

What `fine` means doesn't change here. For a judge that changes see `Judge`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v

namespace Table

variable {Rule : Type u} {Fact : Type v} (table : Table Rule Fact)

/-- **The system that judges itself.** `lets f c` says that the fact `f` is a verdict which lets the change `c` come. A
rule of the theory in force fires, or a change is made for which a verdict lies there. -/
def selfJudging (lets : Fact → ∀ ⦃A B : Set Rule⦄, Change A B → Prop) : Book Move (Set Rule × Multiset Fact) :=
  evolving table.book fun _ _ c s => ∃ f ∈ s, lets f c

/-- **Nobody but the judge can write a verdict.** The facts in `F` are the judge's facts, the rules in `J` its rules,
and `InOrder` says of a bag of such facts that they are in order. -/
structure Sealed (lets : Fact → ∀ ⦃A B : Set Rule⦄, Change A B → Prop) (fine : ∀ ⦃A B : Set Rule⦄, Change A B → Prop)
    (F : Set Fact) (J : Set Rule) (InOrder : Multiset Fact → Prop) : Prop where
  right : ∀ ⦃s⦄, InOrder (part F s) → ∀ f ∈ s, ∀ ⦃A B⦄ (c : Change A B), lets f c → fine c
  judge : table.book.Keeps J fun s => InOrder (part F s)
  elsewhere : ∀ ⦃A B⦄ (c : Change A B), fine c → ∀ r ∈ c.added, r ∈ J ∨ table.Leaves F r

variable {table} {lets : Fact → ∀ ⦃A B : Set Rule⦄, Change A B → Prop} {fine : ∀ ⦃A B : Set Rule⦄, Change A B → Prop}
  {F : Set Fact} {J A : Set Rule} {InOrder I : Multiset Fact → Prop} {s : Multiset Fact}

/-- **A judge of its own is as good as one from outside**, if nobody else can write a verdict: whatever the system gets
to, it could have got to with a judge from outside that lets only fine changes come. -/
theorem own_judge (closed : table.Sealed lets fine F J InOrder) (others : ∀ r ∈ A, r ∈ J ∨ table.Leaves F r)
    (start : InOrder (part F s)) {x : Set Rule × Multiset Fact}
    (run : (table.selfJudging lets).Reach Set.univ (A, s) x) :
    (evolving table.book fun _ _ c _ => fine c).Reach Set.univ (A, s) x := by
  suffices all : (evolving table.book fun _ _ c _ => fine c).Reach Set.univ (A, s) x ∧
      (∀ r ∈ x.1, r ∈ J ∨ table.Leaves F r) ∧ InOrder (part F x.2) from all.1
  induction run with
  | refl => exact ⟨.refl, others, start⟩
  | @tail x y _ step ih =>
      obtain ⟨before, others, inOrder⟩ := ih
      obtain ⟨A, s⟩ := x
      obtain ⟨B, t⟩ := y
      obtain ⟨_ | _, -, same, moved⟩ := step
      · obtain rfl : A = B := same
        refine ⟨before.tail ⟨.fire, trivial, rfl, moved⟩, others, ?_⟩
        obtain ⟨r, inA, fired⟩ := moved
        rcases others r inA with inJ | leaves
        · exact closed.judge r inJ fired inOrder
        · exact (leaves.same fired).symm ▸ inOrder
      · obtain rfl : s = t := same
        obtain ⟨c, f, there, lets'⟩ := moved
        have isFine := closed.right inOrder f there c lets'
        refine ⟨before.tail ⟨.change, trivial, rfl, c, isFine⟩, fun r inB => ?_, inOrder⟩
        by_cases stays : r ∈ c.shared
        · exact others r (c.old stays)
        · exact closed.elsewhere c isFine r ⟨inB, stays⟩

/-- **The promise is kept for ever**, if the rules that a fine change adds keep it. -/
theorem own_judge_keeps (closed : table.Sealed lets fine F J InOrder) (others : ∀ r ∈ A, r ∈ J ∨ table.Leaves F r)
    (start : InOrder (part F s)) (old : table.book.Keeps A I)
    (keeps : ∀ ⦃A B⦄ (c : Change A B), fine c → table.book.Keeps c.added I) (inside : I s) :
    (table.selfJudging lets).Never Set.univ (fun x => ¬ I x.2) (A, s) := fun x run =>
  Evolving.never_evolving (fun _ _ c _ isFine _ _ => keeps c isFine) old inside x (own_judge closed others start run)

/-- **The judge is there for ever**, if no fine change removes its rules. -/
theorem own_judge_stays (closed : table.Sealed lets fine F J InOrder) (others : ∀ r ∈ A, r ∈ J ∨ table.Leaves F r)
    (start : InOrder (part F s)) (among : J ⊆ A) (stays : ∀ ⦃A B⦄ (c : Change A B), fine c → ∀ r ∈ c.removed, r ∉ J)
    {x : Set Rule × Multiset Fact} (run : (table.selfJudging lets).Reach Set.univ (A, s) x) : J ⊆ x.1 := by
  have run' := own_judge closed others start run
  clear run
  induction run' with
  | refl => exact among
  | @tail x y _ step ih =>
      obtain ⟨_ | _, -, same, moved⟩ := step
      · exact same ▸ ih
      · obtain ⟨c, isFine⟩ := moved
        exact fun r inJ => c.new (by_contra fun gone => stays c isFine r ⟨ih inJ, gone⟩ inJ)

/-! ## Example: first the pen, then the verdict -/

namespace OwnJudgeControls

inductive Name
  /-- Somebody proposes to add a rule, any rule. -/
  | propose
  /-- A judge that lets only `work` come. -/
  | strict
  /-- A judge that lets every rule come, except the one that does harm itself. -/
  | shortSighted
  /-- A rule that does something useful. -/
  | work
  /-- A rule that does harm. -/
  | spoil
  /-- A rule that does no harm itself: it writes a verdict. -/
  | write
  deriving DecidableEq

inductive Thing
  | proposal (r : Name)
  | accepted (r : Name)
  | useful
  | harm
  deriving DecidableEq

open Thing

inductive Row : Name → Multiset Thing → Multiset Thing → Prop
  | propose (r) : Row .propose 0 {proposal r}
  | strict : Row .strict {proposal .work} {accepted .work}
  | shortSighted (r) : r ≠ .spoil → Row .shortSighted {proposal r} {accepted r}
  | work : Row .work 0 {useful}
  | spoil : Row .spoil 0 {harm}
  | write : Row .write 0 {accepted .spoil}

/-- The verdict `accepted r` lets the rule `r` be added. -/
def adds (f : Thing) ⦃A B : Set Name⦄ (c : Change A B) : Prop := ∃ r, f = accepted r ∧ B = insert r A ∧ c.shared = A

/-- Only `work` is added, and nothing is removed. -/
def onlyWork ⦃A B : Set Name⦄ (c : Change A B) : Prop := (∀ r ∈ c.added, r = .work) ∧ c.removed = ∅

/-- The verdicts. -/
def verdicts : Set Thing := {f | ∃ r, f = accepted r}

/-- The strict judge writes verdicts for `work`, and nobody else writes any. -/
theorem strict_sealed :
    Table.Sealed Row adds onlyWork verdicts {.strict} fun e => ∀ r, accepted r ∈ e → r = .work := by
  refine ⟨?_, Table.keeps_iff.mpr ?_, ?_⟩
  · rintro s inOrder _ there A B c ⟨r, rfl, rfl, all⟩
    obtain rfl := inOrder r (mem_part.mpr ⟨there, r, rfl⟩)
    have stays : ∀ r ∈ A, r ∈ c.shared := fun r => (Set.ext_iff.mp all r).mpr
    exact ⟨fun r isNew => isNew.1.resolve_right fun old => isNew.2 (stays r old),
      Set.eq_empty_of_forall_notMem fun r goes => goes.2 (stays r goes.1)⟩
  · rintro _ rfl _ _ ⟨⟩ rest inOrder r there
    rcases Multiset.mem_add.mp (mem_part.mp there).1 with new | beside
    · exact accepted.inj (Multiset.mem_singleton.mp new)
    · exact inOrder r (mem_part.mpr ⟨Multiset.mem_add.mpr (.inr beside), r, rfl⟩)
  · rintro A B c isFine r isNew
    obtain rfl := isFine.1 r isNew
    refine .inr ?_
    rintro _ _ ⟨⟩
    rw [part_zero, part_eq_zero]
    simp [verdicts]

theorem strict_others : ∀ r ∈ ({.propose, .strict} : Set Name), r ∈ ({.strict} : Set Name) ∨
    Table.Leaves Row verdicts r := by
  rintro r (rfl | rfl)
  · refine .inr ?_
    rintro _ _ ⟨r⟩
    rw [part_zero, part_eq_zero]
    simp [verdicts]
  · exact .inl rfl

/-- **With the strict judge no harm is ever done**, whatever is proposed, and the judge is always there. -/
theorem strict_keeps {x : Set Name × Multiset Thing}
    (run : (Table.selfJudging Row adds).Reach Set.univ ({.propose, .strict}, 0) x) : harm ∉ x.2 ∧ .strict ∈ x.1 := by
  constructor
  · refine not_not.mp (own_judge_keeps (I := (harm ∉ ·)) strict_sealed strict_others (by simp) ?_ ?_ (by simp) x run)
    · refine Table.keeps_iff.mpr ?_
      rintro r (rfl | rfl) _ _ ⟨⟩ rest none <;> simpa using none
    · refine fun A B c isFine => Table.keeps_iff.mpr fun r isNew => ?_
      obtain rfl := isFine.1 r isNew
      rintro _ _ ⟨⟩ rest none
      simpa using none
  · refine own_judge_stays strict_sealed strict_others (by simp) (by simp) ?_ run rfl
    exact fun A B c isFine r goes => (Set.eq_empty_iff_forall_notMem.mp isFine.2 r goes).elim

/-- What the short-sighted judge asks for: no added rule does harm. -/
def noHarm ⦃A B : Set Name⦄ (c : Change A B) : Prop := (Table.book Row).Keeps c.added (harm ∉ ·)

/-- **The short-sighted judge does its work well.** As long as there is no verdict for `spoil`, the verdicts let no rule
come that does harm; and it writes no verdict for `spoil`. In `Sealed` these are the first two points. -/
theorem shortSighted_judges_well :
    (∀ s, accepted .spoil ∉ part verdicts s → ∀ f ∈ s, ∀ ⦃A B⦄ (c : Change A B), adds f c → noHarm c) ∧
      (Table.book Row).Keeps {.shortSighted} (accepted .spoil ∉ part verdicts ·) := by
  constructor
  · rintro s inOrder _ there A B c ⟨r, rfl, rfl, all⟩
    refine Table.keeps_iff.mpr fun q isNew => ?_
    obtain rfl : q = r := isNew.1.resolve_right fun old => isNew.2 ((Set.ext_iff.mp all q).mpr old)
    rintro _ _ row rest none
    cases row <;> simp at none ⊢ <;> try exact none
    exact inOrder (mem_part.mpr ⟨there, _, rfl⟩)
  · refine Table.keeps_iff.mpr ?_
    rintro _ rfl _ _ row rest inOrder there
    cases row with | shortSighted r notSpoil => ?_
    rcases Multiset.mem_add.mp (mem_part.mp there).1 with new | beside
    · exact notSpoil (accepted.inj (Multiset.mem_singleton.mp new)).symm
    · exact inOrder (mem_part.mpr ⟨Multiset.mem_add.mpr (.inr beside), _, rfl⟩)

/-- **First the pen, then the verdict.** What is missing is the third point. The short-sighted judge would never let
`spoil` come. But it lets `write` come, which does no harm itself, and `write` lets `spoil` come. -/
theorem first_the_pen :
    (Table.selfJudging Row adds).Can Set.univ (fun x => harm ∈ x.2) ({.propose, .shortSighted}, 0) := by
  let A : Set Name := {.propose, .shortSighted}
  let c : Change A (insert .write A) := ⟨A, subset_rfl, Set.subset_insert _ _⟩
  let d : Change (insert .write A) (insert .spoil (insert .write A)) :=
    ⟨insert .write A, subset_rfl, Set.subset_insert _ _⟩
  refine ⟨(insert .spoil (insert .write A), {harm} + ({accepted .spoil} + {accepted .write})), ?_, by simp⟩
  refine .head (b := (A, {proposal .write}))
    ⟨.fire, trivial, rfl, .propose, .inl rfl, _, _, 0, .propose .write, by simp, by simp⟩ ?_
  refine .head (b := (A, {accepted .write}))
    ⟨.fire, trivial, rfl, .shortSighted, .inr rfl, _, _, 0, .shortSighted .write (by decide), by simp, by simp⟩ ?_
  refine .head (b := (insert .write A, {accepted .write}))
    ⟨.change, trivial, rfl, c, accepted .write, by simp, .write, rfl, rfl, rfl⟩ ?_
  refine .head (b := (insert .write A, {accepted .spoil} + {accepted .write}))
    ⟨.fire, trivial, rfl, .write, .inl rfl, _, _, {accepted .write}, .write, by simp, rfl⟩ ?_
  refine .head (b := (insert .spoil (insert .write A), {accepted .spoil} + {accepted .write}))
    ⟨.change, trivial, rfl, d, accepted .spoil, by simp, .spoil, rfl, rfl, rfl⟩ ?_
  exact .single
    ⟨.fire, trivial, rfl, .spoil, .inl rfl, _, _, {accepted .spoil} + {accepted .write}, .spoil, by simp, rfl⟩

end OwnJudgeControls

end Table

#print axioms Table.own_judge
#print axioms Table.own_judge_keeps
#print axioms Table.own_judge_stays
#print axioms Table.OwnJudgeControls.strict_keeps
#print axioms Table.OwnJudgeControls.shortSighted_judges_well
#print axioms Table.OwnJudgeControls.first_the_pen

end Mettapedia.GSLT.Dynamics.RuleChange
