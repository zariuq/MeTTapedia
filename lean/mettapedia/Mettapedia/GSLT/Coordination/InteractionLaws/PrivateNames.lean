module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence.Restriction

/-!
# A new name is private until it is told

Whoever has a name can use it: listen at it, leave something at it, and pass it on. So somebody who makes a new name has
a place of his own, until he tells the name. `knows x` says that the thing `x` carries the name, and `seen x` that `x`
lies where somebody can find it who doesn't know the name. A thing with both tells the name (`Told`): a message on a
public channel, an atom in a public space.

* **Private until told** (`Interaction.private_until_told`): as long as nothing told the name, a firing of somebody who
  doesn't know it uses nothing that carries it, and makes nothing that carries it. So who gets to know the name was told
  before (`Interaction.told_before`), and by somebody who knew it (`Interaction.told_by_one_who_knew`). This is `Finds`,
  and `Spends` for what tells the name (`Controls.private_needs_finds`, `Controls.private_needs_spends`).
* Whoever **doesn't know** the name is bound in two ways (`Uninformed`). If he uses something that carries it, then he
  also uses something that tells it. And he doesn't make up the name. The law needs both, and nothing else of him
  (`uninformed_iff`). One who hears everything, or guesses, needs no telling (`Controls.unseen_needs_finding`,
  `Controls.private_needs_no_guessing`). But one who finds the name in public may use it in the same firing
  (`Controls.finds_on_the_way`).
* **A new name** is one that nothing carries: the firing that makes it excludes all that does. Then only what this
  firing made carries it (`Interaction.AsksNow.new_name`), and it is private until it is told
  (`Interaction.new_name_private`), whatever was there before. This is `AsksNow`. A name that somebody had already isn't
  new (`Controls.new_needs_asksNow`, `Controls.new_needs_excludes`).
* **Nobody else notices** (`enabled_without`): until the name is told, what somebody who doesn't know it can do is the
  same with and without the things that carry it. For this he may exclude only what he can see
  (`Controls.unnoticed_needs_asking`).

Where things lie at names, both bonds are those of scoped rules: the owner of a firing carries the names at which the
things lie that it uses (`Equivalence.OwnedBy`), and nothing made carries a name that no used thing carries
(`Equivalence.NoForge`). So a firing whose owner carries no hidden name is uninformed (`uninformed_of_owned`).

Related, in other notions: things at a restricted name can't be told apart from nothing (`Equivalence.garbage`), and
what one process learns in a run of its own stays within a closed set of names (`DynamicRun.rights_subset_closed`). Here
all processes may step.

Literature: M. S. Miller, *Robust Composition*, dissertation, Johns Hopkins University, 2006, section 9.2, on the ways
to come by a reference: by initial conditions, by parenthood, by endowment and by introduction, so that "only
connectivity begets connectivity". Here the first is the hypothesis on the start, the second is
`Interaction.AsksNow.new_name`, the third is `Uninformed.builds`, and the fourth is `Interaction.told_by_one_who_knew`.
R. Milner, J. Parrow, D. Walker, *A calculus of mobile processes, I*, Information and Computation 100(1), 1992, on new
names and how their scope grows.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.InteractionLaws

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence
    (Rule Avoids Naming OwnedBy NoForge)

universe u v w

/-! ## Who knows a name, and what tells it -/

section Notions

variable {Thing : Type v} (knows seen : Thing → Prop)

/-- **What tells the name**: a thing that carries it, where somebody can find it who doesn't know it. -/
def Told (x : Thing) : Prop := knows x ∧ seen x

/-- **A firing of somebody who doesn't know the name.** If he uses something that carries it, then he uses something
that tells it. And from things that don't carry it he makes none that does. -/
structure Uninformed (ρ : Rule Thing) : Prop where
  finds : (∃ x ∈ ρ.redex, knows x) → ∃ x ∈ ρ.redex, Told knows seen x
  builds : (∀ x ∈ ρ.redex, ¬ knows x) → ∀ x ∈ ρ.make, ¬ knows x

instance [DecidablePred knows] [DecidablePred seen] : DecidablePred (Told knows seen) :=
  fun _ => inferInstanceAs (Decidable (_ ∧ _))

variable {knows seen}

/-- He who finds only what can be seen finds it so. -/
theorem Uninformed.of_seen {ρ : Rule Thing} (finds : ∀ x ∈ ρ.redex, knows x → seen x)
    (builds : (∀ x ∈ ρ.redex, ¬ knows x) → ∀ x ∈ ρ.make, ¬ knows x) : Uninformed knows seen ρ :=
  ⟨fun ⟨x, uses, carries⟩ => ⟨x, uses, carries, finds x uses carries⟩, builds⟩

/-- Among things that don't tell the name he uses none that carries it. -/
theorem Uninformed.uses_none {ρ : Rule Thing} (who : Uninformed knows seen ρ) {M : Multiset Thing}
    (untold : ∀ x ∈ M, ¬ Told knows seen x) (there : ∀ x ∈ ρ.redex, x ∈ M) : ∀ x ∈ ρ.redex, ¬ knows x :=
  fun x uses carries =>
    let ⟨y, used, told⟩ := who.finds ⟨x, uses, carries⟩
    untold y (there y used) told

/-- **This is all that is asked of him, and no less.** A firing is uninformed exactly if, wherever the name isn't told
and the firing is possible, it uses nothing that carries the name and makes nothing that carries it. -/
theorem uninformed_iff [DecidableEq Thing] {ρ : Rule Thing} : Uninformed knows seen ρ ↔
    ∀ M, (∀ x ∈ M, ¬ Told knows seen x) → ρ.Enabled M → (∀ x ∈ ρ.redex, ¬ knows x) ∧ ∀ x ∈ ρ.make, ¬ knows x := by
  constructor
  · intro who M untold enabled
    have none := who.uses_none untold fun x uses => Multiset.mem_of_le enabled.1 uses
    exact ⟨none, who.builds none⟩
  · intro law
    have alone : ρ.Enabled ρ.redex :=
      ⟨le_rfl, by rw [tsub_self]; exact fun x member => absurd member (Multiset.notMem_zero x)⟩
    constructor
    · rintro ⟨x, uses, carries⟩
      by_contra none
      push Not at none
      exact (law ρ.redex none alone).1 x uses carries
    · exact fun none => (law ρ.redex (fun x uses told => none x uses told.1) alone).2

end Notions

namespace Interaction

variable {State : Type u} {Thing : Type v} {S : Interaction State Thing} {knows seen : Thing → Prop}

/-! ## Private until told -/

section Private

variable [DecidableEq Thing] [DecidablePred (Told knows seen)] {s t : State}
  {steps before after : List (Rule Thing)} {ρ : Rule Thing}

omit [DecidableEq Thing] in
/-- As long as nobody tells the name, nothing is there that tells it. -/
theorem Spends.untold (spends : S.Spends (Told knows seen)) (run : S.Run s steps t)
    (start : ∀ x ∈ S.holds s, ¬ Told knows seen x) (silent : ∀ σ ∈ steps, ¬ Makes (Told knows seen) σ) :
    ∀ x ∈ S.holds t, ¬ Told knows seen x := by
  have few := spends.run run
  rw [Multiset.countP_eq_zero.mpr start, made_eq_zero_iff.mpr silent] at few
  exact Multiset.countP_eq_zero.mp (by omega)

/-- **A name is private until it is told.** Nothing tells it at the start, and no step before `ρ` tells it. Then `ρ`, a
firing of somebody who doesn't know the name, uses nothing that carries it and makes nothing that carries it. -/
theorem private_until_told (finds : S.Finds) (spends : S.Spends (Told knows seen))
    (run : S.Run s (before ++ ρ :: after) t)
    (start : ∀ x ∈ S.holds s, ¬ Told knows seen x) (silent : ∀ σ ∈ before, ¬ Makes (Told knows seen) σ)
    (who : Uninformed knows seen ρ) : (∀ x ∈ ρ.redex, ¬ knows x) ∧ ∀ x ∈ ρ.make, ¬ knows x := by
  obtain ⟨m, first, rest⟩ := Run.append_iff.mp run
  obtain ⟨_, step, _⟩ := Run.cons_iff.mp rest
  have none := who.uses_none (spends.untold first start silent) fun x uses => finds.all_there step uses
  exact ⟨none, who.builds none⟩

/-- **Whoever gets to know the name was told before.** -/
theorem told_before (finds : S.Finds) (spends : S.Spends (Told knows seen)) (run : S.Run s (before ++ ρ :: after) t)
    (start : ∀ x ∈ S.holds s, ¬ Told knows seen x) (who : Uninformed knows seen ρ)
    (gets : ∃ x ∈ ρ.redex + ρ.make, knows x) : ∃ σ ∈ before, Makes (Told knows seen) σ := by
  by_contra silent
  push Not at silent
  obtain ⟨used, made'⟩ := private_until_told finds spends run start silent who
  obtain ⟨x, member, carries⟩ := gets
  rcases Multiset.mem_add.mp member with uses | makes
  · exact used x uses carries
  · exact made' x makes carries

/-- **And by one who knew it**, if nobody makes up the name. -/
theorem told_by_one_who_knew (finds : S.Finds) (spends : S.Spends (Told knows seen))
    (run : S.Run s (before ++ ρ :: after) t) (start : ∀ x ∈ S.holds s, ¬ Told knows seen x)
    (honest : ∀ σ ∈ before, (∀ x ∈ σ.redex, ¬ knows x) → ∀ x ∈ σ.make, ¬ knows x) (who : Uninformed knows seen ρ)
    (gets : ∃ x ∈ ρ.redex + ρ.make, knows x) :
    ∃ σ ∈ before, Makes (Told knows seen) σ ∧ ∃ x ∈ σ.redex, knows x := by
  obtain ⟨σ, member, tells⟩ := told_before finds spends run start who gets
  refine ⟨σ, member, tells, ?_⟩
  by_contra none
  push Not at none
  obtain ⟨x, makes, carries, _⟩ := tells
  exact honest σ member none x makes carries

end Private

/-! ## A new name -/

section New

variable [DecidableEq Thing] {s t : State} {before after : List (Rule Thing)} {new ρ : Rule Thing}

/-- **What carries a new name.** The firing excludes all things that carry the name. Then afterwards only what it made
carries it. -/
theorem AsksNow.new_name (asks : S.AsksNow) (spends : ∀ x, knows x → S.Spends (x = ·)) (step : S.Step s new t)
    (excludes : ∀ x, knows x → Excludes new x) {x : Thing} (there : x ∈ S.holds t) (carries : knows x) :
    x ∈ new.make := by
  have absent := asks.absent step (excludes x carries)
  have few := spends x carries step
  rw [Multiset.countP_eq_zero.mpr fun y member (same : x = y) => absent (same ▸ member)] at few
  have some_ : 0 < (S.holds t).countP (x = ·) := Multiset.countP_pos.mpr ⟨x, there, rfl⟩
  obtain ⟨_, makes, rfl⟩ := Multiset.countP_pos.mp (show 0 < new.make.countP (x = ·) by omega)
  exact makes

/-- **A new name is private until it is told**, from the firing that makes it. Nothing is asked of what was there
before. -/
theorem new_name_private [DecidablePred (Told knows seen)] (asks : S.AsksNow) (finds : S.Finds)
    (spends : ∀ x, knows x → S.Spends (x = ·)) (run : S.Run s (new :: (before ++ ρ :: after)) t)
    (excludes : ∀ x, knows x → Excludes new x)
    (silent : ∀ σ ∈ new :: before, ¬ Makes (Told knows seen) σ) (who : Uninformed knows seen ρ) :
    (∀ x ∈ ρ.redex, ¬ knows x) ∧ ∀ x ∈ ρ.make, ¬ knows x := by
  obtain ⟨m, step, rest⟩ := Run.cons_iff.mp run
  refine private_until_told finds (spends_of_each fun x told => spends x told.1) rest (fun x there told => ?_)
    (fun σ member => silent σ (List.mem_cons_of_mem _ member)) who
  exact silent new List.mem_cons_self ⟨x, asks.new_name spends step excludes there told.1, told⟩

end New

end Interaction

/-! ## Nobody else notices -/

/-- **What somebody can do who doesn't know the name** is the same with and without the things that carry it, as long as
none of them tells it. If he uses none of these things, then he excludes only those that can be seen. -/
theorem enabled_without {Thing : Type v} [DecidableEq Thing] {knows seen : Thing → Prop} [DecidablePred knows]
    {M : Multiset Thing} (untold : ∀ x ∈ M, ¬ Told knows seen x) {ρ : Rule Thing} (who : Uninformed knows seen ρ)
    (asks : (∀ x ∈ ρ.redex, ¬ knows x) → ∀ x, ρ.closed x = true → knows x → seen x) :
    ρ.Enabled M ↔ ρ.Enabled (M.filter (¬ knows ·)) := by
  constructor
  · rintro ⟨needs, avoids⟩
    have none := who.uses_none untold fun x uses => Multiset.mem_of_le needs uses
    exact ⟨Multiset.le_filter.mpr ⟨needs, none⟩, fun x member =>
      avoids x (Multiset.mem_of_le (tsub_le_tsub_right (Multiset.filter_le _ _) _) member)⟩
  · rintro ⟨needs, avoids⟩
    refine ⟨needs.trans (Multiset.filter_le _ _), fun x member => ?_⟩
    have there : x ∈ M := Multiset.mem_of_le (Multiset.sub_le_self _ _) member
    by_cases carries : knows x
    · have none : ∀ y ∈ ρ.redex, ¬ knows y := fun y uses => (Multiset.mem_filter.mp (Multiset.mem_of_le needs uses)).2
      exact Bool.eq_false_of_not_eq_true fun closes => untold x there ⟨carries, asks none x closes carries⟩
    · refine avoids x ?_
      rw [← Multiset.count_pos, Multiset.count_sub] at member ⊢
      rwa [Multiset.count_filter_of_pos (p := fun x => ¬ knows x) carries]

/-! ## Things that lie at names -/

section Places

variable {Thing : Type v} {N : Type w} (nm : Naming Thing N) (hidden : N → Prop)

/-- The thing carries a hidden name. -/
def Carries (x : Thing) : Prop := ∃ n, hidden n ∧ nm.mentions x n

/-- The thing lies at a name that isn't hidden. -/
def InTheOpen (x : Thing) : Prop := ¬ hidden (nm.loc x)

variable {nm hidden}

/-- **Who carries no hidden name is uninformed.** The owner of a firing reaches only what lies at names that he carries,
and the firing makes up no name. -/
theorem uninformed_of_owned {ρ : Rule Thing} {owner : Thing} (owned : OwnedBy nm ρ owner) (honest : NoForge nm ρ)
    (stranger : ¬ Carries nm hidden owner) : Uninformed (Carries nm hidden) (InTheOpen nm hidden) ρ :=
  .of_seen (fun x uses _ inside => stranger ⟨_, inside, owned.uses x uses⟩) fun none x makes ⟨n, inside, carries⟩ =>
    let ⟨y, uses, carried⟩ := honest x makes n carries
    none y uses ⟨n, inside, carried⟩

/-- And he excludes only what lies in the open. -/
theorem asks_of_owned {ρ : Rule Thing} {owner : Thing} (owned : OwnedBy nm ρ owner)
    (stranger : ¬ Carries nm hidden owner) : ∀ x, ρ.closed x = true → Carries nm hidden x → InTheOpen nm hidden x :=
  fun x closes _ inside => stranger ⟨_, inside, owned.closed x closes⟩

end Places

/-! ## What happens without the conditions -/

namespace Controls

open Interaction

/-- Somebody who will make a name, somebody who has it, a stranger, and what they do. -/
inductive Talk where
  | maker
  | owner
  | stranger
  | inside
  | outside
  | greeting
  | friend
  | guest
  deriving DecidableEq

open Talk

/-- The owner has the name, `inside` is a message at it, `outside` a message in public with the name in it, and a friend
is a stranger who has got it. -/
def hasName : Talk → Bool
  | owner | inside | outside | friend => true
  | _ => false

/-- The two messages in public. -/
def inPublic : Talk → Bool
  | outside | greeting => true
  | _ => false

abbrev Has (x : Talk) : Prop := hasName x = true

abbrev Public (x : Talk) : Prop := inPublic x = true

/-- The owner leaves a message at the name. -/
def whispers : Rule Talk := ⟨{owner}, {}, {inside}, fun _ => false⟩

/-- The owner sends the name in public. -/
def tells : Rule Talk := ⟨{owner}, {}, {outside}, fun _ => false⟩

/-- The owner sends something in public, without the name. -/
def greets : Rule Talk := ⟨{owner}, {}, {greeting}, fun _ => false⟩

/-- The stranger takes the message in which the name is. -/
def learns : Rule Talk := ⟨{stranger, outside}, {}, {friend}, fun _ => false⟩

/-- The stranger takes the greeting. -/
def isGreeted : Rule Talk := ⟨{stranger, greeting}, {}, {guest}, fun _ => false⟩

theorem learns_uninformed : Uninformed Has Public learns :=
  .of_seen (by simp [learns, Rule.redex, Has, Public, hasName, inPublic]) fun none =>
    absurd rfl (none outside (by decide))

/-- **With the conditions**: as long as the owner doesn't tell the name, the stranger doesn't become a friend, in any
run of these five firings. Once told, he does. -/
theorem stranger_until_told : let rules := fun ρ => ρ ∈ [whispers, tells, greets, learns, isGreeted]
    (∀ steps t, (ofRules rules).Run {owner, stranger} steps t → tells ∉ steps → learns ∉ steps) ∧
      (ofRules rules).Run {owner, stranger} [tells, learns] {friend} := by
  intro rules
  refine ⟨fun steps t run quiet member => ?_, .cons (m := {outside, stranger}) ⟨by simp [rules], by decide, by decide⟩
    (.cons ⟨by simp [rules], by decide, by decide⟩ (.nil _))⟩
  obtain ⟨before, after, rfl⟩ := List.append_of_mem member
  obtain ⟨σ, among, x, makes, carries, open_⟩ := told_before (knows := Has) (seen := Public) (ofRules_exact rules).finds
    ((ofRules_exact rules).spends _) run (by decide) learns_uninformed ⟨outside, by decide, rfl⟩
  have rule : rules σ := (ofRules_follows rules).run run σ (List.mem_append_left _ among)
  have other : σ ≠ tells := fun same => quiet (List.mem_append_left _ (same ▸ among))
  simp only [rules, List.mem_cons, List.not_mem_nil, or_false] at rule
  rcases rule with rfl | rfl | rfl | rfl | rfl
  · obtain rfl := Multiset.mem_singleton.mp makes; cases open_
  · exact other rfl
  · obtain rfl := Multiset.mem_singleton.mp makes; cases carries
  · obtain rfl := Multiset.mem_singleton.mp makes; cases open_
  · obtain rfl := Multiset.mem_singleton.mp makes; cases carries

/-- A stranger reads the message in which the name is, and leaves it. -/
def remembers : Rule Talk := ⟨{stranger}, {outside}, {friend}, fun _ => false⟩

/-- A stranger finds the name in public and, in the same firing, what is said at it. -/
def findsBoth : Rule Talk := ⟨{stranger, outside, inside}, {}, {friend}, fun _ => false⟩

/-- **He may use what he finds on the way.** This firing uses something that can't be seen, but also what tells the
name. So it is that of somebody who doesn't know the name before. -/
theorem finds_on_the_way : Uninformed Has Public findsBoth ∧ ¬ ∀ x ∈ findsBoth.redex, Has x → Public x :=
  ⟨⟨fun _ => ⟨outside, by decide, rfl, rfl⟩, fun none => absurd rfl (none outside (by decide))⟩,
    fun seen => absurd (seen inside (by decide) rfl) (by decide)⟩

theorem remembers_uninformed : Uninformed Has Public remembers :=
  .of_seen (by simp [remembers, Rule.redex, Has, Public, hasName, inPublic]) fun none =>
    absurd rfl (none outside (by decide))

/-- **Without `Finds`**: where nobody looks whether what is read is there, the stranger reads a message that was never
sent. -/
theorem private_needs_finds : ∃ S : Interaction (Multiset Talk) Talk, S.AsksNow ∧ (∀ x, S.Spends (x = ·)) ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.Run {owner, stranger} [remembers] {owner, friend} :=
  have meets := fromMemory_meets (rules := fun _ : Rule Talk => True)
  ⟨fromMemory fun _ => True, meets.2.2.1, fun _ => (meets.1 _).1, fun _ => (meets.1 _).2,
    .cons ⟨trivial, by decide, by decide, by decide⟩ (.nil _)⟩

/-- **Without `Spends`**: the owner whispers, and a message with the name appears in public that nobody sent. -/
theorem private_needs_spends : ∃ S : Interaction (Multiset Talk) Talk, S.FindsEach ∧ S.AsksNow ∧
    (∀ x, S.Leaves (x = ·)) ∧ S.Run {owner, stranger} [whispers, learns] {friend, inside, outside} ∧
      ¬ Makes (Told Has Public) whispers :=
  have meets := repeating_meets (rules := fun _ : Rule Talk => True) fun _ => {outside}
  ⟨repeating (fun _ => True) fun _ => {outside}, meets.2.2.1, meets.2.2.2.1, fun _ => meets.2.1 _,
    .cons (m := {stranger, inside, outside}) ⟨trivial, by decide, by decide⟩
      (.cons ⟨trivial, by decide, by decide⟩ (.nil _)), by simp [Makes, whispers, Told, Public, inPublic]⟩

/-- Every firing on bags of these things. -/
abbrev talks : Interaction (Multiset Talk) Talk := ofRules fun _ => True

/-- A stranger hears what is said at a name that he doesn't know. -/
def overhears : Rule Talk := ⟨{stranger, inside}, {}, {friend}, fun _ => false⟩

/-- **Who finds what can't be seen** needs no telling: one who hears everything, wherever it is said. -/
theorem unseen_needs_finding : talks.Run {owner, stranger} [whispers, overhears] {friend} ∧
    ¬ Makes (Told Has Public) whispers ∧ ((∀ x ∈ overhears.redex, ¬ Has x) → ∀ x ∈ overhears.make, ¬ Has x) :=
  ⟨.cons (m := {inside, stranger}) ⟨trivial, by decide, by decide⟩ (.cons ⟨trivial, by decide, by decide⟩ (.nil _)),
    by simp [Makes, whispers, Told, Public, inPublic], fun none => absurd rfl (none inside (by decide))⟩

/-- A stranger makes up the name. -/
def guesses : Rule Talk := ⟨{stranger}, {}, {friend}, fun _ => false⟩

/-- **Who makes up the name** needs no telling either. So a name must be such that nobody guesses it. -/
theorem private_needs_no_guessing : talks.Run {owner, stranger} [guesses] {owner, friend} ∧
    ∀ x ∈ guesses.redex, Has x → Public x :=
  ⟨.cons ⟨trivial, by decide, by decide⟩ (.nil _), by simp [guesses, Rule.redex, Has, hasName]⟩

/-- Somebody makes a name that nobody has. -/
def makesNew : Rule Talk := ⟨{maker}, {}, {owner}, hasName⟩

theorem makesNew_excludes : ∀ x, Has x → Excludes makesNew x := fun x has =>
  ⟨has, fun member => by
    obtain rfl := Multiset.mem_singleton.mp
      (show x ∈ ({maker} : Multiset Talk) by simpa [makesNew, Rule.redex] using member)
    cases has⟩

/-- **Without `AsksNow`**: somebody has the name already, and an old look at who is there didn't find him. -/
theorem new_needs_asksNow : ∃ S : Interaction (Multiset Talk × Multiset Talk) Talk, S.FindsEach ∧
    (∀ x, S.Spends (x = ·)) ∧ (∀ x, S.Leaves (x = ·)) ∧ ∃ s t, S.Step s makesNew t ∧ friend ∈ S.holds t ∧
      friend ∉ makesNew.make :=
  have meets := outOfDate_meets (rules := fun _ : Rule Talk => True)
  ⟨outOfDate fun _ => True, meets.2.1, fun _ => (meets.1 _).1, fun _ => (meets.1 _).2, ({maker}, {maker, friend}),
    ({maker}, {owner, friend}), Or.inr ⟨trivial, by decide, Or.inl (by decide), by decide⟩, by decide, by decide⟩

/-- **A name that is handed out without a look** may be somebody's already. -/
theorem new_needs_excludes : ∃ ρ : Rule Talk, ρ.take = makesNew.take ∧ ρ.make = makesNew.make ∧
    talks.Step {maker, friend} ρ {owner, friend} :=
  ⟨{ makesNew with closed := fun _ => false }, rfl, rfl, trivial, by decide, by decide⟩

/-- A stranger goes on only if nothing is said at the name. -/
def listens : Rule Talk := ⟨{stranger}, {}, {guest}, fun x => decide (x = inside)⟩

/-- **Who excludes what he can't see** notices it: he can't go on with the message at the name, and he can without. -/
theorem unnoticed_needs_asking : (∀ x ∈ ({stranger, inside} : Multiset Talk), ¬ Told Has Public x) ∧
    (∀ x ∈ listens.redex, Has x → Public x) ∧ ¬ listens.Enabled {stranger, inside} ∧
      listens.Enabled (({stranger, inside} : Multiset Talk).filter (¬ Has ·)) :=
  ⟨by decide, by simp [listens, Rule.redex, Has, hasName], by decide, by decide⟩

/-- **And who finds only what he can see and asks for nothing** doesn't notice: the greeting is there or not, whatever
is said at the name. -/
theorem unnoticed (more : Multiset Talk) (untold : ∀ x ∈ more, Has x ∧ ¬ Public x) :
    isGreeted.Enabled ({stranger, greeting} + more) ∧ ¬ isGreeted.Enabled ({stranger} + more) := by
  have who : Uninformed Has Public isGreeted :=
    .of_seen (by simp [isGreeted, Rule.redex, Has, Public, hasName, inPublic]) fun _ =>
      by simp [isGreeted, Has, hasName]
  have rest : more.filter (¬ Has ·) = 0 := Multiset.filter_eq_nil.mpr fun x member not => not (untold x member).1
  have told : ∀ M : Multiset Talk, (∀ x ∈ M, ¬ Told Has Public x) → ∀ x ∈ M + more, ¬ Told Has Public x :=
    fun M none x member => (Multiset.mem_add.mp member).elim (none x) fun there both => (untold x there).2 both.2
  constructor
  · rw [enabled_without (told _ (by decide)) who (fun _ _ no => by cases no), Multiset.filter_add, rest]
    decide
  · rw [enabled_without (told _ (by decide)) who (fun _ _ no => by cases no), Multiset.filter_add, rest]
    decide

end Controls

#print axioms uninformed_iff
#print axioms Interaction.private_until_told
#print axioms Interaction.told_before
#print axioms Interaction.told_by_one_who_knew
#print axioms Interaction.AsksNow.new_name
#print axioms Interaction.new_name_private
#print axioms enabled_without
#print axioms uninformed_of_owned
#print axioms Controls.stranger_until_told
#print axioms Controls.finds_on_the_way
#print axioms Controls.private_needs_finds
#print axioms Controls.private_needs_spends
#print axioms Controls.unseen_needs_finding
#print axioms Controls.private_needs_no_guessing
#print axioms Controls.new_needs_asksNow
#print axioms Controls.new_needs_excludes
#print axioms Controls.unnoticed_needs_asking
#print axioms Controls.unnoticed

end Mettapedia.GSLT.Coordination.InteractionLaws
