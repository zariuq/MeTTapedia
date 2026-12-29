module

public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences

/-!
# When a change can change the judge

Something checks each change before it is made: a person who reads it, a set of tests, a proof checker. Call it the
judge. In a system that changes itself the judge is a part of the system, and so a change can replace it, too. Suppose
that each change has to be accepted by the judge in force, that is, by the old one. Which part of the checking can be
changed then, and what does this keep?

A **version** is all that a change can replace, the rules and the judge. `accepts v w` says that the version `v`, while
it is in force, accepts that `w` takes its place, and `Later accepts v w` that `w` can come after `v` in this way.

## The answer

* **A property of the versions is kept for ever exactly if it has a standard that no change touches**: a set of versions
  that have the property, `v` among them, each of which accepts only versions from this set (`kept_for_ever_iff`). So it
  is not enough that the judge looks at the new rules. It has to look at the new judge, and ask what that one will
  accept.
* **The plainest standard is the judge in force itself.** It accepts only judges that accept no more than it does.
  Exactly then it would itself have accepted everything that will ever come after it (`vouches_iff`). What it
  guarantees, it guarantees for ever (`guaranteed_for_ever`). Every judge can be given this rule (`careful`).

Under this rule all of the checking can be changed, as long as it doesn't accept more: another method with the same
verdicts, a faster one, a closer look, one more test.

**The price** is that what the first judge refuses never comes (`refused_for_ever`). If it was wrong there, the system
cannot mend this by itself. And a judge that accepts nothing accepts no more than any other. The rule lets it come, and
after it nothing is changed any more (`no_more_changes`). To make a judge more lenient one has to say what the judge is
there for, and to look whether the new one still sees to that (`Tests.fewer_tests`).

That a new judge accepts no more can't be found out by trying it. It has to be such that one can read it off: a list
that got shorter, tests that are all still there.

## What goes wrong otherwise

* **The old judge looks at the new rules only.** The first change replaces the judge, and the second one can do anything
  (`Tests.first_the_tests_then_the_program`).
* **It lets the new judge be a little more lenient.** That one does the same, and so on: in small steps one gets
  everywhere (`a_little_more_each_time`, and `Drift.everywhere_in_small_steps`).
* **The new judge decides about its own coming.** Then a single change is enough, if it brings its own judge along
  (`Tests.with_its_own_tests`).

So the judge that counts is the one that was there before the change. First it judges, and then the new one is in force.
`Languages.MeTTa.PrimeComparisons.Atlas.StagedSelfModification` has the same order for a call that changes the rules by
which it is itself judged: without it the call may have no meaning at all.

## In a running system

`versions` is the running system with its judge: a rule of the version in force fires, or this version is replaced by
one that it accepts. An invariant is kept for ever if the judge looks at two things: the added rules keep it, and the
new judge accepts no more (`never_judged`). An example is a list of rules that may be added, if the list itself may
only become shorter. Then exactly the rules that keep the invariant may be on it (`Lists.never_with_list_iff`).

What the judge says rests on what it sees. For this see `Untouched`, and for a judge that is made of rules of the system
itself `OwnJudge`.

## Literature

* Systems that change themselves when they have a proof that it is better: J. Schmidhuber, *Gödel machines:
  self-referential universal problem solvers making provably optimal self-improvements*, arXiv:cs/0309048, 2003. In the
  library: `UniversalAI.GodelMachine`.
* To accept only what one can prove has a limit here. Suppose that the new judge accepts what it can prove, in the same
  theory as the old one. To trust it on that ground the old one would have to prove that all that its own theory proves
  is true, and by Löb's theorem a consistent theory that is strong enough doesn't. This is discussed by E. Yudkowsky and
  M. Herreshoff, *Tiling agents for self-modifying AI, and the Löbian obstacle*, draft, 2013. The rule "accept no more
  than I do" asks for less: it compares the two judges and doesn't say that either is right.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange

universe u v w

namespace Judge

variable {Version : Type u} (accepts : Version → Version → Prop)

/-- **What can come after a version**, each time accepted by the one that is in force. The version itself is counted. -/
abbrev Later : Version → Version → Prop := Relation.ReflTransGen accepts

variable {accepts} {v w x : Version} {P : Version → Prop}

/-- **A property is kept for ever exactly if it has a standard that no change touches.** -/
theorem kept_for_ever_iff : (∀ w, Later accepts v w → P w) ↔
    ∃ Standard : Set Version, v ∈ Standard ∧ (∀ w ∈ Standard, P w) ∧
      ∀ w ∈ Standard, ∀ x, accepts w x → x ∈ Standard := by
  constructor
  · exact fun kept => ⟨{w | Later accepts v w}, .refl, kept, fun _ later _ accepted => later.tail accepted⟩
  · rintro ⟨Standard, start, has, closed⟩ w later
    refine has w ?_
    induction later with
    | refl => exact start
    | tail _ accepted ih => exact closed _ ih _ accepted

/-! ## The judge in force as the standard -/

/-- **A judge would itself accept all that will ever come after it exactly if whoever it accepts accepts no more than it
does.** -/
theorem vouches_iff : (∀ w, Relation.TransGen accepts v w → accepts v w) ↔
    ∀ w, accepts v w → ∀ x, accepts w x → accepts v x := by
  constructor
  · exact fun vouches w first x second => vouches x (.tail (.single first) second)
  · intro noMore w later
    induction later with
    | single accepted => exact accepted
    | tail _ accepted ih => exact noMore _ ih _ accepted

/-- **What the judge guarantees of the versions that it accepts, it guarantees for ever.** -/
theorem guaranteed_for_ever (noMore : ∀ w, accepts v w → ∀ x, accepts w x → accepts v x) (now : P v)
    (guarantees : ∀ w, accepts v w → P w) (later : Later accepts v w) : P w := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp later with rfl | later
  · exact now
  · exact guarantees w (vouches_iff.mpr noMore w later)

/-- **The price**: what this judge refuses never comes. -/
theorem refused_for_ever (noMore : ∀ w, accepts v w → ∀ x, accepts w x → accepts v x) (refused : ¬ accepts v x) :
    ¬ Relation.TransGen accepts v x := fun later => refused (vouches_iff.mpr noMore x later)

/-- After a judge that accepts nothing, nothing is changed any more. -/
theorem no_more_changes (nothing : ∀ x, ¬ accepts v x) (later : Later accepts v w) : w = v := by
  rcases Relation.ReflTransGen.cases_head later with same | ⟨x, accepted, _⟩
  · exact same.symm
  · exact (nothing x accepted).elim

variable (accepts) in
/-- **The same judge, that now looks at the new judge, too**: it accepts what it accepted before, unless the new judge
would accept more than it does. -/
def careful (v w : Version) : Prop := accepts v w ∧ ∀ x, accepts w x → accepts v x

/-- **All that comes after it now is something that it would have accepted itself.** -/
theorem careful_vouches (later : Relation.TransGen (careful accepts) v w) : careful accepts v w := by
  refine vouches_iff.mpr (fun w first x second => ?_) w later
  exact ⟨first.2 x second.1, fun y accepted => first.2 y (second.2 y accepted)⟩

/-- A judge with a limit, that accepts each judge whose limit is at most by one higher. -/
def lenient (limit next : ℕ) : Prop := next ≤ limit + 1

/-- **A little more each time.** The judge with the limit `0` refuses the one with the limit `2`. But after some
changes, each of them accepted, every limit can be in force. -/
theorem a_little_more_each_time : ¬ lenient 0 2 ∧ ∀ limit, Later lenient 0 limit := by
  refine ⟨by simp [lenient], fun limit => ?_⟩
  induction limit with
  | zero => exact .refl
  | succ limit ih => exact ih.tail (le_refl (limit + 1))

/-! ## Tests as a judge -/

namespace Tests

variable {Program : Type u} {Test : Type v} (passes : Program → Set Test) {c d : Program} {T U : Set Test}

/-- **The old tests are run on the new program.** A version is a program with its tests. -/
def runsOld (v w : Program × Set Test) : Prop := v.2 ⊆ passes w.1

/-- The new tests are run on the new program. -/
def runsNew (_ w : Program × Set Test) : Prop := w.2 ⊆ passes w.1

variable {passes}

/-- **First the tests, then the program.** If only the new program is looked at, and not the new tests, two changes lead
from any version that passes its tests to any program. -/
theorem first_the_tests_then_the_program (now : T ⊆ passes c) (d : Program) :
    Later (runsOld passes) (c, T) (d, ∅) :=
  .tail (b := (c, ∅)) (.single now) (Set.empty_subset _)

/-- **With its own tests.** If the new tests are run and not the old ones, one change is enough. -/
theorem with_its_own_tests (v : Program × Set Test) (d : Program) : runsNew passes v (d, ∅) := Set.empty_subset _

/-- **What the careful judge asks for**: the new program passes the old tests, and whatever passes the new tests passes
the old ones, too. To keep the old tests is one way to see to that. -/
theorem careful_iff : careful (runsOld passes) (c, T) (d, U) ↔
    T ⊆ passes d ∧ ∀ e, U ⊆ passes e → T ⊆ passes e :=
  and_congr_right fun _ => ⟨fun noMore e all => noMore (e, ∅) all, fun noMore x => noMore x.1⟩

theorem careful_of_more (runs : T ⊆ passes d) (all : T ⊆ U) : careful (runsOld passes) (c, T) (d, U) :=
  careful_iff.mpr ⟨runs, fun _ => all.trans⟩

/-- **Then the first tests are passed for ever.** -/
theorem first_tests_for_ever (now : T ⊆ passes c) (later : Later (careful (runsOld passes)) (c, T) (d, U)) :
    T ⊆ passes d := by
  rcases Relation.reflTransGen_iff_eq_or_transGen.mp later with same | later
  · cases same
    exact now
  · exact (careful_iff.mp (careful_vouches later)).1

/-- **Fewer tests, or others, more lenient ones**, if somebody has said what they are there for. The tests are to show
that the program is `Good`. The old ones are run, and the new ones have to show it as well. Then the program is good for
ever. -/
theorem fewer_tests {Good : Program → Prop} (shows : ∀ e, T ⊆ passes e → Good e) (now : T ⊆ passes c)
    (later : Later (fun v w => runsOld passes v w ∧ ∀ e, w.2 ⊆ passes e → Good e) (c, T) (d, U)) : Good d := by
  refine (kept_for_ever_iff (P := fun w => Good w.1)).mpr ⟨{w | Good w.1 ∧ ∀ e, w.2 ⊆ passes e → Good e},
    ⟨shows c now, shows⟩, fun _ inside => inside.1, ?_⟩ (d, U) later
  rintro w ⟨-, shows'⟩ x ⟨runs, next⟩
  exact ⟨shows' x.1 runs, next⟩

end Tests

/-! ## In a running system -/

section Running

variable {Rule : Type v} {State : Type w} (fires : Book Rule State) (rules : Version → Set Rule)

variable (accepts) in
/-- **A running system and its judge.** The state holds the version in force beside the state proper. A rule of this
version fires, or the version is replaced by one that it accepts. -/
def versions : Book Move (Version × State)
  | .fire, x, y => x.1 = y.1 ∧ fires.Step (rules x.1) x.2 y.2
  | .change, x, y => x.2 = y.2 ∧ accepts x.1 y.1

/-- The system in which the judge is always the same (`evolving`) is the one whose versions are only sets of rules. -/
theorem versions_eq_evolving (admits : ∀ ⦃A B : Set Rule⦄, Change A B → Prop) :
    versions (fun A B => ∃ c : Change A B, admits c) fires id = evolving fires fun _ _ c _ => admits c := by
  funext move x y
  cases move <;> rfl

variable {fires rules} {I : State → Prop} {s : State}

/-- **The system keeps `I` for ever**, from each state in `I`, **exactly if the rules of every version that can come
keep it.** -/
theorem running_iff : (∀ s, I s → (versions accepts fires rules).Never Set.univ (fun x => ¬ I x.2) (v, s)) ↔
    ∀ w, Later accepts v w → fires.Keeps (rules w) I := by
  constructor
  · intro never w later r inW s t fired inside
    refine not_not.mp (never s inside (w, t) (.tail (b := (w, s)) ?_ ⟨.fire, trivial, rfl, r, inW, fired⟩))
    exact later.lift (fun w => (w, s)) fun _ _ accepted => ⟨.change, trivial, rfl, accepted⟩
  · intro keeps s start
    refine Book.never_of_keeps (I := fun x => Later accepts v x.1 ∧ I x.2) ?_ ⟨.refl, start⟩
      fun _ inside => not_not.mpr inside.2
    rintro (_ | _) - ⟨w, a⟩ ⟨x, b⟩ ⟨same, moved⟩ ⟨later, inside⟩
    · obtain rfl : w = x := same
      obtain ⟨r, inW, fired⟩ := moved
      exact ⟨later, keeps w later r inW fired inside⟩
    · obtain rfl : a = b := same
      exact ⟨later.tail moved, inside⟩

/-- **What a judge has to look at.** The rules that a change adds keep `I`, and the new judge accepts no more than the
one in force. Then the system keeps `I` for ever, whatever is changed, the judge included. -/
theorem never_judged (old : fires.Keeps (rules v) I)
    (looks : ∀ w, accepts v w → fires.Keeps (rules w \ rules v) I)
    (noMore : ∀ w, accepts v w → ∀ x, accepts w x → accepts v x) (start : I s) :
    (versions accepts fires rules).Never Set.univ (fun x => ¬ I x.2) (v, s) := by
  refine running_iff.mpr (fun w later => ?_) s start
  refine guaranteed_for_ever (P := fun w => fires.Keeps (rules w) I) noMore old (fun w accepted => ?_) later
  refine (Book.keeps_new_iff (.keepAll (rules v) (rules w)) old).mpr fun r isNew => looks w accepted r ?_
  exact ⟨isNew.1, fun inV => isNew.2 ⟨inV, isNew.1⟩⟩

end Running

/-! ## A list of rules that may be added -/

namespace Lists

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A L : Set Rule} {I : State → Prop} {s : State}

/-- **A list as a judge.** A version is a theory and the list of the rules that may be added to it. A change may add
what is on the list, and it may make the list shorter. It may take out any rule. -/
def allows (v w : Set Rule × Set Rule) : Prop := w.1 \ v.1 ⊆ v.2 ∧ w.2 ⊆ v.2

/-- Whoever a list allows allows no more. -/
theorem allows_no_more {v w x : Set Rule × Set Rule} (first : allows v w) (second : allows w x) : allows v x := by
  refine ⟨fun r ⟨inX, notInV⟩ => ?_, second.2.trans first.2⟩
  by_cases inW : r ∈ w.1
  · exact first.1 ⟨inW, notInV⟩
  · exact first.2 (second.1 ⟨inX, inW⟩)

/-- **If all rules on the list keep `I`, the system keeps it for ever**, whatever is changed, the list included. -/
theorem never_with_list (old : fires.Keeps A I) (listed : fires.Keeps L I) (start : I s) :
    (versions allows fires Prod.fst).Never Set.univ (fun x => ¬ I x.2) ((A, L), s) :=
  never_judged old (fun _ accepted r isNew => listed r (accepted.1 isNew))
    (fun _ first _ second => allows_no_more first second) start

/-- **Exactly the rules that keep `I` may be on the list.** -/
theorem never_with_list_iff (old : fires.Keeps A I) :
    (∀ s, I s → (versions allows fires Prod.fst).Never Set.univ (fun x => ¬ I x.2) ((A, L), s)) ↔ fires.Keeps L I := by
  refine ⟨fun never r listed => ?_, fun listed s start => never_with_list old listed start⟩
  refine running_iff.mp never (A ∪ L, L) (.single ⟨?_, subset_rfl⟩) r (.inr listed)
  rintro q ⟨among, notInA⟩
  exact among.resolve_left notInA

/-- **If a change may also make the list longer**, two changes lead to any theory. -/
theorem longer_list (B : Set Rule) :
    Later (fun v w : Set Rule × Set Rule => w.1 \ v.1 ⊆ v.2) (A, L) (B, L) :=
  .tail (b := (A, Set.univ)) (.single (by simp)) (Set.subset_univ _)

end Lists

end Judge

#print axioms Judge.kept_for_ever_iff
#print axioms Judge.vouches_iff
#print axioms Judge.careful_vouches
#print axioms Judge.Tests.first_tests_for_ever
#print axioms Judge.Tests.fewer_tests
#print axioms Judge.running_iff
#print axioms Judge.never_judged
#print axioms Judge.Lists.never_with_list_iff

end Mettapedia.GSLT.Dynamics.RuleChange
