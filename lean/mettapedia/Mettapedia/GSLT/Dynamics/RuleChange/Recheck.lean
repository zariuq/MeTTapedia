module

public import Mettapedia.GSLT.Dynamics.RuleChange.Books
public import Mathlib.SetTheory.Ordinal.Rank

/-!
# What has to be checked again after a change of rules

A proof about a theory uses the rules in two manners. It **fires** some of them: "this can happen: fire this rule, then
that one". Or it **goes through all** of them: "whichever rule fires, this still holds". After a change, what was fired
may be gone, and what is gone through may have grown. So the first kind of proof must look at the removed rules that it
fires, and the second kind at the added rules. Nothing else needs a second look.

| the statement | its proof for the old theory | to check for the new one | |
|---|---|---|---|
| `Never` | an invariant, which every rule keeps | the added rules keep it | `never_after` |
| `Eventually` | a measure, which every rule lowers, and at each state before the goal a rule that can fire | (i) the added rules lower it; (ii) where no shared rule can fire and a removed one could, an added one can | `eventually_after` |
| `Can` | a run | each firing of a removed rule in the run can be made up for by a run of the new theory | `can_of_repaired` |

## Nothing less is enough

* `Never`. The new theory stays in the invariant from each of its states exactly if the added rules keep it
  (`never_leaves_iff`). From one given state it stays there exactly if they keep it at the states that the new theory
  gets to (`never_leaves_from_iff`). Whoever will not look at the shared rules again, and only knows that they keep the
  invariant, has to check the added rules on all of it, whatever the starting state (`keeps_of_unseen`).
* `Eventually`. Condition (ii) is necessary (`goesOn_of_eventually`). Condition (i) can be weakened: the added rules may
  leave the measure as it is, if on their own they come to an end (`eventually_after_of_ends`). And then nothing less is
  enough for somebody who only knows of the shared rules that they lower the measure (`ends_of_unseen_iff`).
* `Can`. All statements of this kind are kept, at all states, exactly if each firing of a removed rule has a run in the
  new theory (`can_kept_iff`). For one goal see `can_goal_kept_iff`.

Both methods are complete: what never happens has an invariant that says so (`never_iff_exists_invariant`), and what
happens in the end has a measure that says so (`eventually_iff_exists_measure`).

## The change comes while the system runs

The new theory does not start where the old one started, but where it had got to. An invariant which both keep covers
this case, because the old theory is still inside when the change comes (`never_after_running`). Two proofs that have
nothing to do with each other don't: `Controls` has two theories that are safe from the start, and a change from one to
the other that is not. What is needed is that the old invariant lies within the new one (`never_after_running_iff`). For
an invariant that the new rules keep this says that the old theory never leaves it (`kept_whenever_iff`).

No fairness is assumed. "In the end" speaks of every run, also of one that never lets some rule fire which always could.

## Literature

* Invariants, and measures that fall: R. W. Floyd, *Assigning meanings to programs*, Proceedings of Symposia in Applied
  Mathematics 19, 1967. "Nothing bad ever happens" and "something good happens in the end" for systems that go on:
  L. Lamport, *Proving the correctness of multiprocess programs*, IEEE Transactions on Software Engineering 3(2), 1977;
  B. Alpern and F. B. Schneider, *Defining liveness*, Information Processing Letters 21(4), 1985.
* The same from one description of a system to another: M. Abadi and L. Lamport, *The existence of refinement mappings*,
  Theoretical Computer Science 82(2), 1991.
* When a running program may be changed: G. Stoyle, M. Hicks, G. Bierman, P. Sewell and I. Neamtiu, *Mutatis mutandis:
  safe and predictable dynamic software updating*, ACM Transactions on Programming Languages and Systems 29(4), 2007.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange.Book

open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.GSLT.IndexedOperational (PathTheory)

universe u v w

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B : Set Rule} {I J P : State → Prop} {s t : State}

/-! ## Never -/

variable (fires) in
/-- **The rules in `A` keep `I`**: a firing that starts in `I` ends in `I`. -/
def Keeps (A : Set Rule) (I : State → Prop) : Prop := ∀ r ∈ A, ∀ ⦃s t⦄, fires r s t → I s → I t

theorem Keeps.reach (keeps : fires.Keeps A I) (run : fires.Reach A s t) (start : I s) : I t := by
  induction run with
  | refl => exact start
  | tail _ step ih =>
      obtain ⟨r, inA, fired⟩ := step
      exact keeps r inA fired ih

/-- **An invariant proves "never".** -/
theorem never_of_keeps (keeps : fires.Keeps A I) (start : I s) (excludes : ∀ t, I t → ¬ P t) : fires.Never A P s :=
  fun t run => excludes t (keeps.reach run start)

/-- What never happens has an invariant that says so: the states that can be reached. -/
theorem never_iff_exists_invariant :
    fires.Never A P s ↔ ∃ I : State → Prop, I s ∧ fires.Keeps A I ∧ ∀ t, I t → ¬ P t :=
  ⟨fun never => ⟨fires.Reach A s, .refl, fun r inA _ _ fired run => run.tail ⟨r, inA, fired⟩, never⟩,
    fun ⟨_, start, keeps, excludes⟩ => never_of_keeps keeps start excludes⟩

/-- **To check: the added rules.** An invariant of the old theory is one of the new theory exactly if the added rules
keep it. Shared rules need no second look, and removed ones cannot hurt. -/
theorem keeps_new_iff (c : Change A B) (old : fires.Keeps A I) : fires.Keeps B I ↔ fires.Keeps c.added I := by
  refine ⟨fun new r isNew => new r isNew.1, fun added r inB => ?_⟩
  by_cases stays : r ∈ c.shared
  · exact old r (c.old stays)
  · exact added r ⟨inB, stays⟩

/-- **"Never" after a change**: the invariant that proved it for the old theory proves it for the new one, as soon as
the added rules keep it. -/
theorem never_after (c : Change A B) (old : fires.Keeps A I) (added : fires.Keeps c.added I) (start : I s)
    (excludes : ∀ t, I t → ¬ P t) : fires.Never B P s :=
  never_of_keeps ((keeps_new_iff c old).mpr added) start excludes

/-- **The change may come at any time**: it is enough that the invariant held when the old theory started. -/
theorem never_after_running (c : Change A B) (old : fires.Keeps A I) (added : fires.Keeps c.added I) {start : State}
    (holds : I start) (ran : fires.Reach A start s) (excludes : ∀ t, I t → ¬ P t) : fires.Never B P s :=
  never_after c old added (old.reach ran holds) excludes

/-- **Nothing less is enough**, over all states of the invariant. -/
theorem never_leaves_iff (c : Change A B) (old : fires.Keeps A I) :
    (∀ s, I s → fires.Never B (fun t => ¬ I t) s) ↔ fires.Keeps c.added I := by
  constructor
  · intro stays r isNew s t fired inside
    exact not_not.mp (stays s inside t (.single ⟨r, isNew.1, fired⟩))
  · exact fun added s inside => never_after c old added inside fun _ h => not_not.mpr h

/-- **From one starting state**, the added rules have to keep the invariant at the states that the new theory gets to. -/
theorem never_leaves_from_iff (c : Change A B) (old : fires.Keeps A I) (start : I s) :
    fires.Never B (fun t => ¬ I t) s ↔
      ∀ m, fires.Reach B s m → I m → ∀ r ∈ c.added, ∀ t, fires r m t → I t := by
  constructor
  · intro stays m run _ r isNew t fired
    exact not_not.mp (stays t (run.tail ⟨r, isNew.1, fired⟩))
  · intro added t run
    refine not_not.mpr ?_
    induction run with
    | refl => exact start
    | @tail m t before step ih =>
        rcases c.step_new_iff.mp step with ⟨r, stays, fired⟩ | ⟨r, isNew, fired⟩
        · exact old r (c.old stays) fired ih
        · exact added m before ih r isNew t fired

/-- **Without a second look at the shared rules, nothing less is enough**, whatever the starting state. Suppose that all
that is known of the shared rules, here `R`, is that they keep `I`. The added rules `N` are safe beside all such `R`
exactly if they keep `I` everywhere. -/
theorem keeps_of_unseen (N : State → State → Prop) (start : I s) :
    (∀ R : State → State → Prop, (∀ a b, R a b → I a → I b) →
      ∀ t, Relation.ReflTransGen (fun a b => R a b ∨ N a b) s t → I t) ↔ ∀ a b, N a b → I a → I b := by
  constructor
  · intro safe a b new inside
    exact safe (fun x y => x = s ∧ y = a) (fun _ _ h _ => h.2 ▸ inside) b (.tail (.single (.inl ⟨rfl, rfl⟩)) (.inr new))
  · intro added R shared t run
    induction run with
    | refl => exact start
    | tail _ step ih => exact step.elim (fun h => shared _ _ h ih) (fun h => added _ _ h ih)

/-- **A change that comes while the system runs**, in general: wherever the old theory has got to from `s`, the new one
never reaches `P` from there. This is so exactly if the old theory has an invariant and the new one has another that
contains the first and excludes `P`. -/
theorem never_after_running_iff : (∀ m, fires.Reach A s m → fires.Never B P m) ↔
    ∃ I J : State → Prop, I s ∧ fires.Keeps A I ∧ (∀ t, I t → J t) ∧ fires.Keeps B J ∧ ∀ t, J t → ¬ P t := by
  constructor
  · intro safe
    refine ⟨fires.Reach A s, fun t => ∃ m, fires.Reach A s m ∧ fires.Reach B m t, .refl,
      fun r inA _ _ fired run => run.tail ⟨r, inA, fired⟩, fun t run => ⟨t, run, .refl⟩, ?_, ?_⟩
    · rintro r inB a b fired ⟨m, first, second⟩
      exact ⟨m, first, second.tail ⟨r, inB, fired⟩⟩
    · rintro t ⟨m, first, second⟩
      exact safe m first t second
  · rintro ⟨I, J, start, keepsI, within, keepsJ, excludes⟩ m run
    exact never_of_keeps keepsJ (within m (keepsI.reach run start)) excludes

/-- **If the new rules keep `J`**, then the new theory stays in `J`, whenever the change comes, exactly if the old theory
never leaves `J`. So the old theory has to respect the invariant of the new one already, before the change. -/
theorem kept_whenever_iff (new : fires.Keeps B J) :
    (∀ m, fires.Reach A s m → fires.Never B (fun t => ¬ J t) m) ↔ fires.Never A (fun t => ¬ J t) s :=
  ⟨fun safe m run => safe m run m .refl, fun never => never_after_running_iff.mpr
    ⟨fires.Reach A s, J, .refl, fun r inA _ _ fired run => run.tail ⟨r, inA, fired⟩,
      fun m run => not_not.mp (never m run), new, fun _ inside => not_not.mpr inside⟩⟩

/-! ## In the end -/

section Measures

variable {W : Type w} [Preorder W] {μ : State → W}

variable (fires) in
/-- **The rules in `A` lower `μ`**: a firing from a state in `I` where `P` does not hold yet stays in `I`, and the
measure falls. -/
def Lowers (A : Set Rule) (I P : State → Prop) (μ : State → W) : Prop :=
  ∀ r ∈ A, ∀ ⦃s t⦄, fires r s t → I s → ¬ P s → I t ∧ μ t < μ s

variable (fires) in
/-- **The theory `A` goes on** until `P`: at each state in `I` where `P` does not hold yet, some rule can fire. -/
def GoesOn (A : Set Rule) (I P : State → Prop) : Prop := ∀ ⦃s⦄, I s → ¬ P s → ∃ t, fires.Step A s t

variable (fires) in
/-- **The rules in `A` come to an end** before `P`, from `s`: no run goes on for ever without getting to `P`. It may get
stuck. -/
def Ends (A : Set Rule) (P : State → Prop) (s : State) : Prop := Acc (fun t s => ¬ P s ∧ fires.Step A s t) s

/-- **A measure proves "in the end".** -/
theorem eventually_of_lowers [WellFoundedLT W] (lowers : fires.Lowers A I P μ) (goes : fires.GoesOn A I P)
    (start : I s) : fires.Eventually A P s := by
  suffices all : ∀ w, ∀ s, μ s = w → I s → fires.Eventually A P s from all _ s rfl start
  intro w
  induction w using WellFoundedLT.induction with
  | ind w ih =>
      rintro s rfl start
      by_cases done : P s
      · exact .hit done
      · refine .progress (goes start done) fun t step => ?_
        obtain ⟨r, inA, fired⟩ := step
        obtain ⟨inside, falls⟩ := lowers r inA fired start done
        exact ih _ falls t rfl inside

/-- **To refute "in the end"**: states without `P` in which the theory is stuck, or can stay for one more step. -/
theorem not_eventually_of_trap (J : State → Prop) (missing : ∀ s, J s → ¬ P s)
    (stays : ∀ s, J s → (∀ t, ¬ fires.Step A s t) ∨ ∃ t, fires.Step A s t ∧ J t) (start : J s) :
    ¬ fires.Eventually A P s := by
  intro must
  induction must with
  | hit holds => exact missing _ start holds
  | progress enabled _ ih =>
      rcases stays _ start with stuck | ⟨t, step, inside⟩
      · obtain ⟨t, step⟩ := enabled
        exact stuck t step
      · exact ih t step inside

/-- What happens in the end has a measure that says so. -/
theorem eventually_iff_exists_measure : fires.Eventually A P s ↔
    ∃ (I : State → Prop) (μ : State → Ordinal.{v}), I s ∧ fires.Lowers A I P μ ∧ fires.GoesOn A I P := by
  constructor
  · intro must
    have ends : ∀ x, fires.Eventually A P x → Acc (fun t s => ¬ P s ∧ fires.Step A s t) x := fun x h =>
      ((InevitableObservation.characterization x).mp h).1
    classical
    refine ⟨fires.Eventually A P,
      fun x => if h : Acc (fun t s => ¬ P s ∧ fires.Step A s t) x then h.rank else 0, must, ?_, ?_⟩
    · intro r inA x y fired inside missing
      have next : fires.Eventually A P y := InevitableObservation.next inside ⟨missing, r, inA, fired⟩
      refine ⟨next, ?_⟩
      simp only [ends x inside, ends y next, dite_true]
      exact Acc.rank_lt_of_rel (ends x inside) ⟨missing, r, inA, fired⟩
    · intro x inside missing
      cases inside with
      | hit holds => exact (missing holds).elim
      | progress enabled _ => exact enabled
  · rintro ⟨I, μ, start, lowers, goes⟩
    exact eventually_of_lowers lowers goes start

/-- **To check (i)**: the added rules lower the measure. -/
theorem lowers_new_iff (c : Change A B) (old : fires.Lowers A I P μ) :
    fires.Lowers B I P μ ↔ fires.Lowers c.added I P μ := by
  refine ⟨fun new r isNew => new r isNew.1, fun added r inB => ?_⟩
  by_cases stays : r ∈ c.shared
  · exact old r (c.old stays)
  · exact added r ⟨inB, stays⟩

/-- **To check (ii)**: where a removed rule could fire and no shared one can, an added one can. At the other states the
old proof still holds. -/
theorem goesOn_new_iff (c : Change A B) (old : fires.GoesOn A I P) : fires.GoesOn B I P ↔
    ∀ ⦃s⦄, I s → ¬ P s → (∃ t, fires.Step c.removed s t) → (∀ t, ¬ fires.Step c.shared s t) →
      ∃ t, fires.Step c.added s t := by
  constructor
  · intro goes s inside missing _ stuck
    obtain ⟨t, step⟩ := goes inside missing
    exact ⟨t, (c.step_new_iff.mp step).resolve_left (stuck t)⟩
  · intro check s inside missing
    by_cases stuck : ∀ t, ¬ fires.Step c.shared s t
    · obtain ⟨t, step⟩ := old inside missing
      obtain ⟨t', step'⟩ := check inside missing ⟨t, (c.step_old_iff.mp step).resolve_left (stuck t)⟩ stuck
      exact ⟨t', c.step_new_iff.mpr (.inr step')⟩
    · obtain ⟨t, step⟩ := not_forall_not.mp stuck
      exact ⟨t, c.step_new_iff.mpr (.inl step)⟩

/-- **"In the end" after a change**: the measure that proved it for the old theory proves it for the new one, if (i) the
added rules lower it, and (ii) the new theory goes on, too. -/
theorem eventually_after [WellFoundedLT W] (c : Change A B) (old : fires.Lowers A I P μ)
    (added : fires.Lowers c.added I P μ) (goes : fires.GoesOn B I P) (start : I s) : fires.Eventually B P s :=
  eventually_of_lowers ((lowers_new_iff c old).mpr added) goes start

/-- **The change may come at any time** before `P` has happened. -/
theorem eventually_after_running [WellFoundedLT W] (c : Change A B) (old : fires.Lowers A I P μ)
    (added : fires.Lowers c.added I P μ) (goes : fires.GoesOn B I P) {start : State} (holds : I start)
    (ran : Relation.ReflTransGen (fun a b => ¬ P a ∧ fires.Step A a b) start s) : fires.Eventually B P s := by
  refine eventually_after c old added goes ?_
  induction ran with
  | refl => exact holds
  | tail _ step ih =>
      obtain ⟨missing, r, inA, fired⟩ := step
      exact (old r inA fired ih missing).1

/-- **Condition (ii) is necessary**, whatever the measure. -/
theorem goesOn_of_eventually (all : ∀ s, I s → fires.Eventually B P s) : fires.GoesOn B I P := by
  intro s inside missing
  cases all s inside with
  | hit holds => exact (missing holds).elim
  | progress enabled _ => exact enabled

/-- Two relations take turns. The first lowers the measure, the second never raises it and comes to an end by itself.
Then their union comes to an end. -/
theorem acc_of_turns [WellFoundedLT W] {R N : State → State → Prop}
    (inside : ∀ a b, R a b ∨ N a b → I a → ¬ P a → I b) (falls : ∀ a b, R a b → I a → ¬ P a → μ b < μ a)
    (notUp : ∀ a b, N a b → I a → ¬ P a → μ b ≤ μ a) (ends : ∀ a, I a → Acc (fun b a => ¬ P a ∧ N a b) a) (start : I s) :
    Acc (fun b a => ¬ P a ∧ (R a b ∨ N a b)) s := by
  suffices all : ∀ w, ∀ s, μ s ≤ w → I s → Acc (fun b a => ¬ P a ∧ (R a b ∨ N a b)) s from all _ s le_rfl start
  intro w
  induction w using WellFoundedLT.induction with
  | ind w outer =>
      intro s below start
      have turn := ends s start
      induction turn with
      | intro s _ inner =>
          refine .intro s fun t step => ?_
          have there := inside s t step.2 start step.1
          rcases step.2 with shared | new
          · exact outer _ ((falls s t shared start step.1).trans_le below) t le_rfl there
          · exact inner t ⟨step.1, new⟩ ((notUp s t new start step.1).trans below) there

/-- **"In the end" after a change, with less to check**: the added rules may leave the measure as it is, if on their own
they come to an end. -/
theorem eventually_after_of_ends [WellFoundedLT W] (c : Change A B) (old : fires.Lowers A I P μ)
    (notUp : ∀ r ∈ c.added, ∀ ⦃s t⦄, fires r s t → I s → ¬ P s → I t ∧ μ t ≤ μ s)
    (ends : ∀ s, I s → fires.Ends c.added P s) (goes : fires.GoesOn B I P) (start : I s) : fires.Eventually B P s := by
  have inside : ∀ a b, fires.Step c.shared a b ∨ fires.Step c.added a b → I a → ¬ P a → I b := by
    rintro a b (⟨r, stays, fired⟩ | ⟨r, isNew, fired⟩) inA missing
    · exact (old r (c.old stays) fired inA missing).1
    · exact (notUp r isNew fired inA missing).1
  have all := acc_of_turns (I := I) (P := P) (μ := μ) (R := fires.Step c.shared) (N := fires.Step c.added) inside
    (fun a b ⟨r, stays, fired⟩ inA missing => (old r (c.old stays) fired inA missing).2)
    (fun a b ⟨r, isNew, fired⟩ inA missing => (notUp r isNew fired inA missing).2) ends start
  refine (InevitableObservation.characterization s).mpr
    ⟨Subrelation.accessible (fun {_ _} h => ⟨h.1, c.step_new_iff.mp h.2⟩) all, fun z run missing => goes ?_ missing⟩
  clear all missing
  induction run with
  | refl => exact start
  | tail _ step ih => exact inside _ _ (c.step_new_iff.mp step.2) ih step.1

end Measures

/-- **Without a second look at the shared rules, nothing less is enough.** Suppose that all that is known of the shared
rules, here `R`, is that they lower the measure before `P`. The added rules `N` come to an end beside all such `R` exactly
if they never raise the measure before `P` and come to an end on their own. -/
theorem ends_of_unseen_iff {W : Type w} [LinearOrder W] [WellFoundedLT W] {μ : State → W} (N : State → State → Prop) :
    (∀ R : State → State → Prop, (∀ a b, R a b → ¬ P a → μ b < μ a) →
      ∀ s, Acc (fun b a => ¬ P a ∧ (R a b ∨ N a b)) s) ↔
      (∀ a b, N a b → ¬ P a → ¬ P b → μ b ≤ μ a) ∧ ∀ s, Acc (fun b a => ¬ P a ∧ N a b) s := by
  constructor
  · intro all
    refine ⟨fun a b new missing missing' => ?_, fun s => ?_⟩
    · by_contra rises
      have loop := all (fun x y => x = b ∧ y = a) (fun _ _ h _ => h.1 ▸ h.2 ▸ not_le.mp rises) a
      have none : ∀ x, Acc (fun y x => ¬ P x ∧ (x = b ∧ y = a ∨ N x y)) x → ¬ (x = a ∨ x = b) := by
        intro x ends
        induction ends with
        | intro x _ ih =>
            intro among
            rcases among with same | same
            · exact ih b ⟨same ▸ missing, .inr (same ▸ new)⟩ (.inr rfl)
            · exact ih a ⟨same ▸ missing', .inl ⟨same, rfl⟩⟩ (.inl rfl)
      exact none a loop (.inl rfl)
    · exact Subrelation.accessible (fun {_ _} h => ⟨h.1, .inr h.2⟩)
        (all (fun _ _ => False) (fun _ _ h => h.elim) s)
  · rintro ⟨notUp, ends⟩ R falls s
    by_cases done : P s
    · exact .intro s fun _ h => (h.1 done).elim
    · -- the last step, into `P`, may raise the measure: cut it off, and put it back at the end
      have cut : Acc (fun b a => ¬ P a ∧ ((R a b ∧ ¬ P b) ∨ (N a b ∧ ¬ P b))) s :=
        acc_of_turns (I := fun _ => True) (μ := μ) (fun _ _ _ _ _ => trivial) (fun a b h _ m => falls a b h.1 m)
          (fun a b h _ m => notUp a b h.1 m h.2)
          (fun a _ => Subrelation.accessible (fun {_ _} h => ⟨h.1, h.2.1⟩) (ends a)) trivial
      induction cut with
      | intro s _ ih =>
          refine .intro s fun t step => ?_
          by_cases arrived : P t
          · exact .intro t fun _ h => (h.1 arrived).elim
          · exact ih t ⟨step.1, step.2.imp (⟨·, arrived⟩) (⟨·, arrived⟩)⟩ arrived

/-! ## Can -/

/-- **"Can" is kept entirely**, for every goal and at every state, **exactly if each firing of a removed rule has a run
in the new theory.** -/
theorem can_kept_iff (c : Change A B) : (∀ P s, fires.Can A P s → fires.Can B P s) ↔
    ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Reach B s t := by
  constructor
  · intro kept r goes s t fired
    obtain ⟨_, run, rfl⟩ := kept (· = t) s ⟨t, .single ⟨r, goes.1, fired⟩, rfl⟩
    exact run
  · rintro replaced P s ⟨t, run, holds⟩
    refine ⟨t, ?_, holds⟩
    clear holds
    induction run with
    | refl => exact .refl
    | tail _ step ih =>
        rcases c.step_old_iff.mp step with ⟨r, stays, fired⟩ | ⟨r, goes, fired⟩
        · exact ih.tail ⟨r, c.new stays, fired⟩
        · exact ih.trans (replaced r goes _ _ fired)

/-- The same with maps: "can" is kept entirely exactly if the identity on states is a map that carries a step to a run. -/
theorem can_kept_iff_runMap : (∀ P s, fires.Can A P s → fires.Can B P s) ↔
    ∃ f : (⟨(fires.theory A).theory⟩ : PathTheory) ⟶ ⟨(fires.theory B).theory⟩, f.mapTerm = id := by
  rw [exists_runMap_iff, can_kept_iff ⟨∅, Set.empty_subset _, Set.empty_subset _⟩]
  constructor
  · rintro replaced s t ⟨r, inA, fired⟩
    exact replaced r ⟨inA, Set.notMem_empty r⟩ s t fired
  · exact fun runs r goes s t fired => runs s t ⟨r, goes.1, fired⟩

/-- **For one goal** it is enough that the new theory can still reach the goal from where a removed rule used to help. -/
theorem can_goal_kept_iff (c : Change A B) (P : State → Prop) : (∀ s, fires.Can A P s → fires.Can B P s) ↔
    ∀ r ∈ c.removed, ∀ s t, fires r s t → fires.Can A P t → fires.Can B P t → fires.Can B P s := by
  constructor
  · rintro kept r goes s t fired ⟨u, run, holds⟩ _
    exact kept s ⟨u, .head ⟨r, goes.1, fired⟩ run, holds⟩
  · rintro replaced s ⟨u, run, holds⟩
    induction run using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨u, .refl, holds⟩
    | head step rest ih =>
        rcases c.step_old_iff.mp step with ⟨r, stays, fired⟩ | ⟨r, goes, fired⟩
        · obtain ⟨x, run', holds'⟩ := ih
          exact ⟨x, .head ⟨r, c.new stays, fired⟩ run', holds'⟩
        · exact replaced r goes _ _ fired ⟨u, rest, holds⟩ ih

/-- **For one run**: go along it, and look only at the steps that a removed rule made. Where each of them has a run in the
new theory, so has the whole. -/
theorem can_of_repaired (c : Change A B) (run : Relation.ReflTransGen
      (fun a b => fires.Step c.shared a b ∨ fires.Step c.removed a b ∧ fires.Reach B a b) s t) : fires.Reach B s t := by
  induction run with
  | refl => exact .refl
  | tail _ step ih =>
      rcases step with ⟨r, stays, fired⟩ | ⟨_, instead⟩
      · exact ih.tail ⟨r, c.new stays, fired⟩
      · exact ih.trans instead

#print axioms never_after
#print axioms never_leaves_from_iff
#print axioms keeps_of_unseen
#print axioms never_after_running_iff
#print axioms kept_whenever_iff
#print axioms eventually_iff_exists_measure
#print axioms eventually_after
#print axioms goesOn_new_iff
#print axioms eventually_after_of_ends
#print axioms ends_of_unseen_iff
#print axioms can_kept_iff
#print axioms can_goal_kept_iff

end Mettapedia.GSLT.Dynamics.RuleChange.Book
