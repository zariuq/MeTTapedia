module

public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences
public import Mettapedia.GSLT.Causality.HistoryPolicy

/-!
# Which histories survive a change of rules

A system can keep a record: beside its state, the names of the rules that have fired so far, one after the other
(`Book.recorded`). For a theory whose steps carry events this is its history theory, `Causality.HistoryMonad.history`,
and some of the events make a theory just as some of the rules do (`only`, `history_multiStep_iff`).

## Exactly those that use shared rules only

A history of the old theory is one of the new theory exactly if each rule that it names is there
(`survives_iff`; for events, `history_survives_iff`). So the histories that two theories have in common are the
histories of the rules that they have in common (`recorded_inter_iff`). That is why the shared rules are the right
middle of a change. For states alone it is not so: two theories may make the same step by rules with different names
(`Twins`). In the category of theories: the shared rules are the pullback of the two theories over all rules exactly if
a step that both make is made by a rule of both (`inter_isPullback_iff`), and with a record this is always so
(`recorded_isPullback`).

The record takes no part in what happens (`forgetRecord_covers`). What it adds is that the past can be spoken of: "no
answer without a question" is a property of a state with its record, and after a change it is checked like every other
invariant, for the added rules (`Recheck`).

## The log of a system that was changed while it ran

Before the change the old rules have written it, and after the change the new ones go on writing behind that.

* The new theory can replay the whole log, from the same start, exactly if what was written before the change names only
  rules that are still there (`replay_iff`). To replay every log one has to keep all rules that were ever in force.
* A log that cannot be replayed can sometimes be translated: when each old rule has a fixed word of new rules that does
  the same wherever the old one could fire (`migrate`). That is the case when a rule is renamed, or split.

## Literature

M. Abadi and L. Lamport, *The existence of refinement mappings*, Theoretical Computer Science 82(2), 1991, add to a
system a variable that only records what has happened, and call it a history variable.
-/

@[expose] public section

set_option autoImplicit false

open CategoryTheory

namespace Mettapedia.GSLT.Dynamics.RuleChange

open Mettapedia.GSLT.IndexedOperational
open Mettapedia.GSLT.Causality.HistoryMonad
open Mettapedia.GSLT.Causality.HistoryPolicy (guarded)

universe u v

namespace Book

/-! ## A record beside the state -/

section Record

variable {Rule : Type u} {State : Type v} (fires : Book Rule State)

/-- **The rules that keep a record**: each writes its name behind those that are there. -/
def recorded : Book Rule (State × FreeMonoid Rule) := fun r x y => fires r x.1 y.1 ∧ y.2 = x.2 * FreeMonoid.of r

/-- From one state to another by the rules of this list, one after the other. -/
def Along : List Rule → State → State → Prop
  | [], s, t => s = t
  | r :: w, s, t => ∃ m, fires r s m ∧ Along w m t

variable {fires} {A B C : Set Rule} {s m t : State} {v w : FreeMonoid Rule} {x y : State × FreeMonoid Rule}

theorem along_append {l k : List Rule} : fires.Along (l ++ k) s t ↔ ∃ m, fires.Along l s m ∧ fires.Along k m t := by
  induction l generalizing s with
  | nil => exact ⟨fun h => ⟨s, rfl, h⟩, fun ⟨_, same, h⟩ => (show s = _ from same) ▸ h⟩
  | cons r l ih =>
      constructor
      · rintro ⟨a, fired, rest⟩
        obtain ⟨m, first, second⟩ := ih.mp rest
        exact ⟨m, ⟨a, fired, first⟩, second⟩
      · rintro ⟨m, ⟨a, fired, first⟩, second⟩
        exact ⟨a, fired, ih.mpr ⟨m, first, second⟩⟩

/-- **What a recorded run is**: a word of rules of the theory, which lead from the one state to the other. -/
theorem recorded_reach_iff : fires.recorded.Reach A x y ↔
    ∃ w : FreeMonoid Rule, y.2 = x.2 * w ∧ (∀ r ∈ w.toList, r ∈ A) ∧ fires.Along w.toList x.1 y.1 := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨1, (mul_one _).symm, fun r inOne => (List.not_mem_nil inOne).elim, rfl⟩
    | tail _ step ih =>
        obtain ⟨r, inA, fired, written⟩ := step
        obtain ⟨w, before, all, along⟩ := ih
        refine ⟨w * FreeMonoid.of r, by rw [written, before, mul_assoc], fun r' inW => ?_, ?_⟩
        · exact (List.mem_append.mp inW).elim (all r') fun last => List.mem_singleton.mp last ▸ inA
        · exact along_append.mpr ⟨_, along, _, fired, rfl⟩
  · rintro ⟨w, written, all, along⟩
    obtain ⟨s, v⟩ := x
    obtain ⟨t, u⟩ := y
    obtain rfl : u = v * w := written
    have run : ∀ (l : List Rule) (s : State) (v : FreeMonoid Rule), (∀ r ∈ l, r ∈ A) → fires.Along l s t →
        fires.recorded.Reach A (s, v) (t, v * FreeMonoid.ofList l) := by
      intro l
      induction l with
      | nil => exact fun s v _ along => (show s = t from along) ▸ (mul_one v).symm ▸ .refl
      | cons r l ih =>
          rintro s v all ⟨m, fired, rest⟩
          have := ih m (v * FreeMonoid.of r) (fun r' inL => all r' (List.mem_cons_of_mem _ inL)) rest
          rw [mul_assoc, ← FreeMonoid.ofList_cons] at this
          exact .head ⟨r, all r List.mem_cons_self, fired, rfl⟩ this
    exact run w.toList s v all along

/-- **A history survives a change exactly if each rule that it names is there afterwards.** -/
theorem survives_iff (run : fires.recorded.Reach A (s, v) (t, v * w)) :
    fires.recorded.Reach B (s, v) (t, v * w) ↔ ∀ r ∈ w.toList, r ∈ B := by
  obtain ⟨w', same, -, along⟩ := recorded_reach_iff.mp run
  obtain rfl : w = w' := mul_left_cancel same
  constructor
  · intro run'
    obtain ⟨w', same, all, -⟩ := recorded_reach_iff.mp run'
    obtain rfl : w = w' := mul_left_cancel same
    exact all
  · exact fun all => recorded_reach_iff.mpr ⟨w, rfl, all, along⟩

/-- The histories of the shared rules are those of the old theory that name shared rules only. -/
theorem shared_history_iff (c : Change A B) : fires.recorded.Reach c.shared (s, v) (t, v * w) ↔
    fires.recorded.Reach A (s, v) (t, v * w) ∧ ∀ r ∈ w.toList, r ∈ c.shared :=
  ⟨fun run => ⟨Reach.mono c.old run, (survives_iff run).mp run⟩, fun ⟨run, all⟩ => (survives_iff run).mpr all⟩

/-- **The histories that two theories have in common** are the histories of the rules that they have in common. -/
theorem recorded_inter_iff :
    fires.recorded.Reach (A ∩ B) x y ↔ fires.recorded.Reach A x y ∧ fires.recorded.Reach B x y := by
  refine ⟨fun run => ⟨Reach.mono Set.inter_subset_left run, Reach.mono Set.inter_subset_right run⟩, ?_⟩
  rintro ⟨first, second⟩
  obtain ⟨w, written, all, along⟩ := recorded_reach_iff.mp first
  obtain ⟨w', written', all', -⟩ := recorded_reach_iff.mp second
  obtain rfl : w = w' := mul_left_cancel (written.symm.trans written')
  exact recorded_reach_iff.mpr ⟨w, written, fun r inW => ⟨all r inW, all' r inW⟩, along⟩

/-- The record does not change what can happen. -/
theorem reach_iff_exists_record : fires.Reach A s t ↔ ∃ w, fires.recorded.Reach A (s, v) (t, v * w) := by
  constructor
  · intro run
    induction run with
    | refl => exact ⟨1, (mul_one v).symm ▸ .refl⟩
    | tail _ step ih =>
        obtain ⟨r, inA, fired⟩ := step
        obtain ⟨w, before⟩ := ih
        exact ⟨w * FreeMonoid.of r, before.tail ⟨r, inA, fired, (mul_assoc _ _ _).symm⟩⟩
  · rintro ⟨w, run⟩
    exact run.lift (p := fires.Step A) Prod.fst fun _ _ ⟨r, inA, fired, _⟩ => ⟨r, inA, fired⟩

/-! ## The log of a system that was changed while it ran -/

/-- **The new theory can replay the log**, from the same start, exactly if what was written before the change names only
rules that are still there. -/
theorem replay_iff (before : fires.recorded.Reach A (s, 1) (m, v)) (after : fires.recorded.Reach B (m, v) (t, w)) :
    fires.recorded.Reach B (s, 1) (t, w) ↔ ∀ r ∈ v.toList, r ∈ B := by
  obtain ⟨u, rfl, all, -⟩ := recorded_reach_iff.mp after
  have both : fires.recorded.Reach (A ∪ B) (s, 1) (t, 1 * (v * u)) :=
    (Reach.mono Set.subset_union_left before).trans (Reach.mono Set.subset_union_right after)
  refine (survives_iff both).trans ⟨fun h r inV => h r (List.mem_append.mpr (.inl inV)), fun h r inW => ?_⟩
  exact (List.mem_append.mp inW).elim (h r) (all r)

/-- **A log can be translated**, when each old rule `r` has a word `f r` of new rules that does the same, wherever `r`
could fire. -/
theorem migrate (f : Rule → FreeMonoid Rule) (known : ∀ r ∈ A, ∀ r' ∈ (f r).toList, r' ∈ B)
    (does : ∀ r ∈ A, ∀ s t, fires r s t → fires.Along (f r).toList s t)
    (run : fires.recorded.Reach A x y) :
    fires.recorded.Reach B (x.1, FreeMonoid.lift f x.2) (y.1, FreeMonoid.lift f y.2) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih =>
      obtain ⟨r, inA, fired, written⟩ := step
      refine ih.trans (recorded_reach_iff.mpr ⟨f r, ?_, known r inA, does r inA _ _ fired⟩)
      rw [written, map_mul, FreeMonoid.lift_eval_of]

end Record

/-! ## What two theories have in common -/

section Pullback

variable {Rule : Type u} {State : Type v} {fires : Book Rule State} {A B C : Set Rule}

/-- **The shared rules are all that two theories have in common**, as a pullback of theories over a third one that has
the rules of both, exactly if each step that both make is made by a rule of both. -/
theorem inter_isPullback_iff (left : A ⊆ C) (right : B ⊆ C) :
    IsPullback (fires.incl (Set.inter_subset_left : A ∩ B ⊆ A)) (fires.incl (Set.inter_subset_right : A ∩ B ⊆ B))
      (fires.incl left) (fires.incl right) ↔
      ∀ s t, fires.Step A s t → fires.Step B s t → fires.Step (A ∩ B) s t := by
  constructor
  · intro square s t first second
    let pairs := pairs_isPullback (fires.incl left) (fires.incl right)
    let back := square.lift _ _ pairs.w
    have same : ∀ p, back.mapTerm p = p.1.1 := fun p =>
      congrFun (congrArg OperationalTranslation.mapTerm (square.lift_fst _ _ pairs.w)) p
    let at_ (x : State) : (relatedPairs (OneImage (fires.incl left) (fires.incl right))).Term := ⟨(x, x), rfl⟩
    have step : (fires.theory (A ∩ B)).theory.Step (back.mapTerm (at_ s)) (back.mapTerm (at_ t)) :=
      back.mapStep ⟨first, second⟩
    rwa [same, same] at step
  · intro common
    refine ⟨⟨rfl⟩, ⟨Limits.PullbackCone.IsLimit.mk _ (fun cone => ⟨cone.fst.mapTerm, cone.fst.mapEquiv, fun step => ?_⟩)
      (fun cone => OperationalTranslation.ext rfl) (fun cone => ?_) (fun cone back first _ => ?_)⟩⟩
    · have same : cone.fst.mapTerm = cone.snd.mapTerm := congrArg OperationalTranslation.mapTerm cone.condition
      exact common _ _ (cone.fst.mapStep step) (same ▸ cone.snd.mapStep step)
    · have same : cone.fst.mapTerm = cone.snd.mapTerm := congrArg OperationalTranslation.mapTerm cone.condition
      exact OperationalTranslation.ext same
    · have same : back.mapTerm = cone.fst.mapTerm := congrArg OperationalTranslation.mapTerm first
      exact OperationalTranslation.ext same

/-- **With a record this is always so**: the step tells which rule has fired. -/
theorem recorded_isPullback (left : A ⊆ C) (right : B ⊆ C) :
    IsPullback (fires.recorded.incl (Set.inter_subset_left : A ∩ B ⊆ A))
      (fires.recorded.incl (Set.inter_subset_right : A ∩ B ⊆ B)) (fires.recorded.incl left)
      (fires.recorded.incl right) := by
  refine (inter_isPullback_iff left right).mpr ?_
  rintro x y ⟨r, inA, fired, written⟩ ⟨r', inB, -, written'⟩
  obtain rfl : r = r' := FreeMonoid.of_injective (mul_left_cancel (written.symm.trans written'))
  exact ⟨r, ⟨inA, inB⟩, fired, written⟩

end Pullback

section Forget

variable {Rule State : Type u} (fires : Book Rule State) (A : Set Rule)

/-- Forget the record. -/
def forgetRecord : fires.recorded.theory A ⟶ fires.theory A :=
  ⟨Prod.fst, congrArg Prod.fst, fun ⟨r, inA, fired, _⟩ => ⟨r, inA, fired⟩⟩

/-- **The record takes no part in what happens**: to forget it covers. So every statement about states holds with the
record exactly if it holds without. -/
theorem forgetRecord_covers : covers (fires.forgetRecord A) := by
  rintro ⟨s, v⟩ t ⟨r, inA, fired⟩
  exact ⟨(t, v * FreeMonoid.of r), ⟨r, inA, fired, rfl⟩, rfl⟩

end Forget

end Book

/-! ## Theories whose steps carry events -/

section Events

variable {S : GSLT.{u}} {E : Type v} (labels : EventLabels S E)

/-- **Events as rules**: the rule of an event makes the steps that carry it. -/
def ofEvents : Book E S.Term := fun e s t => labels.labelled s t e

/-- **The theory of some of the events**: the steps that carry one of them. The equations stay as they are. -/
def only (A : Set E) : GSLT.{u} where
  Term := S.Term
  equations := S.equations
  rewrites s t := ∃ e ∈ A, labels.labelled s t e
  rewrites_resp_left same step := by
    obtain ⟨e, inA, carries⟩ := step
    obtain ⟨t', carries', same'⟩ := labels.resp_left same carries
    exact ⟨t', ⟨e, inA, carries'⟩, same'⟩
  rewrites_resp_right step same := by
    obtain ⟨e, inA, carries⟩ := step
    exact ⟨e, inA, labels.resp_right carries same⟩

/-- Its steps carry the events that they had. -/
def onlyLabels (A : Set E) : EventLabels (only labels A) E where
  labelled s t e := e ∈ A ∧ labels.labelled s t e
  sound h := ⟨_, h.1, h.2⟩
  resp_left same h := by
    obtain ⟨t', carries, same'⟩ := labels.resp_left same h.2
    exact ⟨t', ⟨h.1, carries⟩, same'⟩
  resp_right h same := ⟨h.1, labels.resp_right h.2 same⟩

theorem onlyLabels_total (A : Set E) : (onlyLabels labels A).Total := fun ⟨e, inA, carries⟩ => ⟨e, inA, carries⟩

variable {labels} {A B : Set E} {s t : S.Term} {w : FreeMonoid E} {x y : S.Term × FreeMonoid E}

/-- The runs of this theory are the runs of these rules. -/
theorem only_multiStep_iff : (only labels A).MultiStep s t ↔ (ofEvents labels).Reach A s t :=
  Meredith.multiStep_iff_reflTransGen _ _ _

/-- **The histories of a theory with events are the recorded runs of its rules.** -/
theorem history_multiStep_iff :
    (history (onlyLabels labels A)).MultiStep x y ↔ (ofEvents labels).recorded.Reach A x y := by
  have same : (history (onlyLabels labels A)).Step = (ofEvents labels).recorded.Step A := by
    funext x y
    refine propext ((history_step_iff _).trans ⟨?_, ?_⟩)
    · rintro ⟨e, ⟨inA, carries⟩, written⟩
      exact ⟨e, inA, carries, written⟩
    · rintro ⟨e, inA, carries, written⟩
      exact ⟨e, ⟨inA, carries⟩, written⟩
  refine (Meredith.multiStep_iff_reflTransGen _ _ _).trans ?_
  change Relation.ReflTransGen (history (onlyLabels labels A)).Step x y ↔ _
  rw [same]
  exact Iff.rfl

/-- **Exactly the histories survive whose events are all in the new theory.** -/
theorem history_survives_iff (past : (history (onlyLabels labels A)).MultiStep (s, 1) (t, w)) :
    (history (onlyLabels labels B)).MultiStep (s, 1) (t, w) ↔ ∀ e ∈ w.toList, e ∈ B :=
  history_multiStep_iff.trans (Book.survives_iff (v := 1) (w := w) (history_multiStep_iff.mp past))

/-- The same when the last state may be replaced by an equal one. -/
theorem history_survives_closure_iff (past : (history (onlyLabels labels A)).closure.Step (s, 1) (t, w)) :
    (history (onlyLabels labels B)).closure.Step (s, 1) (t, w) ↔ ∀ e ∈ w.toList, e ∈ B := by
  obtain ⟨⟨t', w'⟩, run, same, rfl⟩ := past
  constructor
  · rintro ⟨⟨t'', w''⟩, run', -, rfl⟩
    exact (history_survives_iff run').mp run'
  · exact fun all => ⟨(t', w'), (history_survives_iff run).mpr all, same, rfl⟩

/-- **What two theories have in common** are the histories of the events that they have in common. -/
theorem history_inter_iff : (history (onlyLabels labels (A ∩ B))).MultiStep x y ↔
    (history (onlyLabels labels A)).MultiStep x y ∧ (history (onlyLabels labels B)).MultiStep x y := by
  simp only [history_multiStep_iff, Book.recorded_inter_iff]

/-- **A set of rules is a policy** that looks only at the name of the event, not at the state and not at the past. -/
theorem guarded_iff : guarded labels (fun _ e _ => e ∈ A) x y ↔ (ofEvents labels).recorded.Step A x y :=
  ⟨fun ⟨e, carries, written, inA⟩ => ⟨e, inA, carries, written⟩,
    fun ⟨e, inA, carries, written⟩ => ⟨e, carries, written, inA⟩⟩

/-- The rules of a book are the events of its theory. -/
def ofRules {Rule : Type u} {State : Type v} (fires : Book Rule State) :
    EventLabels (fires.theory Set.univ).theory Rule where
  labelled s t r := fires r s t
  sound fired := ⟨_, trivial, fired⟩
  resp_left same fired := ⟨_, (show _ = _ from same) ▸ fired, rfl⟩
  resp_right fired same := (show _ = _ from same) ▸ fired

theorem ofEvents_ofRules {Rule : Type u} {State : Type v} (fires : Book Rule State) :
    ofEvents (ofRules fires) = fires := rfl

end Events

/-! ## Example: two names for one step -/

namespace Twins

/-- Two rules that do the same: they lead from `0` to `1`. -/
def twin : Book Bool ℕ := fun _ s t => s = 0 ∧ t = 1

/-- **One rule in the place of its twin.** At every state the steps are the same, so no modal statement tells the two
theories apart. But they share no rule, and no history survives except the empty one. -/
theorem same_steps_no_history : twin.SameSteps {true} {false} (fun _ => True) ∧
    twin.recorded.Reach {true} (0, 1) (1, FreeMonoid.of true) ∧
      ¬ twin.recorded.Reach {false} (0, 1) (1, FreeMonoid.of true) := by
  have run : twin.recorded.Reach {true} (0, 1) (1, FreeMonoid.of true) := .single ⟨true, rfl, ⟨rfl, rfl⟩, rfl⟩
  refine ⟨fun s _ t => ⟨by simp [Book.Step, twin], fun _ => trivial⟩, run, fun run' => ?_⟩
  exact absurd ((Book.survives_iff (v := 1) run).mp run' true (List.mem_singleton_self _)) (by simp)

/-- **The shared rules are not all that they have in common**: they share a step, and no rule. -/
theorem not_isPullback : ¬ IsPullback (twin.incl (Set.inter_subset_left : ({true} ∩ {false} : Set Bool) ⊆ {true}))
    (twin.incl (Set.inter_subset_right : ({true} ∩ {false} : Set Bool) ⊆ {false}))
    (twin.incl (Set.subset_univ {true})) (twin.incl (Set.subset_univ {false})) := by
  intro square
  obtain ⟨r, ⟨isTrue, isFalse⟩, -⟩ := (Book.inter_isPullback_iff _ _).mp square 0 1 ⟨true, rfl, rfl, rfl⟩
    ⟨false, rfl, rfl, rfl⟩
  exact absurd (isTrue.symm.trans isFalse) (by simp)

/-- **But each log can be translated**: write the other name. -/
theorem translated {x y : ℕ × FreeMonoid Bool} (run : twin.recorded.Reach {true} x y) :
    twin.recorded.Reach {false} (x.1, FreeMonoid.map not x.2) (y.1, FreeMonoid.map not y.2) := by
  rw [← FreeMonoid.lift_of_comp_eq_map]
  refine Book.migrate _ ?_ ?_ run
  · rintro r rfl r' inWord
    exact List.mem_singleton.mp inWord
  · rintro r rfl s t fired
    exact ⟨t, fired, rfl⟩

end Twins

#print axioms Book.survives_iff
#print axioms Book.recorded_inter_iff
#print axioms Book.replay_iff
#print axioms Book.migrate
#print axioms Book.inter_isPullback_iff
#print axioms Book.recorded_isPullback
#print axioms history_survives_iff
#print axioms history_survives_closure_iff
#print axioms Twins.not_isPullback

end Mettapedia.GSLT.Dynamics.RuleChange
