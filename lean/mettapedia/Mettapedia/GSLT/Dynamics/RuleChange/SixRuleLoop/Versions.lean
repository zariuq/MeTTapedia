module

public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Behaviour
public import Mettapedia.GSLT.Dynamics.RuleChange.Judge
public import Mettapedia.GSLT.Dynamics.RuleChange.Readers
public import Mettapedia.GSLT.Dynamics.RuleChange.Settings

/-!
# The six-rule loop gets another wording, another reader, and a judge

* **Another wording.** The question to the model is put in other words, or another model is asked. No rule is changed,
  only what is answered. The loop was proved to behave for whatever answer, so it still does, whatever the wording: it
  gets the turn in the end, and it never rests without having said so (`any_wording`). Only some answer has to come
  each time (`no_answer`).
* **Another reader.** The rules are read by a new version of the interpreter, and it doesn't understand the way in which
  `note` is written. There is no error, `note` is simply not there. When a tool has returned, the result is an orphan
  (`result_unread`), and the loop never gets the turn again (`waits_unread`).
* **A judge.** Rules may be added to the loop while it runs, but only those on a list, and the list may only become
  shorter. Which rules may be on it, if the loop is never to rest without having said so? Of all the rules that come up,
  all but two: `doze` and `forget` (`good_list_iff`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop

open SixRuleLoop.Fact

/-! ## Another wording -/

/-- **The loop with a model that answers a question only with one of these replies.** To each history belongs the set of
replies that may come. -/
def withModel (replies : List Entry → Set Reply) (s t : Multiset Fact) : Prop :=
  loop.Step (core ∪ {.returns}) s t ∨
    ∃ n h r rest, r ∈ replies h ∧ s = {askModel n h} + rest ∧ t = {answer n r} + rest

theorem withModel_fewer (replies : List Entry → Set Reply) (s t : Multiset Fact) (step : withModel replies s t) :
    loop.Step (core ∪ world) s t := by
  rcases step with ⟨r, among, fired⟩ | ⟨n, h, r, rest, -, rfl, rfl⟩
  · exact ⟨r, among.imp_right fun same => .inr same, fired⟩
  · exact ⟨.answers, .inr (.inl rfl), _, _, rest, .answers n h r, rfl, rfl⟩

/-- **Whatever the wording, and whatever the model says to it**, as long as it has some reply to every question: the
loop gets the turn in the end, and it never rests without having said so. -/
theorem any_wording (replies : List Entry → Set Reply) (some : ∀ h, (replies h).Nonempty) {s : Multiset Fact}
    (honest : Honest s) : InevitableObservation.Inevitable (withModel replies) HasTurn s ∧
      ∀ t, Relation.ReflTransGen (withModel replies) s t → ¬ SilentRest t := by
  refine ⟨Book.eventually_of_fewer (withModel_fewer replies) ?_ (core_comes_back honest.1), fun t run =>
    Book.never_of_fewer (withModel_fewer replies) (Book.never_of_keeps core_honest honest fun _ inside => inside.2) run⟩
  rintro a ⟨b, r, among, fired⟩
  rcases among with old | rfl | rfl
  · exact ⟨b, .inl ⟨r, .inl old, fired⟩⟩
  · obtain ⟨_, _, rest, row, rfl, rfl⟩ := fired
    cases row with
    | answers n h _ =>
        obtain ⟨r, among⟩ := some h
        exact ⟨_, .inr ⟨n, h, r, rest, among, rfl, rfl⟩⟩
  · exact ⟨b, .inl ⟨.returns, .inr rfl, fired⟩⟩

/-- **But some answer has to come.** With a model that has none the loop waits for ever. -/
theorem no_answer : Honest {askModel 0 [], past []} ∧
    ¬ InevitableObservation.Inevitable (withModel fun _ => ∅) HasTurn {askModel 0 [], past []} := by
  refine ⟨by simp [Honest, Orderly, SilentRest, word, histories], fun must => ?_⟩
  cases must with
  | hit turns => simp [HasTurn] at turns
  | progress enabled _ =>
      obtain ⟨t, ⟨r, among, takes, makes, rest, row, same, -⟩ | ⟨_, _, _, _, none, -⟩⟩ := enabled
      · have inside : ∀ f ∈ takes, f ∈ ({askModel 0 [], past []} : Multiset Fact) := fun f taken =>
          same ▸ Multiset.mem_add.mpr (.inl taken)
        cases row <;> simp [core] at among inside
      · exact none

/-! ## Another reader -/

/-- The old reader understands each rule, however it is written. -/
def reads : Name → Option Name := some

/-- The new reader doesn't understand how `note` is written. -/
def readsAllButNote (text : Name) : Option Name := if text = .note then none else some text

theorem inForce_reads : Readers.inForce reads (core ∪ world) = core ∪ world := by
  ext r
  simp [Readers.inForce, reads]

/-- **The result of a tool is an orphan** of the change of the reader. -/
theorem result_unread (n : ℕ) (c o : String) :
    Table.Orphan Row (Readers.newReader reads readsAllButNote (core ∪ world)) (result n c o) := by
  refine Readers.unread_orphan (x := .note) (r := .note) (by simp [core]) rfl
    ⟨_, _, .note n c o [], by simp, by simp⟩ ?_ ?_
  · rintro q ⟨takes, makes, row, taken, -⟩
    cases row <;> simp at taken ⊢
  · intro y _ same
    simp only [readsAllButNote] at same
    split at same <;> simp_all

/-- **The loop never gets the turn again**, although nobody has changed a rule. -/
theorem waits_unread (n : ℕ) (c o : String) :
    loop.Never (Readers.inForce readsAllButNote (core ∪ world)) HasTurn {result n c o, past []} := by
  let onTheWay : Set Fact := {f | match f with | turn _ | askModel _ _ | answer _ _ => True | _ => False}
  have siphon : Table.Siphon Row (Readers.inForce readsAllButNote (core ∪ world)) onTheWay := by
    rintro r ⟨x, -, same⟩ takes makes row ⟨g, made, inG⟩
    have notNote : r ≠ .note := by
      simp only [readsAllButNote] at same
      split at same <;> simp_all
    cases row <;> simp [onTheWay] at notNote made inG ⊢
    all_goals subst made; exact inG
  refine Book.never_of_keeps (Table.never_comes_iff.mpr siphon) ?_ ?_
  · intro g there inG
    simp at there
    rcases there with rfl | rfl <;> exact inG
  · rintro t none ⟨m, there⟩
    exact none _ there trivial

/-! ## A judge -/

/-- All the rules but two. -/
def harmless : Set Name := {.doze, .forget}ᶜ

/-- Each of these keeps the invariant that the loop is orderly and doesn't rest silently. -/
theorem keeps_honest {L : Set Name} (good : L ⊆ harmless) : loop.Keeps L Honest := by
  refine Table.keeps_iff.mpr fun r listed takes makes row rest inside => ?_
  have := good listed
  refine honest_of_row row ?_ ?_ inside <;> cases row <;> simp [harmless, word, histories] at this ⊢

/-- **Exactly the lists without these two are good.** The loop runs with the six rules, a change may add rules that are
on the list `L`, take out any rule, and make the list shorter. Then the loop never rests without having said so,
whatever is changed, exactly if neither `doze` nor `forget` is on the list. -/
theorem good_list_iff (L : Set Name) :
    (∀ s, Honest s → (Judge.versions Judge.Lists.allows loop Prod.fst).Never Set.univ (fun x => SilentRest x.2)
      ((core ∪ world, L), s)) ↔ L ⊆ harmless := by
  constructor
  · intro never
    have bad : ∀ r ∈ L, ∀ s t, loop r s t → Honest s → ¬ SilentRest t := by
      intro r listed s t fired honest
      refine never s honest ((insert r (core ∪ world), L), t) (.tail (b := ((insert r (core ∪ world), L), s))
        (.single ⟨.change, trivial, rfl, ?_, subset_rfl⟩) ⟨.fire, trivial, rfl, r, .inl rfl, fired⟩)
      rintro q ⟨rfl | old, notOld⟩
      · exact listed
      · exact (notOld old).elim
    rintro r listed (rfl | rfl)
    · exact bad .doze listed fresh {turn .rest, number 0, past []} ⟨_, _, {number 0, past []}, .doze, rfl, rfl⟩
        fresh_honest (by simp [SilentRest])
    · exact bad .forget listed ({past [.rested]} + {turn .rest}) ({past []} + {turn .rest})
        ⟨_, _, _, .forget .rested [], rfl, rfl⟩ (by simp [Honest, Orderly, SilentRest, word, histories])
        (by simp [SilentRest])
  · exact fun good s honest x run silent =>
      (not_not.mp (Judge.Lists.never_with_list core_honest (keeps_honest good) honest x run)).2 silent

#print axioms any_wording
#print axioms no_answer
#print axioms result_unread
#print axioms waits_unread
#print axioms good_list_iff

end Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop
