module

public import Mettapedia.Logic.WorldModel.DefiniteViews.Withdrawal
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Logic.Function.Basic

/-!
# What a memory may keep, and what it can still answer

A memory keeps something of what has happened (`keep`).  Later there are questions, among them questions about what may
still happen, and a question may have several right answers.

* `exists_reply_iff`: a memory can answer exactly if, for each of its states and each question, one answer is right for
  *all* histories that have led to this state.  It is not enough that every two of them have a common answer
  (`pairs_are_not_enough`).
* `permitted_iff`: a rule may say that the memory must not keep more than some view shows.  Then the view itself is the
  best memory: whatever a permitted memory can answer, it can.
* `recovery_iff`: so exact recovery is permitted exactly if the view shows everything.  The two demands exclude each
  other as soon as something is to be hidden.
* `forgotten_source`: a mind that may keep *what* it was told but not *by whom* can say what stands now.  It cannot say
  what stands after somebody has withdrawn what they said.  It has to ask again (`honest_after_withdrawal`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.DefiniteViews

open Set

universe uH uM uK uA uV uL

section Answers

variable {History : Type uH} {Memory : Type uM} {Question : Type uK} {Answer : Type uA} {View : Type uV}

/-- Every reply is right for the history that has led to the state of the memory. -/
def Answers (right : History → Question → Set Answer) (keep : History → Memory) (reply : Memory → Question → Answer) :
    Prop :=
  ∀ h k, reply (keep h) k ∈ right h k

/-- **What has been merged must have an answer in common**, all of it together. -/
theorem exists_reply_iff [Nonempty Answer] (right : History → Question → Set Answer) (keep : History → Memory) :
    (∃ reply, Answers right keep reply) ↔ ∀ h k, (⋂ h' ∈ {h' | keep h' = keep h}, right h' k).Nonempty := by
  classical
  constructor
  · rintro ⟨reply, fine⟩ h k
    exact ⟨reply (keep h) k, mem_iInter₂.mpr fun h' same => by
      rw [← show keep h' = keep h from same]; exact fine h' k⟩
  · intro common
    choose answer fits using common
    refine ⟨fun m k => if seen : ∃ h, keep h = m then answer seen.choose k else Classical.arbitrary Answer, fun h k => ?_⟩
    have seen : ∃ h', keep h' = keep h := ⟨h, rfl⟩
    simp only [seen, dite_true]
    exact mem_iInter₂.mp (fits seen.choose k) h seen.choose_spec.symm

/-- Three histories, and each forbids one of three answers.  Any two have an answer in common, all three have none. -/
theorem pairs_are_not_enough :
    let right : Fin 3 → Unit → Set (Fin 3) := fun h _ => {a | a ≠ h}
    (∀ h h', (right h () ∩ right h' ()).Nonempty) ∧ ¬ ∃ reply, Answers right (fun _ => ()) reply := by
  refine ⟨?_, ?_⟩
  · change ∀ h h' : Fin 3, ∃ a : Fin 3, a ≠ h ∧ a ≠ h'
    decide
  · rintro ⟨reply, fine⟩
    exact fine (reply () ()) () rfl

/-- A memory that is permitted to keep only what a view shows. -/
def Permitted (view : History → View) (keep : History → Memory) : Prop := ∃ f : View → Memory, keep = f ∘ view

/-- **The view itself is the best permitted memory.** -/
theorem permitted_iff (right : History → Question → Set Answer) (view : History → View) :
    (∃ (Memory : Type uV) (keep : History → Memory) (reply : Memory → Question → Answer),
      Permitted view keep ∧ Answers right keep reply) ↔ ∃ reply : View → Question → Answer, Answers right view reply := by
  constructor
  · rintro ⟨_, _, reply, ⟨f, rfl⟩, fine⟩
    exact ⟨fun v => reply (f v), fine⟩
  · rintro ⟨reply, fine⟩
    exact ⟨View, view, reply, ⟨id, rfl⟩, fine⟩

/-- **Recovery and secrecy exclude each other**: a permitted memory from which the history can be read off exists only
if the view hides nothing. -/
theorem recovery_iff [Nonempty History] (view : History → View) :
    (∃ (Memory : Type uV) (keep : History → Memory) (read : Memory → History),
      Permitted view keep ∧ ∀ h, read (keep h) = h) ↔ Function.Injective view := by
  constructor
  · rintro ⟨_, _, read, ⟨f, rfl⟩, reads⟩ h h' same
    rw [← reads h, ← reads h', Function.comp_apply, Function.comp_apply, same]
  · intro injective
    exact ⟨View, view, Function.invFun view, ⟨id, rfl⟩, Function.leftInverse_invFun injective⟩

end Answers

/-! ## Forgetting who said it -/

section Sources

/-- Somebody has said that the bridge is open. -/
def saidBy (who : Bool) : List (SourcedStep Bool Unit) := [SourcedStep.tell who ()]

/-- Whether it stands after more has happened. -/
def standsAfter (who : Bool) (more : List (SourcedStep Bool Unit)) : Prop :=
  () ∈ standingOfSources (saidBy who ++ more)

theorem stands_now (who : Bool) : standsAfter who [] := by
  refine ⟨0, who, by simp [saidBy], fun j later => ?_⟩
  rw [List.append_nil, List.getElem?_eq_none (by simp [saidBy]; omega)]
  simp

/-- It stands after a withdrawal exactly if somebody else had said it. -/
theorem stands_after_withdrawal (who other : Bool) : standsAfter who [SourcedStep.withdraw other] ↔ who ≠ other := by
  constructor
  · rintro ⟨i, s, told, still⟩ rfl
    have first : i = 0 := by
      rcases i with _ | _ | i
      · rfl
      · simp [saidBy] at told
      · simp [saidBy] at told
    subst first
    have : s = who := by simpa [saidBy, eq_comm] using told
    subst this
    exact still 1 (by omega) (by simp [saidBy])
  · intro different
    refine ⟨0, who, by simp [saidBy], fun j later => ?_⟩
    rcases j with _ | _ | j
    · omega
    · simp [saidBy, Ne.symm different]
    · simp [saidBy]

/-- The right answers to "does it stand after this?": yes or no. -/
def rightAfter (who : Bool) (more : List (SourcedStep Bool Unit)) : Set Bool := {a | a = true ↔ standsAfter who more}

/-- **Who may not keep the source can answer about now, but not about a withdrawal.**  Whoever keeps it can answer
both. -/
theorem forgotten_source :
    (∃ reply, Answers (fun who (_ : Unit) => rightAfter who []) (fun _ : Bool => ()) reply) ∧
      (¬ ∃ reply, Answers (fun who (other : Bool) => rightAfter who [SourcedStep.withdraw other]) (fun _ : Bool => ()) reply) ∧
        ∃ reply, Answers (fun who (other : Bool) => rightAfter who [SourcedStep.withdraw other]) (id : Bool → Bool) reply := by
  refine ⟨⟨fun _ _ => true, fun who _ => iff_of_true rfl (stands_now who)⟩, ?_, ?_⟩
  · rintro ⟨reply, fine⟩
    have one := (fine true true).trans (stands_after_withdrawal true true)
    have two := (fine false true).trans (stands_after_withdrawal false true)
    exact one.mp (two.mpr (by decide)) rfl
  · refine ⟨fun who other => decide (who ≠ other), fun who other => ?_⟩
    exact (decide_eq_true_iff).trans (stands_after_withdrawal who other).symm

/-- **The honest answer.**  If "ask again" is allowed too, a memory without the source can always be right, and after a
withdrawal it has nothing else to say. -/
theorem honest_after_withdrawal (reply : Unit → Bool → Option Bool) (other : Bool)
    (fine : ∀ who, reply () other ∈ insert none (some '' rightAfter who [SourcedStep.withdraw other])) :
    reply () other = none := by
  rcases fine true with silent | ⟨a, one, same⟩
  · exact silent
  · rcases fine false with silent | ⟨b, two, same'⟩
    · exact silent
    · obtain rfl : a = b := Option.some.inj (same.trans same'.symm)
      have hOne := (show a = true ↔ _ from one).trans (stands_after_withdrawal true other)
      have hTwo := (show a = true ↔ _ from two).trans (stands_after_withdrawal false other)
      cases other
      · exact absurd rfl (hTwo.mp (hOne.mpr (by decide)))
      · exact absurd rfl (hOne.mp (hTwo.mpr (by decide)))

end Sources

end Mettapedia.Logic.WorldModel.DefiniteViews
