module

public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Function.Basic

/-!
# Goal readiness at a review

Attention ranks work. Whether a review exposes enough information to choose
correctly and whether the choices reduce the backlog are separate questions.
The opportunity counted here can be a pair of a goal and a revision. A new
revision can therefore become due even after the last one was settled.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.CognitiveArchitecture.GoalReadiness

variable {State View Action : Type}

/-- An exact decision from the view alone exists precisely when changing
hidden facts never changes the required decision: `Function.factorsThrough_iff`,
read point by point. This is informational, with no computability or resource
assumption. -/
theorem observable_iff [Nonempty Action] (see : State → View) (need : State → Action) :
    (∃ policy : View → Action, ∀ s, policy (see s) = need s) ↔
      Function.FactorsThrough need see := by
  simp only [Function.factorsThrough_iff, funext_iff, Function.comp_apply, eq_comm]

/-- A policy may read the underlying record on demand. A read is compulsory
at every view compatible with two different decisions. Conversely those
reads suffice, assuming access to the exact underlying revision. -/
theorem inspection_iff [Nonempty Action]
    (see : State → View) (need : State → Action) (inspect : View → Bool) :
    (∃ policy : View → Action, ∀ s, inspect (see s) = false → policy (see s) = need s) ↔
    ∀ a b, see a = see b → need a ≠ need b → inspect (see a) = true := by
  constructor
  · rintro ⟨policy, h⟩ a b eq ne
    cases ha : inspect (see a) with
    | true => rfl
    | false =>
      have hb : inspect (see b) = false := eq ▸ ha
      exact (ne (by rw [← h a ha, ← h b hb, eq])).elim
  · intro h
    let visible : {s // inspect (see s) = false} → View := fun s => see s.val
    let target : {s // inspect (see s) = false} → Action := fun s => need s.val
    have sufficient : Function.FactorsThrough target visible := by
      intro a b eq
      by_contra ne
      exact Bool.noConfusion (a.property.symm.trans (h a.val b.val eq ne))
    obtain ⟨policy, ok⟩ := (observable_iff visible target).mpr sufficient
    exact ⟨policy, fun s hs => ok ⟨s, hs⟩⟩

/-- An arbitrary prefix budget can hide a change in readiness. -/
theorem prefix_ambiguous (n : ℕ) :
    ¬ Function.FactorsThrough id (fun b : Bool => (List.replicate n false ++ [b]).take n) := by
  intro h
  have bad : id true = id false := h (by simp)
  exact Bool.noConfusion bad

/-- Day numbers use the calendar of the agent. Opaque obstacles never
expire on their own. -/
inductive Hold where
  | free
  | untilDay (day : ℕ)
  | obstacle (label : String)
  deriving DecidableEq

def release (now : ℕ) : Hold → Hold
  | .untilDay d => if d ≤ now then .free else .untilDay d
  | h => h

theorem due_day (today day : ℕ) : release today (.untilDay day) = .free ↔ day ≤ today := by
  simp [release]

/-- Saving the result early or replaying a review cannot postpone a date. -/
theorem review_again {t u : ℕ} (ht : t ≤ u) (h : Hold) :
    release u (release t h) = release u h := by
  cases h with
  | untilDay d =>
    by_cases hd : d ≤ t
    · simp [release, hd, hd.trans ht]
    · simp [release, hd]
  | _ => rfl

variable {α : Type}

/-- Inherited focus lapses on a new obstruction. Explicitly choosing a
blocked goal to remove the obstruction is a separate decision. -/
def carryFocus (before after : α → Hold) (focus : Option α) : Option α :=
  focus.filter fun x => decide (after x = .free ∨ before x = after x)

theorem carried_iff (before after : α → Hold) (focus : Option α) (x : α) :
    carryFocus before after focus = some x ↔
      focus = some x ∧ (after x = .free ∨ before x = after x) := by
  cases focus with
  | none => simp [carryFocus]
  | some y =>
    by_cases h : y = x
    · subst y
      by_cases free : after x = .free <;> simp [carryFocus, Option.filter, free]
    · simp [carryFocus, Option.filter, h]

variable [DecidableEq α]

/-- At each observation the environment supplies the currently enabled
opportunities. Completion receipts are durable, and independent of effort. -/
def due (enabled receipts : Finset α) := enabled \ receipts

theorem due_iff (e r : Finset α) (x : α) : x ∈ due e r ↔ x ∈ e ∧ x ∉ r :=
  Finset.mem_sdiff

theorem settled_stays_settled (e r r' : Finset α) (x : α)
    (done : x ∈ r) (retain : r ⊆ r') : x ∉ due e r' :=
  fun h => ((due_iff _ _ _).mp h).2 (retain done)

/-- Newly enabled work may arrive, a cancellation may remove work.
Even when the order is chosen by an arbitrary attention policy, only
a verified resolution removes a continuing opportunity. -/
theorem next_bound (e e' r r' : Finset α) (retain : r ⊆ r') :
    (due e' r').card + (due e r ∩ r').card ≤ (due e r).card + (e' \ e).card := by
  have sub : due e' r' ⊆ (due e r \ r') ∪ (e' \ e) := by
    intro x hx
    rw [due_iff] at hx
    by_cases h : x ∈ e
    · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨(due_iff _ _ _).mpr ⟨h, fun hr => hx.2 (retain hr)⟩, hx.2⟩)
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hx.1, h⟩)
  have := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  have := Finset.card_sdiff_add_card_inter (due e r) r'
  omega

/-- With no arrivals and a finite backlog, any choice rule that completes
at least one outstanding item per nonempty round drains the backlog.
The premise fails for repeated inspections without a completion receipt. -/
theorem drains (enabled receipts : ℕ → Finset α)
    (closed : ∀ i, enabled (i+1) ⊆ enabled i)
    (retain : ∀ i, receipts i ⊆ receipts (i+1))
    (progress : ∀ i, (due (enabled i) (receipts i)).Nonempty →
      (due (enabled i) (receipts i) ∩ receipts (i+1)).Nonempty) (n : ℕ) :
    (due (enabled n) (receipts n)).card ≤ (due (enabled 0) (receipts 0)).card - n := by
  induction n with
  | zero => simp
  | succ i ih =>
    have h := next_bound (enabled i) (enabled (i+1)) _ _ (retain i)
    rw [Finset.sdiff_eq_empty_iff_subset.mpr (closed i), Finset.card_empty] at h
    by_cases pos : 0 < (due (enabled i) (receipts i)).card
    · have := Finset.card_pos.mpr (progress i (Finset.card_pos.mp pos))
      omega
    · omega

end Mettapedia.CognitiveArchitecture.GoalReadiness
