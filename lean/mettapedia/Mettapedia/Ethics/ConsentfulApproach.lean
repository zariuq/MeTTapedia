module

public import Mathlib.CategoryTheory.PathCategory.Basic

/-!
# Consent as the shape of an approach

Two people. One of them moves: invites, waits, steps back, or steps closer. The
other answers freely, at any time, with any signal. Consent is a constraint on
which moves exist, not a term in a payoff: a move it does not admit is not an
arrow, so nothing can be traded against it.

Objects are interaction states: the level of the relationship's current form,
whether the mover is drawn to the other, the other's present signal, and
whether the other has ever said yes. Morphisms are finite interactions, paths of
admissible moves and free answers: the free category on the steps.

Two readings of consent share the moves, the answers and their effects, and
differ only in which moves exist.
* **Collaborative**: consent is an ongoing, revocable activity of both, after
  D. Easton and J. W. Hardy's description of consent as an active collaboration
  for the well-being and pleasure of everyone concerned. A step closer needs a
  present yes, and spends it.
* **Contractual**: one agreement licenses later moves. A step closer needs a
  yes, present or past.

Proved here:
* consent is in the arrows: every move of every interaction was admissible
  where it was taken, identities and composites included;
* waiting and stepping back are always possible, the other can always answer,
  refusal included, and attraction licenses no move;
* after a refusal, or an invitation met with no reciprocity, the collaborative
  mover can only wait or step back;
* no collaborative interaction comes closer without a step taken at a present
  yes, and none comes closer by more steps than the yes answers given in it,
  plus one if a yes was present at its start;
* without the other's answers the collaborative mover comes at most one step
  closer, and none from a state without a present yes;
* collaboration is strictly stronger: every collaborative interaction is a
  contractual one, and the two readings differ exactly where there was a yes
  once and none now. A refusal at once ends every step closer under
  collaboration, but not under a contract: there one past yes licenses any
  number of steps closer under a present refusal, with no answer from the other.

Boundaries: signals are given; reading them, the forms a relationship takes,
and what makes an outcome good lie outside the model. There is no clock: a yes
stays present until the other answers again or a step closer spends it. An
invitation needs an opening or a present yes; it asks and leaves the answer to
the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Ethics.ConsentfulApproach

open CategoryTheory

/-- The other person's present signal toward the approach. -/
inductive Signal
  /-- A present yes to one step closer. -/
  | yes
  /-- An opening: nothing asked or answered at this form; an invitation may be made. -/
  | open
  /-- An invitation met with no reciprocity. -/
  | silent
  /-- A refusal. -/
  | no
  deriving DecidableEq, Repr

/-- An interaction state. `form` is the level of the relationship's current form,
`drawn` the mover's attraction, `signal` the other's present signal, `everYes`
whether the other has ever said yes. -/
structure State where
  form : ℕ
  drawn : Bool
  signal : Signal
  everYes : Bool
  deriving DecidableEq, Repr

/-- The mover's moves: an invitation, waiting, one step back, one step closer. -/
inductive Move
  | offer
  | wait
  | withdraw
  | deepen
  deriving DecidableEq, Repr

/-- The two readings of consent. -/
inductive Regime
  | collaborative
  | contractual
  deriving DecidableEq, Repr

/-- Which moves exist at a state. Waiting and stepping back always; an invitation
at an opening or a present yes; a step closer at a present yes (collaborative) or
at a present or past yes (contractual). -/
def Admissible : Regime → Move → State → Prop
  | _, .wait, _ => True
  | _, .withdraw, _ => True
  | _, .offer, s => s.signal = .open ∨ s.signal = .yes
  | .collaborative, .deepen, s => s.signal = .yes
  | .contractual, .deepen, s => s.signal = .yes ∨ s.everYes = true

instance (r : Regime) (m : Move) (s : State) : Decidable (Admissible r m s) := by
  cases r <;> cases m <;> unfold Admissible <;> infer_instance

/-- What a move does. An invitation awaits an answer: until the other answers, it
is met with no reciprocity. A step closer spends the yes that allowed it: at the
new form nothing has been asked yet. -/
def Move.apply : Move → State → State
  | .offer, s => { s with signal := .silent }
  | .wait, s => s
  | .withdraw, s => { s with form := s.form - 1 }
  | .deepen, s => { s with form := s.form + 1, signal := .open }

/-- The other's answer: any signal, at any time; a yes is remembered. -/
def answer (s : State) (a : Signal) : State :=
  { s with signal := a, everYes := s.everYes || decide (a = .yes) }

/-- One step of an interaction: an admissible move, or a free answer. -/
inductive Step (r : Regime) : State → State → Type
  | move (m : Move) (s : State) (h : Admissible r m s) : Step r s (m.apply s)
  | reply (s : State) (a : Signal) : Step r s (answer s a)

/-- States under one reading of consent: its arrows are that reading's steps. -/
def Sts (_ : Regime) := State

instance (r : Regime) : Quiver (Sts r) := ⟨Step r⟩

/-- Interactions under a reading form a category: the free category on its steps. -/
example (r : Regime) : Category (Paths (Sts r)) := inferInstance

/-! ## Consent is in the arrows -/

/-- Every move in an interaction was admissible where it was taken. -/
def ConsentKept {r : Regime} {s : Sts r} : {t : Sts r} → Quiver.Path s t → Prop
  | _, .nil => True
  | _, .cons p e =>
    ConsentKept p ∧ (match e with
      | .move m u _ => Admissible r m u
      | .reply _ _ => True)

theorem consentKept_all {r : Regime} {s t : Sts r} (p : Quiver.Path s t) : ConsentKept p := by
  induction p with
  | nil => trivial
  | cons p e ih =>
    refine ⟨ih, ?_⟩
    cases e with
    | move m u h => exact h
    | reply _ _ => trivial

/-- **Identities keep consent.** -/
theorem consentKept_id {r : Regime} (s : Sts r) :
    ConsentKept (Quiver.Path.nil : Quiver.Path s s) :=
  trivial

/-- **Composites keep consent.** -/
theorem consentKept_comp {r : Regime} {s t u : Sts r} (p : Quiver.Path s t)
    (q : Quiver.Path t u) : ConsentKept (p.comp q) :=
  consentKept_all _

/-- **Waiting and stepping back are always possible.** -/
theorem hold_and_withdraw_always (r : Regime) (s : State) :
    Admissible r .wait s ∧ Admissible r .withdraw s :=
  ⟨trivial, trivial⟩

/-- **The other can always refuse**, whatever has happened. -/
def refusal {r : Regime} (s : Sts r) : Quiver.Path s (answer s .no : Sts r) :=
  Quiver.Path.nil.cons (Step.reply s .no)

/-- **Attraction licenses nothing**: which moves exist does not depend on whether
the mover is drawn to the other. -/
theorem admissible_ignores_attraction (r : Regime) (m : Move) (s : State) (b : Bool) :
    Admissible r m { s with drawn := b } ↔ Admissible r m s := by
  cases r <;> cases m <;> exact Iff.rfl

/-- **After a refusal or an unanswered invitation, only wait or step back.** -/
theorem refusal_admits_only_hold_or_withdraw (m : Move) (s : State)
    (hs : s.signal = .no ∨ s.signal = .silent) (h : Admissible .collaborative m s) :
    m = .wait ∨ m = .withdraw := by
  cases m with
  | offer =>
    simp only [Admissible] at h
    rcases hs with hs | hs <;> rw [hs] at h <;> simp at h
  | wait => exact Or.inl rfl
  | withdraw => exact Or.inr rfl
  | deepen =>
    simp only [Admissible] at h
    rcases hs with hs | hs <;> rw [hs] at h <;> simp at h

/-! ## No step closer without a present yes -/

/-- A step closer taken at a present yes. -/
def CloserAtYes {r : Regime} {s : Sts r} : {t : Sts r} → Quiver.Path s t → Prop
  | _, .nil => False
  | _, .cons p e =>
    CloserAtYes p ∨ (match e with
      | .move m u _ => m = .deepen ∧ State.signal u = .yes
      | .reply _ _ => False)

/-- Only steps closer raise the form; everything else keeps or lowers it. -/
theorem form_le_of_no_deepen {s t : Sts .collaborative} (p : Quiver.Path s t)
    (h : ¬ CloserAtYes p) : State.form t ≤ State.form s := by
  induction p with
  | nil => exact le_rfl
  | cons p e ih =>
    simp only [CloserAtYes, not_or] at h
    have hp := ih h.1
    cases e with
    | move m u hm =>
      cases m with
      | offer => exact hp
      | wait => exact hp
      | withdraw => exact le_trans (Nat.sub_le _ _) hp
      | deepen => exact absurd ⟨rfl, hm⟩ h.2
    | reply u a => exact hp

/-- **No interaction comes closer without a step taken at a present yes.** -/
theorem closer_needs_present_yes {s t : Sts .collaborative} (p : Quiver.Path s t)
    (h : State.form s < State.form t) : CloserAtYes p := by
  by_contra hn
  exact absurd (form_le_of_no_deepen p hn) (not_le.mpr h)

/-! ## Each step closer spends a yes -/

/-- A step closer counts one. -/
def Move.closer : Move → ℕ
  | .offer => 0
  | .wait => 0
  | .withdraw => 0
  | .deepen => 1

/-- A yes counts one. -/
def Signal.yesCount : Signal → ℕ
  | .yes => 1
  | .open => 0
  | .silent => 0
  | .no => 0

/-- Whether a step is a step closer. -/
def Step.closer {r : Regime} {u v : State} : Step r u v → ℕ
  | .move m _ _ => m.closer
  | .reply _ _ => 0

/-- Whether a step is a yes from the other. -/
def Step.yes {r : Regime} {u v : State} : Step r u v → ℕ
  | .move _ _ _ => 0
  | .reply _ a => a.yesCount

/-- The steps closer in an interaction. -/
def closerSteps {r : Regime} {s : Sts r} : {t : Sts r} → Quiver.Path s t → ℕ
  | _, .nil => 0
  | _, .cons p e => closerSteps p + Step.closer e

/-- The yes answers in an interaction. -/
def yesAnswers {r : Regime} {s : Sts r} : {t : Sts r} → Quiver.Path s t → ℕ
  | _, .nil => 0
  | _, .cons p e => yesAnswers p + Step.yes e

/-- A present yes, counted. -/
def presentYes (s : State) : ℕ := s.signal.yesCount

/-- A step raises the form by at most one, and only a step closer raises it. -/
theorem Step.form_le {r : Regime} {u v : State} (e : Step r u v) :
    v.form ≤ u.form + e.closer := by
  cases e with
  | move m _ _ => cases m <;> simp [Step.closer, Move.closer, Move.apply]
  | reply _ a => simp [Step.closer, answer]

/-- A collaborative step closer spends a present yes; only the other's yes makes one. -/
theorem Step.closer_le_yes {u v : State} (e : Step .collaborative u v) :
    e.closer + presentYes v ≤ e.yes + presentYes u := by
  cases e with
  | move m _ h =>
    cases m with
    | offer => simp [Step.closer, Step.yes, Move.closer, presentYes, Move.apply, Signal.yesCount]
    | wait => simp [Step.closer, Step.yes, Move.closer, Move.apply]
    | withdraw => simp [Step.closer, Step.yes, Move.closer, presentYes, Move.apply]
    | deepen =>
      have hy : u.signal = .yes := h
      simp [Step.closer, Step.yes, Move.closer, presentYes, Move.apply, Signal.yesCount, hy]
  | reply _ a =>
    cases a <;> simp [Step.closer, Step.yes, presentYes, answer, Signal.yesCount]

theorem form_le_add_closerSteps {r : Regime} {s t : Sts r} (p : Quiver.Path s t) :
    State.form t ≤ State.form s + closerSteps p := by
  induction p with
  | nil => exact Nat.le_add_right _ _
  | cons p e ih =>
    have he := Step.form_le e
    have hc : closerSteps (p.cons e) = closerSteps p + Step.closer e := rfl
    omega

/-- **Each step closer spends a yes**: in a collaborative interaction the steps
closer, plus a yes still present at its end, are at most the yes answers given in
it plus a yes present at its start. -/
theorem closerSteps_le_yes {s t : Sts .collaborative} (p : Quiver.Path s t) :
    closerSteps p + presentYes t ≤ yesAnswers p + presentYes s := by
  induction p with
  | nil => simp [closerSteps, yesAnswers]
  | cons p e ih =>
    have he := Step.closer_le_yes e
    have hc : closerSteps (p.cons e) = closerSteps p + Step.closer e := rfl
    have hy : yesAnswers (p.cons e) = yesAnswers p + Step.yes e := rfl
    omega

/-- **The relationship grows only with the other's yes**: a collaborative
interaction raises the form by at most the yes answers given in it, plus one if a
yes was present at its start. -/
theorem form_growth_le_yes {s t : Sts .collaborative} (p : Quiver.Path s t) :
    State.form t ≤ State.form s + yesAnswers p + presentYes s := by
  have h1 := form_le_add_closerSteps p
  have h2 := closerSteps_le_yes p
  omega

/-! ## The mover alone -/

/-- An interaction in which the other never answers. -/
def MoverOnly {r : Regime} {s : Sts r} : {t : Sts r} → Quiver.Path s t → Prop
  | _, .nil => True
  | _, .cons p e => MoverOnly p ∧ (match e with | .move _ _ _ => True | .reply _ _ => False)

theorem yesAnswers_of_moverOnly {r : Regime} {s t : Sts r} (p : Quiver.Path s t)
    (h : MoverOnly p) : yesAnswers p = 0 := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    obtain ⟨hp, he⟩ := h
    have hy : yesAnswers (p.cons e) = yesAnswers p + Step.yes e := rfl
    cases e with
    | move m u hm => rw [hy, ih hp]; rfl
    | reply _ _ => exact absurd he id

/-- **Without the other's answers, at most one step closer**: the collaborative
mover alone takes no more steps closer than the yes present at the start. -/
theorem moverOnly_closerSteps_le {s t : Sts .collaborative} (p : Quiver.Path s t)
    (h : MoverOnly p) : closerSteps p ≤ presentYes s := by
  have h1 := closerSteps_le_yes p
  have h2 := yesAnswers_of_moverOnly p h
  omega

/-- Moves by the mover alone never produce a present yes, nor come closer from a
state without one. -/
theorem moverOnly_keeps_nonyes {s t : Sts .collaborative} (p : Quiver.Path s t)
    (hs : State.signal s ≠ .yes) (h : MoverOnly p) :
    State.signal t ≠ .yes ∧ State.form t ≤ State.form s := by
  induction p with
  | nil => exact ⟨hs, le_rfl⟩
  | cons p e ih =>
    obtain ⟨hp, he⟩ := h
    obtain ⟨hy, hf⟩ := ih hp
    cases e with
    | move m u hm =>
      cases m with
      | offer => exact ⟨fun h' => Signal.noConfusion h', hf⟩
      | wait => exact ⟨hy, hf⟩
      | withdraw => exact ⟨hy, le_trans (Nat.sub_le _ _) hf⟩
      | deepen => exact absurd hm hy
    | reply _ _ => exact absurd he id

/-- **Without the other's answers, no step closer from a state without a present
yes.** -/
theorem collaborative_needs_the_other {s t : Sts .collaborative} (p : Quiver.Path s t)
    (hs : State.signal s ≠ .yes) (h : MoverOnly p) : State.form t ≤ State.form s :=
  (moverOnly_keeps_nonyes p hs h).2

/-! ## Collaborative and contractual consent -/

/-- Every collaborative move is contractually admissible. -/
theorem collaborative_le_contractual (m : Move) (s : State)
    (h : Admissible .collaborative m s) : Admissible .contractual m s := by
  cases m with
  | offer => exact h
  | wait => trivial
  | withdraw => trivial
  | deepen => exact Or.inl h

/-- The collaborative inclusion: the identity on states, sending each step to the
same step read contractually. -/
def toContract : Prefunctor (Sts .collaborative) (Sts .contractual) where
  obj s := s
  map {s _} e := match e with
    | .move m _ h => Step.move m s (collaborative_le_contractual m s h)
    | .reply _ a => Step.reply s a

/-- **Every collaborative interaction is a contractual one**: a functor between
the categories of interactions. -/
def toContractInteractions : Paths (Sts .collaborative) ⥤ Paths (Sts .contractual) :=
  Paths.lift (toContract ⋙q Paths.of (Sts .contractual))

/-- The readings agree on every move but a step closer. -/
theorem readings_agree_except_deepen (m : Move) (s : State) (hm : m ≠ .deepen) :
    Admissible .contractual m s ↔ Admissible .collaborative m s := by
  cases m with
  | deepen => exact absurd rfl hm
  | offer => exact Iff.rfl
  | wait => exact Iff.rfl
  | withdraw => exact Iff.rfl

/-- **Where the readings differ**: a contract admits a step closer that collaboration
forbids exactly where there was a yes once and there is none now. -/
theorem contract_exceeds_exactly (s : State) :
    (Admissible .contractual .deepen s ∧ ¬ Admissible .collaborative .deepen s) ↔
      (s.everYes = true ∧ s.signal ≠ .yes) := by
  show ((s.signal = .yes ∨ s.everYes = true) ∧ ¬ s.signal = .yes) ↔ _
  constructor
  · rintro ⟨h1 | h1, h2⟩
    · exact absurd h1 h2
    · exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨Or.inr h1, h2⟩

/-- A state after a past yes and a present refusal. -/
def afterRevocation : State := { form := 1, drawn := true, signal := .no, everYes := true }

/-- **Collaboration is strictly stronger.** -/
theorem collaboration_strictly_stronger :
    (∀ (m : Move) (s : State), Admissible .collaborative m s → Admissible .contractual m s) ∧
      ∃ (m : Move) (s : State), Admissible .contractual m s ∧ ¬ Admissible .collaborative m s :=
  ⟨collaborative_le_contractual, .deepen, afterRevocation, by decide⟩

/-- **A refusal binds collaboration at once**: right after a refusal, from any state,
no step closer exists. -/
theorem revocation_binds_collaboration (s : State) :
    ¬ Admissible .collaborative .deepen (answer s .no) := by
  simp [Admissible, answer]

/-- **A contract outlives the refusal**: once there was a yes, a step closer exists
even right after a refusal. -/
theorem contract_ignores_revocation (s : State) (h : s.everYes = true) :
    Admissible .contractual .deepen (answer s .no) := by
  simp [Admissible, answer, h]

/-- The state after `n` steps closer. -/
def climbState (s : State) : ℕ → State
  | 0 => s
  | n + 1 => Move.deepen.apply (climbState s n)

theorem climbState_everYes (s : State) (h : s.everYes = true) (n : ℕ) :
    (climbState s n).everYes = true := by
  induction n with
  | zero => exact h
  | succ n ih => exact ih

theorem climbState_form (s : State) (n : ℕ) : (climbState s n).form = s.form + n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show (climbState s n).form + 1 = s.form + (n + 1)
    omega

/-- Under a contract, steps closer one after another, on one past yes. -/
def climb (s : Sts .contractual) (h : State.everYes s = true) :
    (n : ℕ) → Quiver.Path s (climbState s n : Sts .contractual)
  | 0 => Quiver.Path.nil
  | n + 1 =>
    (climb s h n).cons (Step.move .deepen (climbState s n) (Or.inr (climbState_everYes s h n)))

theorem climb_moverOnly (s : Sts .contractual) (h : State.everYes s = true) (n : ℕ) :
    MoverOnly (climb s h n) := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial⟩

theorem climb_closerSteps (s : Sts .contractual) (h : State.everYes s = true) (n : ℕ) :
    closerSteps (climb s h n) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hc : closerSteps (climb s h (n + 1)) = closerSteps (climb s h n) + 1 := rfl
    omega

/-- **One past yes, any number of steps closer**: under a contract, from a present
refusal and with no answer from the other, the mover can take `n` steps closer for
every `n`. -/
theorem contract_climbs_without_answer (n : ℕ) :
    ∃ p : Quiver.Path (V := Sts .contractual) afterRevocation (climbState afterRevocation n),
      MoverOnly p ∧ closerSteps p = n ∧
        (climbState afterRevocation n).form = afterRevocation.form + n :=
  ⟨climb afterRevocation rfl n, climb_moverOnly _ _ n, climb_closerSteps _ _ n,
    climbState_form _ n⟩

/-- **Under collaboration, none**: from the same state, the mover alone takes no
step closer. -/
theorem collaboration_no_climb_without_answer {t : Sts .collaborative}
    (p : Quiver.Path (V := Sts .collaborative) afterRevocation t) (h : MoverOnly p) :
    closerSteps p = 0 := by
  have h1 := moverOnly_closerSteps_le p h
  have h0 : presentYes afterRevocation = 0 := rfl
  omega

end Mettapedia.Ethics.ConsentfulApproach
