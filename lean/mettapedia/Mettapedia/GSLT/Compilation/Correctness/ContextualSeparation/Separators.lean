module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Transport
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Equivalence

/-!
# Separators as one checked object

A separator is a single object: an experiment, two stated endpoints, an orientation naming the
endpoint the test accepts, and a receipt for that experiment on each endpoint whose signs are the
ones the orientation gives (`Separator`). The two signs are opposite by construction. A separator
is a certificate in the direction its orientation names (`Separator.equivCertificates`).

* **Soundness and its converse.** The experiment of a separator answers its two endpoints
  differently (`Separator.distinguishes`), so they are not contextually equivalent. With evidence
  that supplies true literals and actual steps, and finite branching up to the equations, two
  admitted programs have a separator exactly when they are not contextually equivalent
  (`separator_iff`). Without finite branching this fails: in an infinitely branching theory with
  the identity as the only context, a test tells two admitted states apart and yet no question has
  receipts of opposite signs at the two states (`InfiniteBranching.converse_fails`).
* **Joint validation** (`Claim.check`). A presented separation is an experiment, an orientation
  and two answers, each checked on its own (`Claim`). The check accepts exactly the claims whose
  endpoints are admitted, whose answers are for the experiment's test and about the experiment's
  context around the stated endpoints, and whose signs are opposite and agree with the orientation
  (`Claim.check_ok_iff`); the separator it returns retains the two presented receipts
  (`Claim.check_sound`). Every refusal names its reason (`Refusal`): two answers of one sign
  (`Claim.check_sameSign_iff`), a swapped orientation (`Claim.check_swapped_iff`), an answer for
  another test or about another state, an endpoint that is not admitted. A claim whose experiment
  answers both endpoints alike is always refused (`Claim.check_refuses`).
* **Readout translations** (`ReadoutSquare`). When reading the image of a state in the receiving
  presentation is a translation `h` of the source reading, equal readings stay equal and a
  receiving distinction reflects to the source; a source distinction is carried exactly when `h`
  keeps the two readings apart. For a separator and an interpretation, the square of the separator
  (`Separator.Square`) is the readout square of its experiment on its two endpoints
  (`Separator.square_iff_readout`), and follows from a readout square on any set of realized
  states containing them (`Separator.square_of_readout`). A receiving separator for the mapped
  experiment exists only when `h` keeps `true` and `false` apart (`Separator.keeps_of_carried`),
  with evidence that supplies true literals and actual steps under finite branching exactly then
  (`Separator.carried_iff`), and its orientation is the source orientation read through `h`
  (`Separator.carried_orientation`).
* **Carrying, the receiving recheck and partial transport** (`Separator.carry`,
  `Claim.transport`). A carrier (`Carrier`) carries single answers along an interpretation and a
  readout translation `h`, the identity by default: an answer arrives with the translated sign or
  stays pending. Each half travels on its own, and arrived halves bear out the square for `h`
  (`Separator.square_of_receipts`). When both arrive and `h` keeps the signs apart, the receiving
  claim is checked again in the receiving presentation and is presented as a receiving separator
  of the mapped experiment whose orientation is the source orientation read through `h`
  (`Separator.carry_of_keeps`), the only orientation any receiving separator of that experiment
  can have (`Separator.orientation_of_receipts`): the same one along the identity
  (`Separator.carry_of_arrived`), the swapped one along a negation
  (`Separator.carry_of_negation`). When both arrive and `h` identifies the signs, a constant `h`
  for instance, the result is not carried and no receiving separator exists
  (`Separator.carry_of_collapses`); its two receipts of one sign make it final
  (`Outcome.notCarried_sound`). When a half is missing the halves that arrived are kept, each a
  sound answer with its translated sign, and the joint result is pending
  (`Separator.partial_transport`): it is completed exactly by a receiving receipt of the opposite
  sign at the other state, once both states are admitted (`complete_iff`). Carrying never refuses
  a validated separator (`Separator.carry_ne_refused`), and invalid input is refused with the
  reason of the source check (`Claim.transport_refused_iff`).
* **Decisive answers** (`coverageSites_eq_nil_of_positive`). An accepting answer to a question
  without negation uses no complete frontier, so it travels along every interpretation that maps
  its literals and edges (`carryDecisive`). An accepting answer that uses a frontier can be
  destroyed by growth (`Controls.FrontierAccept`).
* **Bounded search** (`LocalObservation.after`). Delaying every answer of a local observation
  keeps every eventual answer and makes the search fail at every earlier bound
  (`LocalObservation.after_eventually`, `attempt_after`): an unanswered bound is evidence of
  neither sign.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation

open HennessyMilner (Formula)
open IndexedOperational (logic)
open IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts (Question Readings Receipt Supplied coverageSites)

universe u v w

deriving instance DecidableEq for HennessyMilner.Formula

/-! ## Orientation -/

/-- Which endpoint of a separator its test accepts. -/
inductive Side where
  | left
  | right
  deriving DecidableEq, Repr

namespace Side

/-- The sign this orientation gives the left endpoint. -/
def leftSign : Side → Bool
  | .left => true
  | .right => false

/-- The sign this orientation gives the right endpoint. -/
def rightSign : Side → Bool
  | .left => false
  | .right => true

/-- The other orientation. -/
def swap : Side → Side
  | .left => .right
  | .right => .left

/-- The orientation whose left sign is `b`. -/
def ofLeftSign : Bool → Side
  | true => .left
  | false => .right

@[simp] theorem rightSign_eq_not (s : Side) : s.rightSign = !s.leftSign := by
  cases s <;> rfl

@[simp] theorem leftSign_ofLeftSign (b : Bool) : (ofLeftSign b).leftSign = b := by
  cases b <;> rfl

@[simp] theorem ofLeftSign_leftSign (s : Side) : ofLeftSign s.leftSign = s := by
  cases s <;> rfl

@[simp] theorem leftSign_swap (s : Side) : s.swap.leftSign = !s.leftSign := by
  cases s <;> rfl

theorem leftSign_ne_rightSign (s : Side) : s.leftSign ≠ s.rightSign := by
  cases s <;> decide

theorem leftSign_injective : Function.Injective leftSign := by
  intro s t same
  rw [← ofLeftSign_leftSign s, same, ofLeftSign_leftSign]

/-- Opposite signs, the left one agreeing with an orientation: the right one agrees too. -/
theorem rightSign_of_ne {s : Side} {l r : Bool} (agrees : l = s.leftSign) (differ : ¬ l = r) :
    r = s.rightSign := by
  subst agrees
  cases s <;> cases r <;> simp_all [leftSign, rightSign]

/-- **An orientation read through a readout translation `h`**: the orientation whose left sign is
the translated left sign. -/
def translate (h : Bool → Bool) (s : Side) : Side :=
  ofLeftSign (h s.leftSign)

@[simp] theorem leftSign_translate (h : Bool → Bool) (s : Side) :
    (s.translate h).leftSign = h s.leftSign :=
  leftSign_ofLeftSign _

/-- The identity keeps every orientation. -/
@[simp] theorem translate_id (s : Side) : s.translate id = s :=
  ofLeftSign_leftSign s

/-- **A negation swaps every orientation.** -/
@[simp] theorem translate_not (s : Side) : s.translate not = s.swap := by
  cases s <;> rfl

/-- A translation that keeps `true` and `false` apart keeps the two signs of every orientation
apart. -/
theorem translate_keeps {h : Bool → Bool} (keeps : h true ≠ h false) (s : Side) :
    h s.leftSign ≠ h s.rightSign := by
  cases s
  · exact keeps
  · exact fun same => keeps same.symm

/-- A translation that identifies `true` and `false` identifies the two signs of every
orientation. -/
theorem translate_collapses {h : Bool → Bool} (collapse : h true = h false) (s : Side) :
    h s.leftSign = h s.rightSign := by
  cases s
  · exact collapse
  · exact collapse.symm

/-- Through a translation that keeps the signs apart, the right sign is translated too. -/
theorem rightSign_translate {h : Bool → Bool} (keeps : h true ≠ h false) (s : Side) :
    (s.translate h).rightSign = h s.rightSign :=
  (rightSign_of_ne (leftSign_translate h s).symm (translate_keeps keeps s)).symm

end Side

/-! ## Separators -/

section Separators

variable {S : GSLT.{0}} {Atom : Type u} {A : ContextAction S} {R : Readings.{u,v} S Atom}
  {i : A.Interface} {x y : S.Term}

/-- **A separator of `x` and `y`**: one experiment, an orientation, a receipt for that experiment
on each stated endpoint with the sign the orientation gives it, and the admission of both
endpoints. -/
structure Separator (A : ContextAction S) (R : Readings.{u,v} S Atom) (i : A.Interface)
    (x y : S.Term) where
  experiment : Experiment A Atom i
  accepts : Side
  left : Receipt R experiment.test (A.plug experiment.context x) accepts.leftSign
  right : Receipt R experiment.test (A.plug experiment.context y) accepts.rightSign
  admittedLeft : A.admits i x
  admittedRight : A.admits i y

namespace Separator

theorem holds_left (s : Separator A R i x y) :
    s.experiment.holds R.valuation x ↔ s.accepts.leftSign = true :=
  s.left.sound

theorem holds_right (s : Separator A R i x y) :
    s.experiment.holds R.valuation y ↔ s.accepts.rightSign = true :=
  s.right.sound

/-- **Soundness**: the experiment of a separator answers its two endpoints differently. -/
theorem distinguishes (s : Separator A R i x y) :
    ¬ (s.experiment.holds R.valuation x ↔ s.experiment.holds R.valuation y) := by
  intro same
  have signs := s.holds_left.symm.trans (same.trans s.holds_right)
  cases h : s.accepts <;> simp [h, Side.leftSign, Side.rightSign] at signs

/-- The test accepts the endpoint the orientation names and rejects the other. -/
theorem separates_left (s : Separator A R i x y) (h : s.accepts = .left) :
    Separates R.valuation s.experiment x y := by
  refine ⟨s.holds_left.mpr (by rw [h]; rfl), fun yes => ?_⟩
  have signed := s.holds_right.mp yes
  rw [h] at signed
  exact absurd signed (by decide)

theorem separates_right (s : Separator A R i x y) (h : s.accepts = .right) :
    Separates R.valuation s.experiment y x := by
  refine ⟨s.holds_right.mpr (by rw [h]; rfl), fun yes => ?_⟩
  have signed := s.holds_left.mp yes
  rw [h] at signed
  exact absurd signed (by decide)

theorem not_equivalent (s : Separator A R i x y) : ¬ ContextuallyEquivalent A R.valuation i x y :=
  fun ⟨_, _, equivalent⟩ => s.distinguishes (equivalent s.experiment)

theorem not_contextBisimilar (s : Separator A R i x y) :
    ¬ ContextBisimilar A R.valuation i x y :=
  fun bisimilar => s.not_equivalent (contextuallyEquivalent_of_contextBisimilar R.valuation bisimilar)

/-- A certificate is a separator that accepts its left endpoint. -/
def ofCertificate (c : Certificate A R i x y) : Separator A R i x y :=
  ⟨c.experiment, .left, c.accept, c.reject, c.admittedLeft, c.admittedRight⟩

/-- A certificate of the reversed pair is a separator that accepts its right endpoint. -/
def ofReversed (c : Certificate A R i y x) : Separator A R i x y :=
  ⟨c.experiment, .right, c.reject, c.accept, c.admittedRight, c.admittedLeft⟩

/-- The certificate a separator contains, in the direction its orientation names. -/
def toCertificate : Separator A R i x y → Certificate A R i x y ⊕ Certificate A R i y x
  | ⟨e, .left, l, r, al, ar⟩ => .inl ⟨e, l, r, al, ar⟩
  | ⟨e, .right, l, r, al, ar⟩ => .inr ⟨e, r, l, ar, al⟩

/-- **A separator is a certificate in the direction its orientation names.** -/
def equivCertificates :
    Separator A R i x y ≃ (Certificate A R i x y ⊕ Certificate A R i y x) where
  toFun := toCertificate
  invFun := Sum.elim ofCertificate ofReversed
  left_inv := by
    rintro ⟨e, (_ | _), l, r, al, ar⟩ <;> rfl
  right_inv := by
    rintro (⟨e, a, r, al, ar⟩ | ⟨e, a, r, al, ar⟩) <;> rfl

end Separator

/-- **The converse under finite branching.** With evidence that supplies every true literal and
every actual step, and finitely many successors up to the equations at every state, two admitted
programs have a separator exactly when they are not contextually equivalent. -/
theorem separator_iff (supply : Supplied R) (finite : (logic R.valuation).ImageFiniteModulo) :
    Nonempty (Separator A R i x y) ↔
      A.admits i x ∧ A.admits i y ∧ ¬ ContextuallyEquivalent A R.valuation i x y := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.admittedLeft, s.admittedRight, s.not_equivalent⟩
  · rintro ⟨left, right, different⟩
    obtain ⟨e, differs⟩ : ∃ e : Experiment A Atom i,
        ¬ (e.holds R.valuation x ↔ e.holds R.valuation y) := by
      by_contra none
      exact different ⟨left, right, fun e => Classical.byContradiction fun h => none ⟨e, h⟩⟩
    have receipt := fun (z : S.Term) (b : Bool) (h : e.holds R.valuation z ↔ b = true) =>
      (ModalReceipts.exists_iff (p := e.test) (x := A.plug e.context z) (b := b) supply
        finite).mpr h
    by_cases yes : e.holds R.valuation x
    · have no : ¬ e.holds R.valuation y := fun h => differs (iff_of_true yes h)
      obtain ⟨l⟩ := receipt x true (iff_of_true yes rfl)
      obtain ⟨r⟩ := receipt y false (iff_of_false no Bool.false_ne_true)
      exact ⟨⟨e, .left, l, r, left, right⟩⟩
    · have hy : e.holds R.valuation y := by
        by_contra no
        exact differs (iff_of_false yes no)
      obtain ⟨l⟩ := receipt x false (iff_of_false yes Bool.false_ne_true)
      obtain ⟨r⟩ := receipt y true (iff_of_true hy rfl)
      exact ⟨⟨e, .right, l, r, left, right⟩⟩

end Separators

/-! ## Without finite branching the converse fails -/

namespace InfiniteBranching

/-- Two states that step to every leaf; the second can also start a run of one step. -/
inductive St where
  | quiet
  | busy
  | leaf (n : ℕ)
  | start
  | stop
  deriving DecidableEq

inductive Step : St → St → Prop where
  | quietLeaf (n : ℕ) : Step .quiet (.leaf n)
  | busyLeaf (n : ℕ) : Step .busy (.leaf n)
  | busyStart : Step .busy .start
  | startStop : Step .start .stop

/-- The theory: states up to equality. -/
abbrev sys : GSLT := equalityGSLT St Step

/-- Every leaf is a successor. -/
def Branching (z : sys.Term) : Prop := ∀ n, sys.Step z (.leaf n)

theorem branching_quiet : Branching .quiet := Step.quietLeaf

theorem branching_busy : Branching .busy := Step.busyLeaf

/-- The leaf index plus one, and zero elsewhere. -/
def index : St → ℕ
  | .leaf n => n + 1
  | _ => 0

/-- **No finite frontier** at a state that steps to every leaf. -/
theorem no_frontier {z : sys.Term} (branching : Branching z) (rows : List ((bare sys).Edge z))
    (closed : ModalReceipts.Covers (bare sys) rows) : False := by
  let bound := (rows.map fun e => index e.1).sum
  obtain ⟨e, hit, same⟩ := closed (.leaf bound) (branching bound)
  have equal : St.leaf bound = e.1 := same
  have small : index e.1 ≤ bound := List.le_sum_of_mem (List.mem_map.mpr ⟨e, hit, rfl⟩)
  rw [← equal] at small
  simp [index] at small

/-- **No negative answer to a possibility** at a state that steps to every leaf. -/
theorem no_negative_possibility {p : Question PEmpty.{1}} {z : sys.Term} (branching : Branching z)
    (r : Receipt (bare sys) (.dia () p) z false) : False := by
  cases r with
  | coverage rows closed _ => exact no_frontier branching rows closed

/-- **No question has receipts of opposite signs** at two states that step to every leaf. -/
theorem no_opposite (p : Question PEmpty.{1}) : ∀ {z z' : sys.Term} {b b' : Bool}, Branching z →
    Branching z' → Receipt (bare sys) p z b → Receipt (bare sys) p z' b' → b ≠ b' → False := by
  induction p with
  | top =>
    intro z z' b b' _ _ r r' differ
    cases r
    cases r'
    exact differ rfl
  | atom a => exact a.elim
  | neg p ih =>
    intro z z' b b' hz hz' r r' differ
    cases r with
    | flip r =>
      cases r' with
      | flip r' => exact ih hz hz' r r' fun same => differ (by rw [same])
  | conj p q left right =>
    intro z z' b b' hz hz' r r' differ
    cases r with
    | both l₁ r₁ =>
      cases r' with
      | both => exact differ rfl
      | left l₂ => exact left hz hz' l₁ l₂ (by decide)
      | right r₂ => exact right hz hz' r₁ r₂ (by decide)
    | left l₁ =>
      cases r' with
      | both l₂ _ => exact left hz hz' l₁ l₂ (by decide)
      | left _ => exact differ rfl
      | right _ => exact differ rfl
    | right r₁ =>
      cases r' with
      | both _ r₂ => exact right hz hz' r₁ r₂ (by decide)
      | left _ => exact differ rfl
      | right _ => exact differ rfl
  | dia label p _ =>
    intro z z' b b' hz hz' r r' differ
    cases label
    cases b
    · exact no_negative_possibility hz r
    · cases b'
      · exact no_negative_possibility hz' r'
      · exact differ rfl

/-- Two steps in a row, in the identity context. -/
def twoSteps : Experiment (Coinduction.identityOnly sys) PEmpty.{1} () :=
  ⟨(), (), .dia () (.dia () .top)⟩

theorem busy_twoSteps : twoSteps.holds (bare sys).valuation St.busy :=
  ⟨St.start, Step.busyStart, St.stop, Step.startStop, trivial⟩

theorem quiet_not_twoSteps : ¬ twoSteps.holds (bare sys).valuation St.quiet := by
  rintro ⟨_, step, _, step', _⟩
  cases step
  cases step'

theorem distinguished :
    ¬ ContextuallyEquivalent (Coinduction.identityOnly sys) (bare sys).valuation () St.quiet
      St.busy :=
  fun ⟨_, _, same⟩ => quiet_not_twoSteps ((same twoSteps).mpr busy_twoSteps)

theorem no_separator :
    ¬ Nonempty (Separator (Coinduction.identityOnly sys) (bare sys) () St.quiet St.busy) := by
  rintro ⟨s⟩
  exact no_opposite s.experiment.test (z := St.quiet) (z' := St.busy) branching_quiet
    branching_busy s.left s.right (Side.leftSign_ne_rightSign s.accepts)

theorem not_finite : ¬ (logic (bare sys).valuation).ImageFiniteModulo := by
  intro finite
  obtain ⟨rows, closed⟩ := (ModalReceipts.finite_iff (bare_supplied sys)).mp finite St.quiet
  exact no_frontier branching_quiet rows closed

/-- **The converse needs finite branching.** The evidence supplies every actual step, both states
are admitted, a test tells them apart, and still no separator exists: every test that tells them
apart needs a complete frontier at a state with infinitely many successors. -/
theorem converse_fails :
    Supplied (bare sys) ∧ ¬ (logic (bare sys).valuation).ImageFiniteModulo ∧
      (Coinduction.identityOnly sys).admits () St.quiet ∧
      (Coinduction.identityOnly sys).admits () St.busy ∧
      ¬ ContextuallyEquivalent (Coinduction.identityOnly sys) (bare sys).valuation () St.quiet
        St.busy ∧
      ¬ Nonempty (Separator (Coinduction.identityOnly sys) (bare sys) () St.quiet St.busy) :=
  ⟨bare_supplied sys, not_finite, trivial, trivial, distinguished, no_separator⟩

end InfiniteBranching

/-! ## Presented separations and their joint validation -/

section Claims

variable {S : GSLT.{0}} {Atom : Type u} {A : ContextAction S} {R : Readings.{u,v} S Atom}
  {i : A.Interface}

/-- **One answer**, checked on its own: a receipt with the question, the state and the sign it is
about. -/
structure Answer (R : Readings.{u,v} S Atom) where
  question : Question Atom
  subject : S.Term
  sign : Bool
  receipt : Receipt R question subject sign

/-- Read an answer as a receipt for the given question, state and sign, when they agree. -/
def Answer.read (a : Answer R) {p : Question Atom} {z : S.Term} {b : Bool}
    (hp : a.question = p) (hz : a.subject = z) (hb : a.sign = b) : Receipt R p z b := by
  subst hp hz hb
  exact a.receipt

theorem Answer.mk_read (a : Answer R) {p : Question Atom} {z : S.Term} {b : Bool}
    (hp : a.question = p) (hz : a.subject = z) (hb : a.sign = b) :
    (⟨p, z, b, a.read hp hz hb⟩ : Answer R) = a := by
  subst hp hz hb
  rfl

/-- **A presented separation**: an experiment, an orientation and two answers, each checked on its
own. Nothing ties the answers to the experiment, to the stated endpoints or to each other until
the claim is validated. -/
structure Claim (A : ContextAction S) (R : Readings.{u,v} S Atom) (i : A.Interface) where
  experiment : Experiment A Atom i
  accepts : Side
  left : Answer R
  right : Answer R

/-- **Why a presented separation is refused.** -/
inductive Refusal where
  /-- The endpoint on this side is not an admitted program. -/
  | notAdmitted (side : Side)
  /-- The answer on this side is for another test than the experiment's. -/
  | otherTest (side : Side)
  /-- The answer on this side is about another state than the experiment's context around the
  stated endpoint: another context, or another endpoint. -/
  | otherState (side : Side)
  /-- Both answers have this sign. -/
  | sameSign (sign : Bool)
  /-- The signs are opposite, and the orientation names the rejected endpoint. -/
  | swapped
  deriving DecidableEq, Repr

namespace Claim

variable (c : Claim A R i) (x y : S.Term)

/-- Both endpoints are admitted and each answer is for the experiment's test and about the
experiment's context around its stated endpoint. -/
structure Matched : Prop where
  admittedLeft : A.admits i x
  admittedRight : A.admits i y
  leftTest : c.left.question = c.experiment.test
  leftState : c.left.subject = A.plug c.experiment.context x
  rightTest : c.right.question = c.experiment.test
  rightState : c.right.subject = A.plug c.experiment.context y

/-- **A valid claim**: matched, with the signs the orientation gives. -/
structure Valid : Prop extends Matched c x y where
  leftSign : c.left.sign = c.accepts.leftSign
  rightSign : c.right.sign = c.accepts.rightSign

variable [DecidableEq Atom] [DecidableEq S.Term] [∀ z, Decidable (A.admits i z)]

/-- **Joint validation.** Admission of both endpoints, then the test and the state of each answer,
then the signs: two answers of one sign are refused, and opposite signs must agree with the
orientation. A valid claim is returned as a separator retaining both presented receipts. -/
def check : Except Refusal (Separator A R i x y) :=
  if hx : A.admits i x then
    if hy : A.admits i y then
      if ql : c.left.question = c.experiment.test then
        if sl : c.left.subject = A.plug c.experiment.context x then
          if qr : c.right.question = c.experiment.test then
            if sr : c.right.subject = A.plug c.experiment.context y then
              if same : c.left.sign = c.right.sign then .error (.sameSign c.left.sign)
              else if bl : c.left.sign = c.accepts.leftSign then
                .ok ⟨c.experiment, c.accepts, c.left.read ql sl bl,
                  c.right.read qr sr (Side.rightSign_of_ne bl same), hx, hy⟩
              else .error .swapped
            else .error (.otherState .right)
          else .error (.otherTest .right)
        else .error (.otherState .left)
      else .error (.otherTest .left)
    else .error (.notAdmitted .right)
  else .error (.notAdmitted .left)

/-- The reason a claim is refused, if it is. -/
def verdict : Option Refusal :=
  match c.check x y with
  | .ok _ => none
  | .error reason => some reason

variable {c x y}

/-- **A returned separator is the presented one**: same experiment, same orientation, and the two
presented receipts. -/
theorem check_sound {s : Separator A R i x y} (h : c.check x y = .ok s) :
    s.experiment = c.experiment ∧ s.accepts = c.accepts ∧
      (⟨_, _, _, s.left⟩ : Answer R) = c.left ∧ (⟨_, _, _, s.right⟩ : Answer R) = c.right := by
  unfold check at h
  split_ifs at h with hx hy ql sl qr sr same bl
  cases h
  exact ⟨rfl, rfl, Answer.mk_read .., Answer.mk_read ..⟩

/-- **The check accepts exactly the valid claims.** -/
theorem check_ok_iff : (∃ s, c.check x y = .ok s) ↔ c.Valid x y := by
  constructor
  · rintro ⟨s, h⟩
    unfold check at h
    split_ifs at h with hx hy ql sl qr sr same bl
    cases h
    exact ⟨⟨hx, hy, ql, sl, qr, sr⟩, bl, Side.rightSign_of_ne bl same⟩
  · rintro ⟨⟨hx, hy, ql, sl, qr, sr⟩, bl, br⟩
    have differ : ¬ c.left.sign = c.right.sign := by
      rw [bl, br]
      exact Side.leftSign_ne_rightSign _
    unfold check
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left ql, dite_eq_left sl, dite_eq_left qr,
      dite_eq_left sr, dite_eq_right differ, dite_eq_left bl]
    exact ⟨_, rfl⟩

theorem verdict_eq_none_iff : c.verdict x y = none ↔ c.Valid x y := by
  rw [← check_ok_iff]
  unfold verdict
  split <;> simp_all

/-- **Two answers of one sign** are refused with that sign, once both match. -/
theorem check_sameSign_iff {b : Bool} :
    c.check x y = .error (.sameSign b) ↔ c.Matched x y ∧ c.left.sign = b ∧ c.right.sign = b := by
  constructor
  · intro h
    unfold check at h
    split_ifs at h with hx hy ql sl qr sr same bl
    all_goals cases h
    exact ⟨⟨hx, hy, ql, sl, qr, sr⟩, rfl, same.symm⟩
  · rintro ⟨⟨hx, hy, ql, sl, qr, sr⟩, rfl, same⟩
    unfold check
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left ql, dite_eq_left sl, dite_eq_left qr,
      dite_eq_left sr, dite_eq_left same.symm]

/-- **A swapped orientation** is refused, once both answers match and their signs are opposite. -/
theorem check_swapped_iff :
    c.check x y = .error .swapped ↔
      c.Matched x y ∧ c.left.sign ≠ c.right.sign ∧ c.left.sign ≠ c.accepts.leftSign := by
  constructor
  · intro h
    unfold check at h
    split_ifs at h with hx hy ql sl qr sr same bl
    all_goals cases h
    exact ⟨⟨hx, hy, ql, sl, qr, sr⟩, same, bl⟩
  · rintro ⟨⟨hx, hy, ql, sl, qr, sr⟩, differ, swapped⟩
    unfold check
    rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left ql, dite_eq_left sl, dite_eq_left qr,
      dite_eq_left sr, dite_eq_right differ, dite_eq_right swapped]

/-- **An answer about another state** is refused, once the endpoints are admitted and the left
answer is for the experiment's test. -/
theorem check_otherState_left (hx : A.admits i x) (hy : A.admits i y)
    (ql : c.left.question = c.experiment.test)
    (sl : c.left.subject ≠ A.plug c.experiment.context x) :
    c.check x y = .error (.otherState .left) := by
  unfold check
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_left ql, dite_eq_right sl]

/-- **An answer for another test** is refused, once the endpoints are admitted. -/
theorem check_otherTest_left (hx : A.admits i x) (hy : A.admits i y)
    (ql : c.left.question ≠ c.experiment.test) :
    c.check x y = .error (.otherTest .left) := by
  unfold check
  rw [dite_eq_left hx, dite_eq_left hy, dite_eq_right ql]

/-- **A claim whose experiment answers both endpoints alike is refused.** -/
theorem check_refuses
    (alike : c.experiment.holds R.valuation x ↔ c.experiment.holds R.valuation y)
    (s : Separator A R i x y) : c.check x y ≠ .ok s := by
  intro h
  obtain ⟨same, -⟩ := check_sound h
  exact s.distinguishes (by rw [same]; exact alike)

end Claim

end Claims

/-! ## Readout translations -/

section Readouts

universe a b c d

variable {X : Type a} {Y : Type b} {O : Type c} {O' : Type d}

/-- **The square of a readout translation**: on the realized states, reading the image of a state
in the receiving presentation is the translation `h` of the source reading. -/
def ReadoutSquare (u : X → Y) (o : X → O) (o' : Y → O') (h : O → O') (realized : Set X) : Prop :=
  ∀ z ∈ realized, o' (u z) = h (o z)

variable {u : X → Y} {o : X → O} {o' : Y → O'} {h : O → O'} {realized : Set X}

namespace ReadoutSquare

variable (square : ReadoutSquare u o o' h realized) {p q : X} (hp : p ∈ realized)
  (hq : q ∈ realized)
include square hp hq

/-- Equal source readings stay equal. -/
theorem map_eq (same : o p = o q) : o' (u p) = o' (u q) := by
  rw [square p hp, square q hq, same]

/-- A receiving distinction reflects to the source. -/
theorem reflect (differ : o' (u p) ≠ o' (u q)) : o p ≠ o q :=
  fun same => differ (square.map_eq hp hq same)

/-- **A distinction is carried exactly when the translation keeps the two readings apart.** -/
theorem distinct_iff : o' (u p) ≠ o' (u q) ↔ h (o p) ≠ h (o q) := by
  rw [square p hp, square q hq]

/-- A translation injective on the realized readings carries every distinction. -/
theorem carries (injective : Set.InjOn h (o '' realized)) (differ : o p ≠ o q) :
    o' (u p) ≠ o' (u q) := by
  rw [square.distinct_iff hp hq]
  exact fun same => differ (injective ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩ same)

end ReadoutSquare

end Readouts

/-! ## Carrying a separator -/

section Carrying

variable {S T : GSLT.{0}} {Atom : Type u} {A : ContextAction S} {B : ContextAction T}
  {R : Readings.{u,v} S Atom} {D : Readings.{u,w} T Atom} {i : A.Interface} {x y : S.Term}

/-- **The readout of an experiment**: whether it holds of a program, as a sign. -/
noncomputable def Experiment.readout (e : Experiment A Atom i) (V : Atom → EquationPredicate S)
    (z : S.Term) : Bool :=
  @decide (e.holds V z) (Classical.propDecidable _)

theorem Experiment.readout_eq_true_iff (e : Experiment A Atom i) (V : Atom → EquationPredicate S)
    (z : S.Term) : e.readout V z = true ↔ e.holds V z :=
  @decide_eq_true_iff _ (Classical.propDecidable _)

namespace Separator

/-- **The readout square of a separator along an interpretation**: the receiving readout of the
mapped experiment at the image of each endpoint is the translation `h` of the source readout,
which the separator fixes to its two signs. -/
def Square (I : Interpretation A B) (s : Separator A R i x y) (h : Bool → Bool)
    (D : Readings.{u,w} T Atom) : Prop :=
  ((s.experiment.map I).holds D.valuation (I.map.mapTerm x) ↔ h s.accepts.leftSign = true) ∧
    ((s.experiment.map I).holds D.valuation (I.map.mapTerm y) ↔ h s.accepts.rightSign = true)

variable (I : Interpretation A B) (s : Separator A R i x y) {h : Bool → Bool}

/-- The source readout of the experiment at the endpoints is the pair of signs. -/
theorem readout_left : s.experiment.readout R.valuation x = s.accepts.leftSign :=
  Bool.eq_iff_iff.mpr ((s.experiment.readout_eq_true_iff _ _).trans s.holds_left)

theorem readout_right : s.experiment.readout R.valuation y = s.accepts.rightSign :=
  Bool.eq_iff_iff.mpr ((s.experiment.readout_eq_true_iff _ _).trans s.holds_right)

/-- **The square of a separator from a readout square.** If, on the realized states, the receiving
readout of the mapped experiment at the image of a state is the translation `h` of its source
readout, and both endpoints are realized, then the separator's square holds for `h`. -/
theorem square_of_readout {realized : Set S.Term}
    (square : ReadoutSquare I.map.mapTerm (s.experiment.readout R.valuation)
      ((s.experiment.map I).readout D.valuation) h realized)
    (hx : x ∈ realized) (hy : y ∈ realized) : s.Square I h D :=
  ⟨((s.experiment.map I).readout_eq_true_iff _ _).symm.trans
      (by rw [square x hx, s.readout_left]),
    ((s.experiment.map I).readout_eq_true_iff _ _).symm.trans
      (by rw [square y hy, s.readout_right])⟩

/-- **The square of a separator is the readout square on its two endpoints.** -/
theorem square_iff_readout : s.Square I h D ↔
    ReadoutSquare I.map.mapTerm (s.experiment.readout R.valuation)
      ((s.experiment.map I).readout D.valuation) h {x, y} := by
  refine ⟨fun square z realized => ?_,
    fun square => s.square_of_readout I square (Set.mem_insert x {y})
      (Set.mem_insert_of_mem x (Set.mem_singleton y))⟩
  rcases realized with rfl | rfl
  · rw [s.readout_left]
    exact Bool.eq_iff_iff.mpr (((s.experiment.map I).readout_eq_true_iff _ _).trans square.1)
  · rw [s.readout_right]
    exact Bool.eq_iff_iff.mpr (((s.experiment.map I).readout_eq_true_iff _ _).trans square.2)

/-- **The orientation of a receiving separator is the source orientation read through `h`.** -/
theorem carried_orientation (square : s.Square I h D)
    (s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y))
    (same : s'.experiment = s.experiment.map I) :
    s'.accepts.leftSign = h s.accepts.leftSign := by
  have read := s'.holds_left
  rw [same] at read
  exact Bool.eq_iff_iff.mpr (read.symm.trans square.1)

/-- **A separator is carried only when the readout translation keeps the distinction.** -/
theorem keeps_of_carried (square : s.Square I h D)
    (s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y))
    (same : s'.experiment = s.experiment.map I) : h true ≠ h false := by
  intro collapse
  apply s'.distinguishes
  rw [same, square.1, square.2]
  cases s.accepts <;> simp [Side.leftSign, Side.rightSign, collapse]

/-- **A separator is carried exactly when the receiving readout keeps the distinction**, with
receiving evidence that supplies true literals and actual steps under finite branching. -/
theorem carried_iff (square : s.Square I h D) (supply : Supplied D)
    (finite : (logic D.valuation).ImageFiniteModulo) :
    (∃ s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y),
      s'.experiment = s.experiment.map I) ↔ h true ≠ h false := by
  constructor
  · rintro ⟨s', same⟩
    exact s.keeps_of_carried I square s' same
  · intro keeps
    let side := Side.ofLeftSign (h s.accepts.leftSign)
    have rightSign : side.rightSign = h s.accepts.rightSign := by
      simp only [side]
      cases s.accepts <;> cases ht : h true <;> cases hf : h false <;>
        simp_all [Side.ofLeftSign, Side.leftSign, Side.rightSign]
    have receipt := fun (z : T.Term) (b : Bool)
        (read : (s.experiment.map I).holds D.valuation z ↔ b = true) =>
      (ModalReceipts.exists_iff (p := (s.experiment.map I).test)
        (x := B.plug (s.experiment.map I).context z) (b := b) supply finite).mpr read
    obtain ⟨l⟩ := receipt (I.map.mapTerm x) side.leftSign
      (by rw [Side.leftSign_ofLeftSign]; exact square.1)
    obtain ⟨r⟩ := receipt (I.map.mapTerm y) side.rightSign (by rw [rightSign]; exact square.2)
    exact ⟨⟨s.experiment.map I, side, l, r, I.admits s.admittedLeft, I.admits s.admittedRight⟩,
      rfl⟩

/-- **Carry both receipts.** When both chosen receipts have images, the mapped experiment has a
receiving separator with the same orientation; no finiteness is needed. -/
noncomputable def transport (keep : ModalReceipts.Receipt.Selector R)
    (leftImages : ModalReceipts.Receipt.Images I.map.equationMap D keep (s.left.uses keep))
    (rightImages : ModalReceipts.Receipt.Images I.map.equationMap D keep (s.right.uses keep)) :
    Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y) where
  experiment := s.experiment.map I
  accepts := s.accepts
  left := carryPlugged I s.left keep leftImages
  right := carryPlugged I s.right keep rightImages
  admittedLeft := I.admits s.admittedLeft
  admittedRight := I.admits s.admittedRight

end Separator

/-- A receipt about the image of a plugged state is a receipt about the mapped context around the
image of the program. -/
def Interpretation.plugged (I : Interpretation A B) {e : Experiment A Atom i} {z : S.Term}
    {b : Bool} (r : Receipt D e.test (I.map.mapTerm (A.plug e.context z)) b) :
    Receipt D (e.map I).test (B.plug (e.map I).context (I.map.mapTerm z)) b := by
  change Receipt D e.test (B.plug (I.context e.context) (I.map.mapTerm z)) b
  rw [← I.plug]
  exact r

/-- **A carrier of single answers** along an interpretation and a readout translation `h`: each
receipt either arrives as a receipt about the image state whose sign is the translation of its
source sign, or is left pending. With the default translation, the identity, every sign is kept. -/
structure Carrier (I : Interpretation A B) (R : Readings.{u,v} S Atom)
    (D : Readings.{u,w} T Atom) (h : Bool → Bool := id) where
  /-- The receipt about the image state, or nothing while this half is pending. -/
  carry : {p : Question Atom} → {z : S.Term} → {b : Bool} → Receipt R p z b →
    Option (Receipt D p (I.map.mapTerm z) (h b))

/-- **What carrying a presented separation produces**: a receiving separator; a partial transport
that keeps the answers that arrived while the joint result is pending; two arrived answers of one
sign, which show that the experiment does not separate the images; or a refusal. -/
inductive Outcome (B : ContextAction T) (D : Readings.{u,w} T Atom) (i : B.Interface)
    (x y : T.Term) where
  | separator (s : Separator B D i x y)
  | pending (experiment : Experiment B Atom i)
      (left : Option (Σ b, Receipt D experiment.test (B.plug experiment.context x) b))
      (right : Option (Σ b, Receipt D experiment.test (B.plug experiment.context y) b))
  | notCarried (experiment : Experiment B Atom i) (sign : Bool)
      (left : Receipt D experiment.test (B.plug experiment.context x) sign)
      (right : Receipt D experiment.test (B.plug experiment.context y) sign)
  | refused (reason : Refusal)

/-- The visible shape of an outcome: the orientation of a separator, the signs of the halves kept
by a partial transport, the one sign of a result that is not carried, or the reason of a
refusal. -/
inductive Shape where
  | separator (accepts : Side)
  | pending (left right : Option Bool)
  | notCarried (sign : Bool)
  | refused (reason : Refusal)
  deriving DecidableEq, Repr

def Outcome.shape {i : B.Interface} {x y : T.Term} : Outcome B D i x y → Shape
  | .separator s => .separator s.accepts
  | .pending _ l r => .pending (l.map (·.1)) (r.map (·.1))
  | .notCarried _ b _ _ => .notCarried b
  | .refused reason => .refused reason

/-- **Every half kept by a partial transport is a sound answer** at its receiving state. -/
theorem Outcome.pending_sound {i : B.Interface} {x y : T.Term} {e : Experiment B Atom i}
    {l : Option (Σ b, Receipt D e.test (B.plug e.context x) b)}
    {r : Option (Σ b, Receipt D e.test (B.plug e.context y) b)} :
    (∀ a ∈ l, (e.holds D.valuation x ↔ a.1 = true)) ∧
      (∀ a ∈ r, (e.holds D.valuation y ↔ a.1 = true)) :=
  ⟨fun a _ => a.2.sound, fun a _ => a.2.sound⟩

/-- **Completing a pending result.** With one receiving answer of sign `b` at the first state, a
receiving separator for the experiment exists exactly when both states are admitted and the other
state has a receiving receipt of the opposite sign. A receipt of the same sign there rules it out. -/
theorem complete_iff {i : B.Interface} {e : Experiment B Atom i} {x' y' : T.Term} {b : Bool}
    (kept : Receipt D e.test (B.plug e.context x') b) :
    (∃ s' : Separator B D i x' y', s'.experiment = e) ↔
      B.admits i x' ∧ B.admits i y' ∧ Nonempty (Receipt D e.test (B.plug e.context y') (!b)) := by
  constructor
  · rintro ⟨s', rfl⟩
    refine ⟨s'.admittedLeft, s'.admittedRight, ?_⟩
    have agree : s'.accepts.leftSign = b := by
      cases hb : b <;> cases hs : s'.accepts.leftSign
      · rfl
      · exact (Receipt.consistent (hs ▸ s'.left) (hb ▸ kept)).elim
      · exact (Receipt.consistent (hb ▸ kept) (hs ▸ s'.left)).elim
      · rfl
    have right := s'.right
    rw [Side.rightSign_eq_not, agree] at right
    exact ⟨right⟩
  · rintro ⟨hx, hy, ⟨r⟩⟩
    cases b
    · exact ⟨⟨e, .right, kept, r, hx, hy⟩, rfl⟩
    · exact ⟨⟨e, .left, kept, r, hx, hy⟩, rfl⟩

/-- **A result that is not carried is final**: its two receipts of one sign rule out every
separator for its experiment. -/
theorem Outcome.notCarried_sound {i : B.Interface} {e : Experiment B Atom i} {x' y' : T.Term}
    {b : Bool} (l : Receipt D e.test (B.plug e.context x') b)
    (r : Receipt D e.test (B.plug e.context y') b) :
    ¬ ∃ s' : Separator B D i x' y', s'.experiment = e := by
  rw [complete_iff l]
  rintro ⟨-, -, ⟨r'⟩⟩
  cases b
  · exact Receipt.consistent r' r
  · exact Receipt.consistent r r'

namespace Separator

variable (I : Interpretation A B) (s : Separator A R i x y)

/-- The claim the receiving presentation checks once both halves arrived along a translation `h`:
the mapped experiment, the source orientation read through `h`, and the two arrived answers. -/
def receivingClaim (h : Bool → Bool)
    (l : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context x))
      (h s.accepts.leftSign))
    (r : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context y))
      (h s.accepts.rightSign)) : Claim B D (I.interface i) :=
  ⟨s.experiment.map I, s.accepts.translate h, ⟨_, _, _, I.plugged l⟩, ⟨_, _, _, I.plugged r⟩⟩

/-- **Arrived halves of opposite translated signs pass the receiving joint check.** -/
theorem receivingClaim_valid {h : Bool → Bool} (differ : h s.accepts.leftSign ≠ h s.accepts.rightSign)
    (l : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context x))
      (h s.accepts.leftSign))
    (r : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context y))
      (h s.accepts.rightSign)) :
    (s.receivingClaim I h l r).Valid (I.map.mapTerm x) (I.map.mapTerm y) :=
  ⟨⟨I.admits s.admittedLeft, I.admits s.admittedRight, rfl, rfl, rfl, rfl⟩,
    (Side.leftSign_translate h s.accepts).symm,
    Side.rightSign_of_ne (Side.leftSign_translate h s.accepts).symm differ⟩

/-- **Receipts of the translated signs at the two images bear out the readout square** of the
separator for `h`. -/
theorem square_of_receipts {h : Bool → Bool}
    (l : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context x))
      (h s.accepts.leftSign))
    (r : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context y))
      (h s.accepts.rightSign)) : s.Square I h D :=
  ⟨(I.plugged l).sound, (I.plugged r).sound⟩

/-- **Every receiving separator of the mapped experiment has the source orientation read through
`h`**, once receipts of the translated signs exist at the two images (`carried_orientation`). -/
theorem orientation_of_receipts {h : Bool → Bool}
    (l : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context x))
      (h s.accepts.leftSign))
    (r : Receipt D s.experiment.test (I.map.mapTerm (A.plug s.experiment.context y))
      (h s.accepts.rightSign))
    (s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y))
    (same : s'.experiment = s.experiment.map I) : s'.accepts = s.accepts.translate h :=
  Side.leftSign_injective ((s.carried_orientation I (s.square_of_receipts I l r) s' same).trans
    (Side.leftSign_translate h s.accepts).symm)

variable [DecidableEq Atom] [DecidableEq T.Term] [∀ z, Decidable (B.admits (I.interface i) z)]

/-- **Carry a separator.** Each half travels on its own. When both arrive with one translated
sign, the experiment does not separate the images and the result is not carried. When they arrive
with opposite signs, the receiving claim is checked again in the receiving presentation and
presented as a receiving separator. Otherwise the halves that arrived are kept and the joint
result is pending. -/
def carry {h : Bool → Bool} (carrier : Carrier I R D h) :
    Outcome B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y) :=
  match carrier.carry s.left, carrier.carry s.right with
  | some l, some r =>
      if same : h s.accepts.leftSign = h s.accepts.rightSign then
        .notCarried (s.experiment.map I) (h s.accepts.leftSign) (I.plugged l)
          (same ▸ I.plugged r)
      else
        match (s.receivingClaim I h l r).check (I.map.mapTerm x) (I.map.mapTerm y) with
        | .ok s' => .separator s'
        | .error reason => .refused reason
  | l, r => .pending (s.experiment.map I) (l.map fun l => ⟨_, I.plugged l⟩)
      (r.map fun r => ⟨_, I.plugged r⟩)

/-- **Both halves arrived along a translation that keeps the signs apart**: a receiving separator
of the mapped experiment whose orientation is the source orientation read through `h`, the only
one any receiving separator of that experiment can have (`orientation_of_receipts`), retaining the
two arrived receipts. -/
theorem carry_of_keeps {h : Bool → Bool} (carrier : Carrier I R D h) {l r}
    (keeps : h true ≠ h false) (arrivedLeft : carrier.carry s.left = some l)
    (arrivedRight : carrier.carry s.right = some r) :
    ∃ s', s.carry I carrier = .separator s' ∧ s'.experiment = s.experiment.map I ∧
      s'.accepts = s.accepts.translate h ∧
      (⟨_, _, _, s'.left⟩ : Answer D) = ⟨_, _, _, I.plugged l⟩ ∧
      (⟨_, _, _, s'.right⟩ : Answer D) = ⟨_, _, _, I.plugged r⟩ := by
  have differ := Side.translate_keeps keeps s.accepts
  obtain ⟨s', checked⟩ := Claim.check_ok_iff.mpr (s.receivingClaim_valid I differ l r)
  obtain ⟨same, orientation, left, right⟩ := Claim.check_sound checked
  refine ⟨s', ?_, same, orientation, left, right⟩
  unfold carry
  rw [arrivedLeft, arrivedRight]
  simp only [dite_eq_right differ, checked]

/-- **Both halves arrived along a carrier that keeps every sign**: a receiving separator of the
mapped experiment with the same orientation and the two arrived receipts. -/
theorem carry_of_arrived (carrier : Carrier I R D) {l r}
    (arrivedLeft : carrier.carry s.left = some l)
    (arrivedRight : carrier.carry s.right = some r) :
    ∃ s', s.carry I carrier = .separator s' ∧ s'.experiment = s.experiment.map I ∧
      s'.accepts = s.accepts ∧ (⟨_, _, _, s'.left⟩ : Answer D) = ⟨_, _, _, I.plugged l⟩ ∧
      (⟨_, _, _, s'.right⟩ : Answer D) = ⟨_, _, _, I.plugged r⟩ := by
  obtain ⟨s', carried, same, orientation, left, right⟩ :=
    s.carry_of_keeps I carrier (by decide) arrivedLeft arrivedRight
  exact ⟨s', carried, same, orientation.trans (Side.translate_id s.accepts), left, right⟩

/-- **Both halves arrived along a negation**: a receiving separator of the mapped experiment with
the swapped orientation. -/
theorem carry_of_negation (carrier : Carrier I R D not) {l r}
    (arrivedLeft : carrier.carry s.left = some l)
    (arrivedRight : carrier.carry s.right = some r) :
    ∃ s', s.carry I carrier = .separator s' ∧ s'.experiment = s.experiment.map I ∧
      s'.accepts = s.accepts.swap := by
  obtain ⟨s', carried, same, orientation, -⟩ :=
    s.carry_of_keeps I carrier (by decide) arrivedLeft arrivedRight
  exact ⟨s', carried, same, orientation.trans (Side.translate_not s.accepts)⟩

/-- **Both halves arrived along a translation that identifies the signs**, a constant one for
instance: the result is not carried, with the one translated sign, and no receiving separator
exists for the mapped experiment. -/
theorem carry_of_collapses {h : Bool → Bool} (carrier : Carrier I R D h) {l r}
    (collapse : h true = h false) (arrivedLeft : carrier.carry s.left = some l)
    (arrivedRight : carrier.carry s.right = some r) :
    (s.carry I carrier).shape = .notCarried (h s.accepts.leftSign) ∧
      ¬ ∃ s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y),
        s'.experiment = s.experiment.map I := by
  refine ⟨?_, fun ⟨s', same⟩ =>
    s.keeps_of_carried I (s.square_of_receipts I l r) s' same collapse⟩
  unfold carry
  rw [arrivedLeft, arrivedRight]
  simp only [dite_eq_left (Side.translate_collapses collapse s.accepts), Outcome.shape]

/-- **Partial transport.** When the accepting-side half arrives and the other is pending, the
outcome keeps the arrived half with its translated sign; it is a sound answer at its receiving
state; and a receiving separator for the mapped experiment exists exactly when the other image
state has a receiving receipt of the opposite sign. -/
theorem partial_transport {h : Bool → Bool} (carrier : Carrier I R D h) {l}
    (arrived : carrier.carry s.left = some l) (missing : carrier.carry s.right = none) :
    s.carry I carrier = .pending (s.experiment.map I) (some ⟨_, I.plugged l⟩) none ∧
      ((s.experiment.map I).holds D.valuation (I.map.mapTerm x) ↔
        h s.accepts.leftSign = true) ∧
      ((∃ s' : Separator B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y),
          s'.experiment = s.experiment.map I) ↔
        Nonempty (Receipt D (s.experiment.map I).test
          (B.plug (s.experiment.map I).context (I.map.mapTerm y)) (!h s.accepts.leftSign))) := by
  refine ⟨?_, (I.plugged l).sound, ?_⟩
  · unfold carry
    rw [arrived, missing]
    rfl
  · rw [complete_iff (I.plugged l)]
    exact ⟨fun completed => completed.2.2,
      fun other => ⟨I.admits s.admittedLeft, I.admits s.admittedRight, other⟩⟩

/-- The mirror case: the right half arrived and the left one is pending. -/
theorem partial_transport_right {h : Bool → Bool} (carrier : Carrier I R D h) {r}
    (missing : carrier.carry s.left = none) (arrived : carrier.carry s.right = some r) :
    s.carry I carrier = .pending (s.experiment.map I) none (some ⟨_, I.plugged r⟩) ∧
      ((s.experiment.map I).holds D.valuation (I.map.mapTerm y) ↔
        h s.accepts.rightSign = true) := by
  refine ⟨?_, (I.plugged r).sound⟩
  unfold carry
  rw [missing, arrived]
  rfl

/-- Carrying never refuses a separator that passed the source check, along any translation. -/
theorem carry_ne_refused {h : Bool → Bool} (carrier : Carrier I R D h) (reason : Refusal) :
    s.carry I carrier ≠ .refused reason := by
  intro refused
  unfold carry at refused
  split at refused
  next l r _ _ =>
    split at refused
    · cases refused
    · next differ =>
      obtain ⟨s', checked⟩ := Claim.check_ok_iff.mpr (s.receivingClaim_valid I differ l r)
      rw [checked] at refused
      cases refused
  next => cases refused

end Separator

variable [DecidableEq Atom] [DecidableEq S.Term] [∀ z, Decidable (A.admits i z)]
  [DecidableEq T.Term]

/-- **Transport a presented separation.** Validate it jointly in the source presentation, refuse
it with the reason of the check, or carry the validated separator. -/
def Claim.transport (I : Interpretation A B) [∀ z, Decidable (B.admits (I.interface i) z)]
    {h : Bool → Bool} (carrier : Carrier I R D h) (c : Claim A R i) (x y : S.Term) :
    Outcome B D (I.interface i) (I.map.mapTerm x) (I.map.mapTerm y) :=
  match c.check x y with
  | .error reason => .refused reason
  | .ok s => s.carry I carrier

/-- **Invalid input is refused, with the reason of the source check, and only invalid input**,
along any translation. -/
theorem Claim.transport_refused_iff (I : Interpretation A B)
    [∀ z, Decidable (B.admits (I.interface i) z)] {h : Bool → Bool} (carrier : Carrier I R D h)
    (c : Claim A R i) (x y : S.Term) (reason : Refusal) :
    c.transport I carrier x y = .refused reason ↔ c.check x y = .error reason := by
  unfold Claim.transport
  split
  · rename_i r checked
    rw [checked]
    exact ⟨fun same => by cases same; rfl, fun same => by cases same; rfl⟩
  · rename_i s checked
    rw [checked]
    exact ⟨fun same => absurd same (s.carry_ne_refused I carrier reason), fun same => by cases same⟩

/-- A presented separation that passes the source check is carried as validated. -/
theorem Claim.transport_ok (I : Interpretation A B) [∀ z, Decidable (B.admits (I.interface i) z)]
    {h : Bool → Bool} (carrier : Carrier I R D h) {c : Claim A R i} {x y : S.Term}
    {s : Separator A R i x y} (checked : c.check x y = .ok s) :
    c.transport I carrier x y = s.carry I carrier := by
  unfold Claim.transport
  rw [checked]

end Carrying

/-! ## Decisive answers -/

section Decisive

variable {S : GSLT.{0}} {Atom : Type u} {R : Readings.{u,v} S Atom}

/-- A question without negation. -/
def Positive : Question Atom → Prop
  | .top => True
  | .atom _ => True
  | .conj p q => Positive p ∧ Positive q
  | .neg _ => False
  | .dia _ p => Positive p

theorem coverageSites_both {p q : Question Atom} {z : S.Term} (l : Receipt R p z true)
    (r : Receipt R q z true) :
    coverageSites (Receipt.both l r) = coverageSites l ++ coverageSites r :=
  List.filterMap_append ..

/-- **An accepting answer to a question without negation uses no complete frontier.** -/
theorem coverageSites_eq_nil_of_positive {p : Question Atom} {z : S.Term} {b : Bool}
    (r : Receipt R p z b) (positive : Positive p) (accepting : b = true) :
    coverageSites r = [] := by
  revert positive accepting
  induction r with
  | top => intros; rfl
  | atom _ => intros; rfl
  | both l r ihl ihr =>
    intro positive _
    rw [coverageSites_both, ihl positive.1 rfl, ihr positive.2 rfl]
    rfl
  | left _ _ => intro _ accepting; cases accepting
  | right _ _ => intro _ accepting; cases accepting
  | flip _ _ => intro positive; exact positive.elim
  | witness _ _ ih => intro positive _; exact ih positive rfl
  | coverage _ _ _ _ => intro _ accepting; cases accepting

end Decisive

/-- **Accepting answers to questions without negation carry** along every interpretation that
maps their literals and edges: they use no complete frontier, so no later step can invalidate
them. -/
noncomputable def carryPositive {S T : GSLT.{0}} {Atom : Type u} {A : ContextAction S}
    {B : ContextAction T} {R : Readings.{u,v} S Atom} {D : Readings.{u,w} T Atom}
    {i : A.Interface} {x : S.Term} (I : Interpretation A B)
    (atomic : ∀ {a : Atom} {z : S.Term} {b : Bool}, R.Literal a z b →
      D.Literal a (I.map.mapTerm z) b)
    (edge : ∀ {z : S.Term}, R.Edge z → D.Edge (I.map.mapTerm z))
    (endpoints : ∀ {z : S.Term} (d : R.Edge z), D.target (edge d) = I.map.mapTerm (R.target d))
    {e : Experiment A Atom i} (positive : Positive e.test)
    (r : Receipt R e.test (A.plug e.context x) true) :
    Receipt D (e.map I).test (B.plug (e.map I).context (I.map.mapTerm x)) true :=
  carryDecisive I atomic edge endpoints r (coverageSites_eq_nil_of_positive r positive rfl)

/-! ## An unanswered bound is no evidence -/

section Bounded

variable {S : GSLT.{0}} {Atom : Type u} {R : Readings.{u,v} S Atom}

/-- Delay every answer of a local observation until the bound `n`. -/
def LocalObservation.after (O : LocalObservation R) (n : ℕ) : LocalObservation R where
  answer p z k := if n ≤ k then O.answer p z k else none
  receipt {p z k b} found := by
    by_cases hk : n ≤ k
    · have answered : O.answer p z k = some b := by
        rw [← found]
        exact (ite_eq_left hk).symm
      exact O.receipt answered
    · exact absurd found (by rw [ite_eq_right hk]; nofun)

/-- Delaying keeps every eventual answer. -/
theorem LocalObservation.after_eventually (O : LocalObservation R) (n : ℕ)
    {admitted : S.Term → Prop} (eventually : O.Eventually admitted) :
    (O.after n).Eventually admitted := by
  intro p z b inside receipt
  obtain ⟨k, later⟩ := eventually p z b inside receipt
  refine ⟨max k n, fun k' enough => ?_⟩
  change (if n ≤ k' then O.answer p z k' else none) = some b
  rw [ite_eq_left (le_trans (le_max_right k n) enough)]
  exact later k' (le_trans (le_max_left k n) enough)

/-- **Below the bound the search fails**, whatever the programs and the listing. -/
theorem attempt_after {A : ContextAction S} {i : A.Interface}
    (listing : ℕ → Option (Experiment A Atom i)) (O : LocalObservation R) (n : ℕ)
    (x y : S.Term) {N : ℕ} (early : (Nat.unpair N).2 < n) :
    attempt A listing (O.after n) x y N = none := by
  unfold attempt
  split
  · rfl
  · simp [LocalObservation.after, Nat.not_le.mpr early]

end Bounded

#print axioms Separator.distinguishes
#print axioms Separator.equivCertificates
#print axioms separator_iff
#print axioms InfiniteBranching.converse_fails
#print axioms Claim.check_sound
#print axioms Claim.check_ok_iff
#print axioms Claim.check_sameSign_iff
#print axioms Claim.check_swapped_iff
#print axioms Claim.check_refuses
#print axioms ReadoutSquare.distinct_iff
#print axioms ReadoutSquare.carries
#print axioms Separator.carried_orientation
#print axioms Separator.keeps_of_carried
#print axioms Separator.carried_iff
#print axioms Separator.square_of_readout
#print axioms Separator.square_iff_readout
#print axioms Separator.transport
#print axioms complete_iff
#print axioms Outcome.notCarried_sound
#print axioms Separator.square_of_receipts
#print axioms Separator.orientation_of_receipts
#print axioms Separator.carry_of_keeps
#print axioms Separator.carry_of_arrived
#print axioms Separator.carry_of_negation
#print axioms Separator.carry_of_collapses
#print axioms Separator.partial_transport
#print axioms Separator.partial_transport_right
#print axioms Separator.carry_ne_refused
#print axioms Claim.transport_refused_iff
#print axioms coverageSites_eq_nil_of_positive
#print axioms carryPositive
#print axioms LocalObservation.after_eventually
#print axioms attempt_after

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation
