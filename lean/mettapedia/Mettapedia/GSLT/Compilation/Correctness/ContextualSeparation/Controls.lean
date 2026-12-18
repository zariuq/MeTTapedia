module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Transport
public import Mettapedia.GSLT.Termination.Unions

/-!
# Separating controls on a growing communication language

A small communication language with two channels: a lone output, an input with a continuation,
an empty process and parallel composition. At every stage an output and an input on the same
channel communicate, also inside a parallel composition. From stage one on a new rule lets an
input fire alone. Every step carries the rule that produced it (`Derivation`).

* **The motivating pair** (`Motivating`). A lone output and the empty process are both inert, hence
  bisimilar for unlabelled steps (`unlabelled_bisimilar`). Placing an input on the same channel
  beside each separates them: one composite communicates, the other cannot
  (`certificate`, with the communication edge and the empty complete frontier retained).
* **A wrong channel** separates nothing: with an input on the other channel both composites are
  inert, so no test tells them apart (`wrong_channel`).
* **A new rule destroys the rejecting half** (`GrowingSeparation`). At stage one the composite
  with the empty process can fire its input alone. The accepting receipt uses no complete
  frontier and survives the inclusion (`accept_decisive`, `accept_survives`); no rejecting
  receipt exists any more (`reject_destroyed`), the stage adds a step at the frontier state
  (`new_step`, `frontier_changed`), and in the realized language the experiment no longer
  separates (`realized_not_separated`).
* **A positive answer can be destroyed too** (`FrontierAccept`). An accepting proof of
  `dia (neg (dia top))` communicates and then uses an empty complete frontier
  (`accept_uses_frontier`); at stage one no accepting proof exists (`accept_destroyed`). Only
  proofs that use no complete frontier survive every extension.
* **Two proofs, one answer.** Two accepting receipts that use different derivations are different
  data (`two_proofs_differ`), while no evidence source can sign the opposite answer
  (`no_opposite_answer`).

Every process of this language is closed, so every process is an admitted program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Controls

open _root_.CategoryTheory
open HennessyMilner (Formula)
open IndexedOperational (logic)
open IndexedOperational
open IndexedOperational.OperationalColimits
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open ModalReceipts (Question Readings Receipt Covers)
open Mettapedia.GSLT.Termination (Growing)

/-! ## The language -/

inductive Chan where
  | a
  | b
  deriving DecidableEq

inductive Proc where
  | nil
  | out (c : Chan)
  | inp (c : Chan) (body : Proc)
  | par (left right : Proc)
  deriving DecidableEq

/-- A step at stage `n` together with the rule that produced it. -/
inductive Derivation : ℕ → Proc → Proc → Type
  | comm (n : ℕ) (c : Chan) (p : Proc) : Derivation n (.par (.out c) (.inp c p)) p
  | left (n : ℕ) {p p' : Proc} (q : Proc) : Derivation n p p' → Derivation n (.par p q) (.par p' q)
  | right (n : ℕ) (p : Proc) {q q' : Proc} : Derivation n q q' → Derivation n (.par p q) (.par p q')
  | alone (n : ℕ) (c : Chan) (p : Proc) : 0 < n → Derivation n (.inp c p) p

/-- Every rule of a stage is a rule of every later stage. -/
def Derivation.lift {n m : ℕ} (le : n ≤ m) : {p q : Proc} → Derivation n p q → Derivation m p q
  | _, _, .comm _ c p => .comm m c p
  | _, _, .left _ q d => .left m q (d.lift le)
  | _, _, .right _ p d => .right m p (d.lift le)
  | _, _, .alone _ c p pos => .alone m c p (lt_of_lt_of_le pos le)

/-- The growing language: stage `n` has the steps derivable at stage `n`. -/
def language : Growing Proc where
  step n p q := Nonempty (Derivation n p q)
  mono := by
    intro n m le p q ⟨d⟩
    exact ⟨d.lift le⟩

abbrev stage (n : ℕ) : GSLT := (language.diagram.obj n).theory

/-- Evidence that keeps the rule occurrence of every edge. -/
def ruled (n : ℕ) : Readings.{0,0} (stage n) PEmpty where
  valuation a := a.elim
  Literal a _ _ := a.elim
  valid {a} := a.elim
  Edge z := Σ y, Derivation n z y
  target e := e.1
  checked e := ⟨e.2⟩

theorem out_inert (n : ℕ) (c : Chan) (q : Proc) : Derivation n (.out c) q → False := by
  intro d
  cases d

theorem nil_inert (n : ℕ) (q : Proc) : Derivation n .nil q → False := by
  intro d
  cases d

theorem inp_inert_zero (c : Chan) (p q : Proc) : Derivation 0 (.inp c p) q → False := by
  intro d
  cases d
  rename_i pos
  exact Nat.lt_irrefl 0 pos

/-! ## Contexts -/

/-- One-hole contexts: a parallel remainder beside the hole, or the hole under an input prefix. -/
inductive Ctx where
  | hole
  | beside (inner : Ctx) (partner : Proc)
  | under (c : Chan) (inner : Ctx)
  deriving DecidableEq

def Ctx.plug : Ctx → Proc → Proc
  | .hole, p => p
  | .beside k q, p => .par (k.plug p) q
  | .under c k, p => .inp c (k.plug p)

def Ctx.comp : Ctx → Ctx → Ctx
  | .hole, inner => inner
  | .beside k q, inner => .beside (k.comp inner) q
  | .under c k, inner => .under c (k.comp inner)

theorem Ctx.plug_comp (outer inner : Ctx) (p : Proc) :
    (outer.comp inner).plug p = outer.plug (inner.plug p) := by
  induction outer with
  | hole => rfl
  | beside k q ih => simp only [comp, plug, ih]
  | under c k ih => simp only [comp, plug, ih]

/-- The contexts act alike at every stage. Every process is an admitted program. -/
def contexts : NaturalContexts language.diagram where
  Interface := Unit
  Context _ _ := Ctx
  admits _ _ _ := True
  plug _ _ _ k p := k.plug p
  hole _ := .hole
  comp k k' := k.comp k'
  plug_hole := by
    intros
    rfl
  plug_comp := by
    intro _ _ _ _ k k' p
    exact Ctx.plug_comp k k' p
  plug_admits := by
    intros
    trivial
  plug_equiv := by
    intro _ _ _ k _ _ same
    exact congrArg k.plug same
  natural := by
    intros
    rfl

/-! ## The motivating pair -/

namespace Motivating

/-- An input on channel `a` beside the hole. -/
def partner : Ctx := .beside .hole (.inp .a .nil)

def experiment : Experiment (contexts.stage 0) PEmpty () :=
  ⟨(), partner, .dia () .top⟩

theorem composite_with_nil_inert (n : ℕ) (zero : n = 0) (q : Proc) :
    Derivation n (.par .nil (.inp .a .nil)) q → False := by
  subst zero
  intro d
  cases d with
  | left _ inner => exact nil_inert 0 _ inner
  | right _ inner => exact inp_inert_zero .a .nil _ inner

/-- **The certificate**: the communication edge accepts the composite with the output; the empty
complete frontier rejects the composite with the empty process. -/
def certificate : Certificate (contexts.stage 0) (ruled 0) () (.out .a) .nil where
  experiment := experiment
  accept := .witness ⟨.nil, .comm 0 .a .nil⟩ .top
  reject := .coverage [] (fun _ step => step.elim fun d => (composite_with_nil_inert 0 rfl _ d).elim)
    (fun _ hit => absurd hit (by simp))
  admittedLeft := trivial
  admittedRight := trivial

theorem separated : Separates (ruled 0).valuation experiment (.out .a) .nil :=
  certificate.sound

/-- **Unlabelled steps do not tell the pair apart**: both programs are inert. -/
theorem unlabelled_bisimilar : (logic (ruled 0).valuation).Bisimilar (.out .a) .nil := by
  refine ⟨fun first second => first = .out .a ∧ second = .nil, ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩ _ _ step
    obtain ⟨d⟩ := step
    exact (out_inert 0 .a _ d).elim
  · rintro _ _ ⟨rfl, rfl⟩ _ _ step
    obtain ⟨d⟩ := step
    exact (nil_inert 0 _ d).elim
  · intro _ _ _ atom
    exact atom.elim

/-- **The motivating case**: bisimilar for unlabelled steps, separated in a context. -/
theorem contextual_question_adds :
    (logic (ruled 0).valuation).Bisimilar (.out .a) .nil ∧
      ¬ ContextBisimilar (contexts.stage 0) (ruled 0).valuation () (.out .a) .nil :=
  ⟨unlabelled_bisimilar, certificate.not_contextBisimilar⟩

/-- An input on channel `b` beside the hole. -/
def wrongPartner : Ctx := .beside .hole (.inp .b .nil)

/-- **A wrong channel separates nothing**: both composites are inert, so they satisfy the same
tests. -/
theorem wrong_channel (test : Question PEmpty) :
    (logic (ruled 0).valuation).sat test ((contexts.stage 0).plug (i := ()) (o := ()) wrongPartner
      (.out .a)) ↔
      (logic (ruled 0).valuation).sat test ((contexts.stage 0).plug (i := ()) (o := ())
        wrongPartner .nil) := by
  have outComposite : ∀ q, Derivation 0 (.par (.out .a) (.inp .b .nil)) q → False := by
    intro q d
    cases d with
    | left _ inner => exact out_inert 0 .a _ inner
    | right _ inner => exact inp_inert_zero .b .nil _ inner
  have nilComposite : ∀ q, Derivation 0 (.par .nil (.inp .b .nil)) q → False := by
    intro q d
    cases d with
    | left _ inner => exact nil_inert 0 _ inner
    | right _ inner => exact inp_inert_zero .b .nil _ inner
  refine (logic (ruled 0).valuation).logicallyEquivalent_of_bisimilar ?_ test
  refine ⟨fun first second => first = .par (.out .a) (.inp .b .nil) ∧
    second = .par .nil (.inp .b .nil), ⟨?_, ?_, ?_⟩, rfl, rfl⟩
  · rintro _ _ ⟨rfl, rfl⟩ _ _ step
    obtain ⟨d⟩ := step
    exact (outComposite _ d).elim
  · rintro _ _ ⟨rfl, rfl⟩ _ _ step
    obtain ⟨d⟩ := step
    exact (nilComposite _ d).elim
  · intro _ _ _ atom
    exact atom.elim

end Motivating

/-! ## A new rule destroys the rejecting half -/

namespace GrowingSeparation

open Motivating

/-- The inclusion of stage zero into stage one, contexts and all. -/
def advance : Interpretation (contexts.stage 0) (contexts.stage 1) where
  map := language.diagram.map (homOfLE (Nat.zero_le 1))
  interface := id
  context k := k
  plug _ _ := rfl
  admits admitted := admitted

/-- The accepting receipt uses no complete frontier: its witness decides. -/
theorem accept_decisive : ModalReceipts.coverageSites certificate.accept = [] := rfl

/-- **The accepting receipt survives the new rule**, since it uses no complete frontier. -/
noncomputable def accept_survives :
    Receipt (ruled 1) (.dia () .top) ((contexts.stage 1).plug (i := ()) (o := ()) partner
      (.out .a)) true :=
  carryDecisive (D := ruled 1) advance (fun {a} => a.elim)
    (fun {z} (e : Σ y, Derivation 0 z y) =>
      (⟨e.1, e.2.lift (Nat.zero_le 1)⟩ : Σ y, Derivation 1 z y)) (fun _ => rfl)
    certificate.accept accept_decisive

/-- At stage one the composite with the empty process can fire its input alone. -/
def new_step : Derivation 1 (.par .nil (.inp .a .nil)) (.par .nil .nil) :=
  .right 1 .nil (.alone 1 .a .nil Nat.one_pos)

/-- **No rejecting receipt survives**: at stage one the composite with the empty process steps. -/
theorem reject_destroyed :
    ¬ Nonempty (Receipt (ruled 1) (.dia () .top)
      ((contexts.stage 1).plug (i := ()) (o := ()) partner .nil) false) := by
  rintro ⟨r⟩
  exact Bool.noConfusion (r.sound.mp ⟨_, ⟨new_step⟩, trivial⟩)

/-- **The sufficient coverage condition fails exactly there**: stage one adds a step at the
frontier state. -/
theorem frontier_changed : ¬ NoNewSteps language.diagram 0 (.par .nil (.inp .a .nil)) := by
  intro fixed
  obtain ⟨w, ⟨d⟩, _⟩ := fixed 1 (homOfLE (Nat.zero_le 1)) _ ⟨new_step⟩
  exact composite_with_nil_inert 0 rfl w d

/-- **In the realized language the experiment no longer separates**: both composites step. -/
theorem realized_not_separated :
    ¬ Separates (bare (theory language.diagram)).valuation
      (⟨(), partner, .dia () .top⟩ : Experiment contexts.realized PEmpty ())
      (language.cls (.out .a)) (language.cls .nil) := by
  rintro ⟨-, fails⟩
  apply fails
  refine ⟨language.cls (.par .nil .nil), ?_, trivial⟩
  exact language.stage_step 1 ⟨new_step⟩

/-- The accepting half also holds in the realized language. -/
theorem realized_accepts :
    (⟨(), partner, .dia () .top⟩ : Experiment contexts.realized PEmpty ()).holds
      (bare (theory language.diagram)).valuation (language.cls (.out .a)) :=
  ⟨language.cls .nil, language.stage_step 0 ⟨.comm 0 .a .nil⟩, trivial⟩

end GrowingSeparation

/-! ## Two proofs, one answer -/

/-- Two derivations of a communication beside an extra component, through different sides. -/
def twoProofs : Receipt (ruled 0) (.dia () .top)
    (.par (.par (.out .a) (.inp .a .nil)) (.par (.out .b) (.inp .b .nil))) true ×
    Receipt (ruled 0) (.dia () .top)
    (.par (.par (.out .a) (.inp .a .nil)) (.par (.out .b) (.inp .b .nil))) true :=
  (.witness ⟨_, .left 0 _ (.comm 0 .a .nil)⟩ .top,
    .witness ⟨_, .right 0 _ (.comm 0 .b .nil)⟩ .top)

/-- **Two proofs of one answer are different data**: they retain different rule occurrences and
different successors. -/
theorem two_proofs_differ : twoProofs.1 ≠ twoProofs.2 := by
  intro same
  cases same

/-- **No evidence source signs the opposite answer.** -/
theorem no_opposite_answer
    (r : Receipt (ruled 0) (.dia () .top)
      (.par (.par (.out .a) (.inp .a .nil)) (.par (.out .b) (.inp .b .nil))) false) : False :=
  Bool.noConfusion (r.sound.mp ⟨_, ⟨.left 0 _ (.comm 0 .a .nil)⟩, trivial⟩)

/-! ## An accepting proof that uses a complete frontier -/

namespace FrontierAccept

/-- An input on `a` beside the hole that, after receiving, waits on `b`. -/
def waiting : Ctx := .beside .hole (.inp .a (.inp .b .nil))

/-- At stage zero an input on `b` alone has no step: an empty complete frontier. -/
def inert : Receipt (ruled 0) (.dia () .top) (.inp .b .nil) false :=
  .coverage [] (fun _ step => step.elim fun d => (inp_inert_zero .b .nil _ d).elim)
    (fun _ hit => absurd hit (by simp))

/-- **An accepting proof of an existential test** that communicates and then uses the empty
complete frontier of the input on `b`. -/
def accept : Receipt (ruled 0) (.dia () (.neg (.dia () .top))) (waiting.plug (.out .a)) true :=
  .witness ⟨.inp .b .nil, .comm 0 .a (.inp .b .nil)⟩ (.flip inert)

theorem accept_uses_frontier : ModalReceipts.coverageSites accept = [.inp .b .nil] := rfl

/-- **The new rule destroys the positive answer**: at stage one every successor of the composite
steps, so no accepting receipt exists. -/
theorem accept_destroyed :
    ¬ Nonempty (Receipt (ruled 1) (.dia () (.neg (.dia () .top))) (waiting.plug (.out .a)) true) := by
  rintro ⟨r⟩
  obtain ⟨y, ⟨d⟩, normal⟩ := r.sound.mpr rfl
  apply normal
  cases d with
  | comm => exact ⟨_, ⟨.alone 1 .b .nil Nat.one_pos⟩, trivial⟩
  | left _ inner => exact (out_inert 1 .a _ inner).elim
  | right _ inner =>
      cases inner
      exact ⟨_, ⟨.right 1 (.out .a) (.alone 1 .b .nil Nat.one_pos)⟩, trivial⟩

end FrontierAccept

#print axioms Motivating.certificate
#print axioms Motivating.contextual_question_adds
#print axioms Motivating.wrong_channel
#print axioms GrowingSeparation.accept_survives
#print axioms GrowingSeparation.reject_destroyed
#print axioms GrowingSeparation.frontier_changed
#print axioms GrowingSeparation.realized_not_separated
#print axioms GrowingSeparation.realized_accepts
#print axioms two_proofs_differ
#print axioms no_opposite_answer
#print axioms FrontierAccept.accept_uses_frontier
#print axioms FrontierAccept.accept_destroyed

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Controls
