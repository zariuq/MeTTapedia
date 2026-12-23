module

public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Separators
public import Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Controls

/-!
# Separators on the growing communication language

The controls of `Controls`, presented as separations, checked jointly and carried, and a small
system whose extension negates the readout.

* **Joint validation** (`Presented`). The motivating separation oriented as its signs say is
  accepted (`motivating_accepted`). Each defect is refused with its reason: the same answers with
  the orientation swapped (`swapped_refused`); two yes answers to the weakest test in the identity
  context (`yesYes_refused`); two no answers to a possibility (`noNo_refused`); answers of the
  wrong-channel experiment presented for the motivating one (`otherExperiment_refused`); a yes
  answer to another test (`otherTest_refused`); the right answers checked against other stated
  endpoints (`otherEndpoints_refused`).
* **Carrying.** Along the identity of stage zero both halves arrive and the
  receiving recheck presents a separator with the same orientation (`stay_separator`). Along the
  inclusion into stage one, carrying the answers that use no complete frontier keeps the accepting
  half and leaves the rejecting half pending (`growth_partial`). Invalid input is refused before
  anything travels (`transport_swapped`, `transport_yesYes`).
* **Growth invalidates the negative frontier.** The rejecting answer used a complete frontier at
  the composite with the empty process (`reject_uses_frontier`), where stage one adds a step. At
  stage one both composites step, so the readout translation is constant (`growth_square`) and no
  receiving separator exists for the mapped experiment in either orientation
  (`growth_not_carried`); the pending half can never be completed (`growth_pending_final`). The
  accepting answer is positive and decisive (`accept_positive`), and it does arrive. Carried along
  the constant translation, with the new step as the answer at the composite with the empty
  process, both halves arrive with one sign and the result is not carried (`growth_collapsed`).
* **A readout translation that negates** (`Negation`). Before the extension, `x → s` with `s`
  stuck and `y → u → u`, so the test `⟨⟩¬⟨⟩⊤`, a step to a stuck state, accepts `x` and rejects
  `y`. The extension adds `s → s` and `y → w` with `w` stuck, which reverses both readings.
  Carried along the negation, both halves arrive and the separator is presented with its
  orientation swapped (`swapped`, an instance of `Separator.carry_of_negation`;
  `swapped_shape`). The receipts fix the translation: a carrier that claims the identity cannot
  deliver the accepting half (`identity_blocked`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Controls

open _root_.CategoryTheory
open IndexedOperational (logic)
open ModalReceipts (Question Readings Receipt Covers coverageSites)
open Motivating GrowingSeparation

instance (n : ℕ) : DecidableEq (stage n).Term := inferInstanceAs (DecidableEq Proc)

/-- Every process is admitted, at the interface written `()`. -/
instance (n : ℕ) (z : (stage n).Term) : Decidable ((contexts.stage n).admits () z) :=
  inferInstanceAs (Decidable True)

/-- Every process is admitted, at an interface computed by an interpretation. -/
instance (n : ℕ) (j : (contexts.stage n).Interface) (z : (stage n).Term) :
    Decidable ((contexts.stage n).admits j z) :=
  inferInstanceAs (Decidable True)

namespace Presented

/-- An empty complete frontier at a stage-zero state without steps. -/
def inert {z : (stage 0).Term} (none : ∀ q, Derivation 0 z q → False) :
    Receipt (ruled 0) (.dia () .top) z false :=
  .coverage [] (fun _ step => step.elim fun d => (none _ d).elim) (fun _ hit => absurd hit (by simp))

/-- The motivating separation presented with an orientation. -/
def motivating (side : Side) : Claim (contexts.stage 0) (ruled 0) () :=
  ⟨experiment, side, ⟨_, _, _, certificate.accept⟩, ⟨_, _, _, certificate.reject⟩⟩

/-- **Accepted**: the motivating separation, oriented as its signs say. -/
theorem motivating_accepted : (motivating .left).verdict (.out .a) .nil = none := by decide

/-- **A swapped side is refused**: the same answers, with the orientation naming the rejected
endpoint. -/
theorem swapped_refused : (motivating .right).verdict (.out .a) .nil = some .swapped := by decide

/-- Two independently obtained yes answers to the weakest test, in the identity context. -/
def yesYes : Claim (contexts.stage 0) (ruled 0) () :=
  ⟨⟨(), .hole, .top⟩, .left, ⟨.top, .out .a, true, .top⟩, ⟨.top, .nil, true, .top⟩⟩

/-- **Yes/yes is refused.** -/
theorem yesYes_refused : yesYes.verdict (.out .a) .nil = some (.sameSign true) := by decide

/-- Two no answers to a possibility in the identity context: both programs are inert. -/
def noNo : Claim (contexts.stage 0) (ruled 0) () :=
  ⟨⟨(), .hole, .dia () .top⟩, .left, ⟨_, .out .a, false, inert (out_inert 0 .a)⟩,
    ⟨_, .nil, false, inert (nil_inert 0)⟩⟩

/-- **No/no is refused.** -/
theorem noNo_refused : noNo.verdict (.out .a) .nil = some (.sameSign false) := by decide

theorem wrong_out_inert (q : Proc) : Derivation 0 (.par (.out .a) (.inp .b .nil)) q → False := by
  intro d
  cases d with
  | left _ inner => exact out_inert 0 .a _ inner
  | right _ inner => exact inp_inert_zero .b .nil _ inner

theorem wrong_nil_inert (q : Proc) : Derivation 0 (.par .nil (.inp .b .nil)) q → False := by
  intro d
  cases d with
  | left _ inner => exact nil_inert 0 _ inner
  | right _ inner => exact inp_inert_zero .b .nil _ inner

/-- The answers of the wrong-channel experiment, presented for the motivating experiment. -/
def otherExperiment : Claim (contexts.stage 0) (ruled 0) () :=
  ⟨experiment, .left, ⟨_, wrongPartner.plug (.out .a), false, inert wrong_out_inert⟩,
    ⟨_, wrongPartner.plug .nil, false, inert wrong_nil_inert⟩⟩

/-- **Receipts for another experiment are refused**: they are about other plugged states. -/
theorem otherExperiment_refused :
    otherExperiment.verdict (.out .a) .nil = some (.otherState .left) := by decide

/-- A yes answer to the weakest test presented as the accepting answer to a possibility. -/
def otherTest : Claim (contexts.stage 0) (ruled 0) () :=
  ⟨experiment, .left, ⟨.top, partner.plug (.out .a), true, .top⟩, ⟨_, _, _, certificate.reject⟩⟩

/-- **An answer for another test is refused.** -/
theorem otherTest_refused : otherTest.verdict (.out .a) .nil = some (.otherTest .left) := by
  decide

/-- **Other stated endpoints are refused**: the motivating answers are not about `out b`. -/
theorem otherEndpoints_refused :
    (motivating .left).verdict (.out .b) .nil = some (.otherState .left) := by decide

end Presented

/-! ## Carrying -/

namespace Carried

open Presented

/-- The motivating separator at stage zero. -/
def separator : Separator (contexts.stage 0) (ruled 0) () (.out .a) .nil :=
  .ofCertificate certificate

/-- The identity of stage zero, contexts and all. -/
def stay : Interpretation (contexts.stage 0) (contexts.stage 0) where
  map := language.diagram.map (𝟙 0)
  interface := id
  context k := k
  plug _ _ := rfl
  admits admitted := admitted

/-- Along the identity every answer arrives. -/
def kept : Carrier stay (ruled 0) (ruled 0) := ⟨fun r => some r⟩

/-- Carry the answers that use no complete frontier into stage one; leave the others pending. -/
noncomputable def decisive : Carrier advance (ruled 0) (ruled 1) where
  carry {_ _ _} r :=
    match used : coverageSites r with
    | [] => some (ModalReceipts.transferOn advance.map (fun {a} => a.elim)
        (fun {z} (e : Σ y, Derivation 0 z y) =>
          (⟨e.1, e.2.lift (Nat.zero_le 1)⟩ : Σ y, Derivation 1 z y)) (fun _ => rfl) r
        (fun _ inside => by rw [used] at inside; cases inside))
    | _ :: _ => none

/-- **Both halves arrive along the identity**: the receiving recheck presents a separator with the
same orientation. -/
theorem stay_separator : (separator.carry stay kept).shape = .separator .left := by decide

/-- **Invalid input is refused before anything travels**: the swapped orientation. -/
theorem transport_swapped :
    ((motivating .right).transport stay kept (.out .a) .nil).shape = .refused .swapped := by
  decide

/-- Two yes answers are refused, however they would travel. -/
theorem transport_yesYes :
    (yesYes.transport stay kept (.out .a) .nil).shape = .refused (.sameSign true) := by decide

/-- The rejecting answer used a complete frontier at the composite with the empty process. -/
theorem reject_uses_frontier :
    coverageSites certificate.reject = [.par .nil (.inp .a .nil)] := rfl

/-- The accepting answer is positive, hence decisive. -/
theorem accept_positive : coverageSites certificate.accept = [] :=
  coverageSites_eq_nil_of_positive certificate.accept trivial rfl

/-- **Partial transport into stage one**: the accepting half arrives with its sign, the rejecting
half is pending. -/
theorem growth_partial : (separator.carry advance decisive).shape = .pending (some true) none := by
  decide

/-- **At stage one both composites step**: the readout translation is the constant `true`. -/
theorem growth_square : separator.Square advance (fun _ => true) (ruled 1) :=
  ⟨iff_of_true ⟨_, ⟨.comm 1 .a .nil⟩, trivial⟩ rfl, iff_of_true ⟨_, ⟨new_step⟩, trivial⟩ rfl⟩

/-- **Growth invalidates the negative frontier**: no receiving separator exists at stage one for
the mapped experiment, in either orientation. -/
theorem growth_not_carried :
    ¬ ∃ s' : Separator (contexts.stage 1) (ruled 1) () (.out .a) .nil,
      s'.experiment = separator.experiment.map advance :=
  fun ⟨s', same⟩ => separator.keeps_of_carried advance growth_square s' same rfl

/-- **The pending half can never be completed at stage one**: no rejecting receipt exists there,
which by `Separator.partial_transport` is exactly what a receiving separator would need. -/
theorem growth_pending_final :
    ¬ Nonempty (Receipt (ruled 1) (separator.experiment.map advance).test
      ((contexts.stage 1).plug (separator.experiment.map advance).context
        (advance.map.mapTerm .nil)) separator.accepts.rightSign) :=
  reject_destroyed

/-- The new step at stage one, as a yes answer to a possibility about the composite with the empty
process. -/
def grownYes :
    Receipt (ruled 1) (.dia () .top) ((contexts.stage 1).plug (i := ()) (o := ()) partner .nil)
      true :=
  .witness ⟨_, new_step⟩ .top

/-- **Carry into stage one along the readout translation constant `true`**: a decisive answer
arrives as it is, and a no answer to a possibility about the composite with the empty process
arrives as the yes answer of the new step. Any other answer stays pending. -/
noncomputable def collapsed : Carrier advance (ruled 0) (ruled 1) (fun _ => true) where
  carry {p z b} r :=
    match b, r with
    | true, r => decisive.carry r
    | false, _ =>
      match p, z with
      | .dia () .top, .par .nil (.inp .a .nil) => some grownYes
      | _, _ => none

/-- **Along the constant translation both halves arrive with one sign**: the result is not
carried (`Separator.carry_of_collapses`), the growth having invalidated the separation. -/
theorem growth_collapsed : (separator.carry advance collapsed).shape = .notCarried true := by
  decide

end Carried

/-! ## A readout translation that negates -/

namespace Negation

open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)

/-- Five states. -/
inductive Five where
  | x | y | s | u | w
  deriving DecidableEq

/-- The steps before the extension: `x → s`, with `s` stuck, and `y → u → u`. -/
inductive Before : Five → Five → Prop where
  | xs : Before .x .s
  | yu : Before .y .u
  | uu : Before .u .u

/-- The steps after it: the old steps, `s → s`, and `y → w`, with `w` stuck. -/
inductive After : Five → Five → Prop where
  | old {a b : Five} : Before a b → After a b
  | ss : After .s .s
  | yw : After .y .w

abbrev before : GSLT := equalityGSLT Five Before
abbrev after : GSLT := equalityGSLT Five After

instance : DecidableEq after.Term := inferInstanceAs (DecidableEq Five)

/-- Every old step is a step after the extension. -/
def addSteps : IndexedOperational.OperationalTranslation before after where
  mapTerm := id
  mapEquiv := fun same => same
  mapStep := fun step => After.old step

/-- The extension, with the identity as the only context on both sides. -/
def extension :
    Interpretation (Coinduction.identityOnly before) (Coinduction.identityOnly after) where
  map := addSteps
  interface := id
  context _ := ()
  plug _ _ := rfl
  admits admitted := admitted

/-- Every state is admitted. -/
instance (z : after.Term) :
    Decidable ((Coinduction.identityOnly after).admits (extension.interface ()) z) :=
  inferInstanceAs (Decidable True)

/-- The test `⟨⟩¬⟨⟩⊤`: a step to a stuck state. -/
abbrev toStuck : Question PEmpty.{1} := .dia () (.neg (.dia () .top))

def xToS : (bare before).Edge Five.x := ⟨Five.s, Before.xs⟩
def yToU : (bare before).Edge Five.y := ⟨Five.u, Before.yu⟩
def uToU : (bare before).Edge Five.u := ⟨Five.u, Before.uu⟩
def xToS' : (bare after).Edge Five.x := ⟨Five.s, After.old Before.xs⟩
def sToS : (bare after).Edge Five.s := ⟨Five.s, After.ss⟩
def yToW : (bare after).Edge Five.y := ⟨Five.w, After.yw⟩

/-- Before the extension `s` is stuck. -/
def stuckS : Receipt (bare before) (.dia () .top) Five.s false :=
  .coverage [] (fun _ step => by cases step) (fun _ h => nomatch h)

/-- Before the extension `u` steps. -/
def stepsU : Receipt (bare before) (.neg (.dia () .top)) Five.u false :=
  .flip (.witness uToU .top)

/-- **Before the extension the test accepts `x`**: it steps to the stuck `s`. -/
def acceptX : Receipt (bare before) toStuck Five.x true :=
  .witness xToS (.flip stuckS)

/-- **Before the extension the test rejects `y`**: its only successor `u` steps. -/
def rejectY : Receipt (bare before) toStuck Five.y false :=
  .coverage [yToU]
    (fun z step => by cases step; exact ⟨yToU, List.mem_singleton_self _, rfl⟩)
    (fun e mem => by
      have same : e = yToU := List.mem_singleton.mp mem
      subst same
      exact stepsU)

/-- After the extension `s` steps. -/
def stepsS : Receipt (bare after) (.neg (.dia () .top)) Five.s false :=
  .flip (.witness sToS .top)

/-- After the extension `w` is stuck. -/
def stuckW : Receipt (bare after) (.dia () .top) Five.w false :=
  .coverage [] (fun _ step => by cases step with | old h => cases h) (fun _ h => nomatch h)

/-- **After the extension the test rejects `x`**: its only successor `s` now steps. -/
def rejectX : Receipt (bare after) toStuck Five.x false :=
  .coverage [xToS']
    (fun z step => by
      cases step with
      | old h => cases h; exact ⟨xToS', List.mem_singleton_self _, rfl⟩)
    (fun e mem => by
      have same : e = xToS' := List.mem_singleton.mp mem
      subst same
      exact stepsS)

/-- **After the extension the test accepts `y`**: it steps to the stuck `w`. -/
def acceptY : Receipt (bare after) toStuck Five.y true :=
  .witness yToW (.flip stuckW)

/-- The separator before the extension: the identity context and the test `⟨⟩¬⟨⟩⊤`, accepting
`x` and rejecting `y`. -/
def separator : Separator (Coinduction.identityOnly before) (bare before) () Five.x Five.y :=
  ⟨⟨(), (), toStuck⟩, .left, acceptX, rejectY, trivial, trivial⟩

/-- **Carry along the negation**: the answers about `x` and `y` arrive with the opposite sign, as
the steps after the extension decide them. Any other answer stays pending. -/
def negated : Carrier extension (bare before) (bare after) not where
  carry {p z b} _ :=
    match p, z, b with
    | .dia () (.neg (.dia () .top)), Five.x, true => some rejectX
    | .dia () (.neg (.dia () .top)), Five.y, false => some acceptY
    | _, _, _ => none

/-- **Carried along the negation, the separator arrives with its orientation swapped**: an
instance of `Separator.carry_of_negation`. -/
theorem swapped :
    ∃ s', separator.carry extension negated = .separator s' ∧
      s'.experiment = separator.experiment.map extension ∧ s'.accepts = .right :=
  separator.carry_of_negation extension negated rfl rfl

/-- The same, computed. -/
theorem swapped_shape : (separator.carry extension negated).shape = .separator .right := by
  decide

/-- **The receipts fix the translation**: a carrier that claims the identity cannot deliver the
accepting half, because after the extension the test rejects `x`. -/
theorem identity_blocked (c : Carrier extension (bare before) (bare after)) :
    c.carry separator.left = none := by
  cases hc : c.carry separator.left with
  | none => rfl
  | some r => exact (Receipt.consistent r rejectX).elim

end Negation

#print axioms Presented.motivating_accepted
#print axioms Presented.swapped_refused
#print axioms Presented.yesYes_refused
#print axioms Presented.noNo_refused
#print axioms Presented.otherExperiment_refused
#print axioms Presented.otherTest_refused
#print axioms Presented.otherEndpoints_refused
#print axioms Carried.stay_separator
#print axioms Carried.transport_swapped
#print axioms Carried.transport_yesYes
#print axioms Carried.growth_partial
#print axioms Carried.growth_not_carried
#print axioms Carried.growth_pending_final
#print axioms Carried.collapsed
#print axioms Carried.growth_collapsed
#print axioms Negation.negated
#print axioms Negation.swapped
#print axioms Negation.swapped_shape
#print axioms Negation.identity_blocked

end Mettapedia.GSLT.Compilation.Correctness.ContextualSeparation.Controls
