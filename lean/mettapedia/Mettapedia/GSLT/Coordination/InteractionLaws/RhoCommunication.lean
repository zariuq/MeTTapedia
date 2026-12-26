module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.FragmentsOfTheStep.RhoPeekOutside

/-!
# Communication of the rho calculus keeps the laws of interaction

The states are the processes of the rho calculus up to structural congruence, and what a process holds are its parallel
components (`ContextualCommunicationProfiles.normalized`). A step is one communication: an output `x!(q)` and an input
`for(y <- x) K` on the same name, both taken, and the components of `K` at `@q` made. These steps are those of the
calculus itself (`processes_step_iff`, against `RhoChannelFragment.RhoStep`), and they are the firings of a set of
rules, all of which are possible where they are enabled (`processes_exact`, `processes_open`). So on each name

* as many outputs meet as many inputs (`outputs_meet_inputs`): one output and two inputs, exactly one input gets it
  (`one_output`); two outputs and one input, it gets one and the other stays (`one_input`);
* every output there can meet every input there (`every_pair`), so which of them is open, and no order of the outputs is
  an order in which they are received (`no_order`);
* an output that is there once is never received twice (`never_twice`);
* what communicates goes on beside whatever else is there, so there is no default (`goes_beside_more`).

`Controls` has closed processes whose runs end: one output and two inputs, two outputs and one input.

Peeks, joins and receives that stay are not steps of the calculus, but of Rholang (`RholangReceives`); that a peek is
none of them is `RhoPeekOutside.peek_not_rho`.

Literature: L. G. Meredith and M. Radestock, *A reflective higher-order calculus*, ENTCS 141(5), 2005.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication

open Interaction
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls RhoIntrinsicReadback
open RhoScopedParallelInventory RhoScopedConstructorInventory RhoIntrinsicCanonicalBag
open RhoScopedInstanceReadout (receive)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualCommunicationProfiles ContextualCommunicationPlugging
open FragmentsOfTheStep.RhoChannelFragment

variable {context : Ctx sig}

local instance : DecidableEq (Process context) := Classical.decEq _

/-- One communication: the output and the input on the name are taken, and the received process is made. -/
def communicates (name : Name context) (payload : Process context) (body : Process (Srt.nm :: context)) :
    Rule (Process context) :=
  ⟨{outputClass name payload, inputClass name body}, 0, normalized (receive (quote payload) body), fun _ => false⟩

theorem communicates_needs (name : Name context) (payload : Process context) (body : Process (Srt.nm :: context)) :
    (communicates name payload body).redex = {outputClass name payload, inputClass name body} := add_zero _

theorem communicates_result (name : Name context) (payload : Process context) (body : Process (Srt.nm :: context))
    (before : Multiset (Process context)) : (communicates name payload body).result before =
      before - {outputClass name payload, inputClass name body} + normalized (receive (quote payload) body) := rfl

theorem communicates_enabled_iff (name : Name context) (payload : Process context) (body : Process (Srt.nm :: context))
    (before : Multiset (Process context)) : (communicates name payload body).Enabled before ↔
      {outputClass name payload, inputClass name body} ≤ before := by
  rw [Rule.enabled_iff_of_positive (fun _ => rfl), communicates_needs]

/-- The rule is a communication. -/
def Communication (ρ : Rule (Process context)) : Prop := ∃ name payload body, ρ = communicates name payload body

variable (context) in
/-- The processes, with their parallel components, and the communications. -/
def processes : Interaction (Process context) (Process context) where
  holds := normalized
  Step first ρ second :=
    Communication ρ ∧ ρ.Enabled (normalized first) ∧ normalized second = ρ.result (normalized first)

theorem processes_exact : (processes context).Exact := fun _ _ _ step => step.2

theorem processes_follows : (processes context).Follows Communication := fun _ _ _ step => step.1

/-- A component has itself as its only component. -/
theorem normalized_component {whole part : Process context} (member : part ∈ normalized whole) :
    normalized part = {part} := by
  obtain ⟨prime, _, rfl⟩ := Multiset.mem_map.mp member
  refine normalized_singleton_of_card_one _ ?_
  rw [normalized, Multiset.card_map, component, read_write, Multiset.card_singleton]

/-- Some components, put together, have themselves as components. -/
theorem normalized_assemble {parts : Multiset (Process context)} (single : ∀ part ∈ parts, normalized part = {part}) :
    normalized (assemble parts) = parts := by
  induction parts using Multiset.induction_on with
  | empty => rw [assemble_zero, normalized, read_zero, Multiset.map_zero]
  | cons part rest ih =>
      rw [assemble_cons, normalized_join, single part (Multiset.mem_cons_self _ _),
        ih fun other member => single other (Multiset.mem_cons_of_mem member), Multiset.singleton_add]

theorem processes_open : (processes context).Open Communication := by
  rintro first ρ rule enabled
  obtain ⟨name, payload, body, rfl⟩ := rule
  let rest := normalized first - {outputClass name payload, inputClass name body}
  have kept : normalized (assemble rest) = rest := normalized_assemble fun part member =>
    normalized_component (Multiset.mem_of_le (Multiset.sub_le_self _ _) member)
  refine ⟨join (assemble rest) (receive (quote payload) body), ⟨name, payload, body, rfl⟩, enabled, ?_⟩
  exact ((normalized_join _ _).trans (congrArg (· + _) kept)).trans (communicates_result name payload body _).symm

/-- **Its steps are the communications of the calculus.** -/
theorem processes_step_iff {first second : Process context} :
    RhoStep first second ↔ ∃ ρ, (processes context).Step first ρ second := by
  constructor
  · intro event
    obtain ⟨root, surrounding, rfl, rfl⟩ := (RhoScopedParallelEvents.step_iff_root_surrounding _ _).mp event
    obtain ⟨name, payload, body, source, target⟩ := core_root_shape root
    have before : normalized (join root.source surrounding) =
        {outputClass name payload, inputClass name body} + normalized surrounding := by
      rw [source, normalized_join, normalized_join, normalized_output, normalized_input]
      rfl
    refine ⟨communicates name payload body, ⟨name, payload, body, rfl⟩, ?_, ?_⟩
    · rw [communicates_enabled_iff, before]
      exact Multiset.le_add_right _ _
    · rw [communicates_result, before, normalized_join, target, add_tsub_cancel_left, add_comm]
  · rintro ⟨_, ⟨name, payload, body, rfl⟩, enabled, result⟩
    rw [communicates_enabled_iff] at enabled
    rw [communicates_result] at result
    generalize restShape : normalized first - {outputClass name payload, inputClass name body} = rest at result
    have whole : {outputClass name payload, inputClass name body} + rest = normalized first := by
      rw [← restShape, add_tsub_cancel_of_le enabled]
    have pair : assemble {outputClass name payload, inputClass name body} =
        join (outputClass name payload) (inputClass name body) := by
      rw [Multiset.insert_eq_cons, assemble_cons, assemble_singleton]
    have firstShape : first = join (join (outputClass name payload) (inputClass name body)) (assemble rest) := by
      rw [← assemble_normalized first, ← whole, assemble_add, pair]
    have secondShape : second = join (receive (quote payload) body) (assemble rest) := by
      rw [← assemble_normalized second, result, add_comm, assemble_add, assemble_normalized]
    apply (RhoScopedParallelEvents.step_iff_root_surrounding _ _).mpr
    clear result enabled whole pair restShape
    induction name using Quotient.inductionOn with
    | _ channel =>
      induction payload using Quotient.inductionOn with
      | _ sent =>
        induction body using Quotient.inductionOn with
        | _ continuation =>
          exact ⟨communicationRoot channel sent continuation, assemble rest,
            firstShape.trans (congrArg (join · _) (communication_source channel sent continuation).symm),
            secondShape.trans (congrArg (join · _) (communication_target channel sent continuation).symm)⟩

/-! ## Outputs and inputs on a name -/

/-- An output on the name. -/
def OutputOn (name : Name context) (part : Process context) : Prop := ∃ payload, part = outputClass name payload

/-- An input on the name. -/
def InputOn (name : Name context) (part : Process context) : Prop := ∃ body, part = inputClass name body

instance (name : Name context) : DecidablePred (OutputOn name) := Classical.decPred _

instance (name : Name context) : DecidablePred (InputOn name) := Classical.decPred _

theorem output_injective {name name' : Name context} {payload payload' : Process context}
    (same : outputClass name payload = outputClass name' payload') : name = name' ∧ payload = payload' := by
  have read := congrArg components same
  rw [output_components, output_components] at read
  exact Prod.mk.inj (outputPattern_injective context (Multiset.singleton_inj.mp read))

theorem input_injective {name name' : Name context} {body body' : Process (Srt.nm :: context)}
    (same : inputClass name body = inputClass name' body') : name = name' ∧ body = body' := by
  have read := congrArg components same
  rw [input_components, input_components] at read
  exact Prod.mk.inj (inputPattern_injective context (Multiset.singleton_inj.mp read))

theorem output_ne_input {name name' : Name context} {payload : Process context} {body : Process (Srt.nm :: context)} :
    outputClass name payload ≠ inputClass name' body := by
  intro same
  have read := congrArg components same
  rw [output_components, input_components] at read
  exact RhoScopedChannelSeparation.output_not_input _ _ (Multiset.singleton_inj.mp read)

/-- **Each communication takes one output and one input on its name**, and none on another. -/
theorem communication_takes (name name' : Name context) (payload : Process context)
    (body : Process (Srt.nm :: context)) :
    (communicates name' payload body).take.countP (OutputOn name) =
      (communicates name' payload body).take.countP (InputOn name) := by
  have output : OutputOn name (outputClass name' payload) ↔ name' = name :=
    ⟨fun ⟨_, same⟩ => (output_injective same).1, fun same => ⟨payload, by rw [same]⟩⟩
  have input : InputOn name (inputClass name' body) ↔ name' = name :=
    ⟨fun ⟨_, same⟩ => (input_injective same).1, fun same => ⟨body, by rw [same]⟩⟩
  have crossed : ¬ OutputOn name (inputClass name' body) := fun ⟨_, same⟩ => output_ne_input same.symm
  have crossed' : ¬ InputOn name (outputClass name' payload) := fun ⟨_, same⟩ => output_ne_input same
  have takes : (communicates name' payload body).take = outputClass name' payload ::ₘ {inputClass name' body} := rfl
  rw [takes, ← Multiset.cons_zero]
  by_cases same : name' = name
  · rw [Multiset.countP_cons_of_pos _ (output.mpr same), Multiset.countP_cons_of_neg _ crossed,
      Multiset.countP_cons_of_neg _ crossed', Multiset.countP_cons_of_pos _ (input.mpr same)]
    rfl
  · rw [Multiset.countP_cons_of_neg _ (mt output.mp same), Multiset.countP_cons_of_neg _ crossed,
      Multiset.countP_cons_of_neg _ crossed', Multiset.countP_cons_of_neg _ (mt input.mp same)]
    rfl

variable {name : Name context} {first last : Process context} {steps : List (Rule (Process context))}

theorem pairs (run : (processes context).Run first steps last) :
    ∀ ρ ∈ steps, ρ.take.countP (OutputOn name) = ρ.take.countP (InputOn name) := by
  intro ρ member
  obtain ⟨name', payload, body, rfl⟩ := processes_follows.run run ρ member
  exact communication_takes name name' payload body

/-- **Every output there can meet every input on its name there.** -/
theorem every_pair {payload : Process context} {body : Process (Srt.nm :: context)}
    (output : outputClass name payload ∈ normalized first) (input : inputClass name body ∈ normalized first) :
    ∃ second, (processes context).Step first (communicates name payload body) second := by
  refine processes_open ⟨name, payload, body, rfl⟩ ((communicates_enabled_iff name payload body _).mpr ?_)
  have distinct : ({outputClass name payload, inputClass name body} : Multiset (Process context)).Nodup := by
    simp [output_ne_input]
  exact (Multiset.le_iff_subset distinct).mpr fun x member => by
    rcases Multiset.mem_cons.mp member with rfl | member
    · exact output
    · rwa [Multiset.mem_singleton.mp member]

/-- **The outputs on a name are in no order.** Where two different outputs and an input are there, communication doesn't
serve them in order, whatever line one makes of what a process holds. -/
theorem no_order {payload payload' : Process context} {body : Process (Srt.nm :: context)} (differ : payload ≠ payload')
    (output : outputClass name payload ∈ normalized first) (output' : outputClass name payload' ∈ normalized first)
    (input : inputClass name body ∈ normalized first) {line : Process context → List (Process context)}
    (inLine : ∀ process, (normalized process).countP (OutputOn name) = (line process).countP (OutputOn name)) :
    ¬ (processes context).InOrder line (OutputOn name) := by
  intro order
  obtain ⟨_, step⟩ := every_pair output input
  obtain ⟨_, step'⟩ := every_pair output' input
  have takes : ∀ payload, Takes (OutputOn name) (communicates name payload body) := fun payload =>
    ⟨outputClass name payload, Multiset.mem_cons_self (outputClass name payload) {inputClass name body}, payload, rfl⟩
  obtain ⟨_, ⟨payload'', rfl⟩, here, here'⟩ :=
    order.both_take_the_oldest inLine processes_exact.finds step step' (takes _) (takes _)
  have only : ∀ payload, outputClass name payload'' ∈ (communicates name payload body).take → payload'' = payload :=
    fun payload member => (output_injective ((Multiset.mem_cons.mp member).resolve_right fun other =>
      output_ne_input (Multiset.mem_singleton.mp other))).2
  exact differ ((only _ here).symm.trans (only _ here'))

/-- Where no communication is possible any more, no output is left beside an input on its name. -/
theorem at_rest (rest : ∀ next, ¬ RhoStep last next) :
    (normalized last).countP (OutputOn name) = 0 ∨ (normalized last).countP (InputOn name) = 0 := by
  by_contra both
  push Not at both
  obtain ⟨_, output, payload, rfl⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.1)
  obtain ⟨_, input, body, rfl⟩ := Multiset.countP_pos.mp (Nat.pos_of_ne_zero both.2)
  obtain ⟨second, step⟩ := every_pair output input
  exact rest second (processes_step_iff.mpr ⟨_, step⟩)

/-- **As many outputs meet as many inputs**, on each name. -/
theorem outputs_meet_inputs (run : (processes context).Run first steps last) (rest : ∀ next, ¬ RhoStep last next) :
    taken (OutputOn name) steps = min ((normalized first).countP (OutputOn name) + made (OutputOn name) steps)
      ((normalized first).countP (InputOn name) + made (InputOn name) steps) :=
  meetings (processes_exact.spends _) (processes_exact.leaves _) (processes_exact.spends _)
    (processes_exact.leaves _) run (pairs run) (at_rest rest)

/-- **One output, and somebody to receive it: exactly one input gets it.** -/
theorem one_output (run : (processes context).Run first steps last) (rest : ∀ next, ¬ RhoStep last next)
    (one : (normalized first).countP (OutputOn name) + made (OutputOn name) steps = 1)
    (somebody : 1 ≤ (normalized first).countP (InputOn name) + made (InputOn name) steps) :
    taken (OutputOn name) steps = 1 ∧ taken (InputOn name) steps = 1 :=
  exactly_one (processes_exact.spends _) (processes_exact.leaves _) (processes_exact.spends _)
    (processes_exact.leaves _) run (pairs run) (at_rest rest) one somebody

/-- **One input, and something to receive: it gets exactly one output, and the others stay.** -/
theorem one_input (run : (processes context).Run first steps last) (rest : ∀ next, ¬ RhoStep last next)
    (one : (normalized first).countP (InputOn name) + made (InputOn name) steps = 1)
    (something : 1 ≤ (normalized first).countP (OutputOn name) + made (OutputOn name) steps) :
    taken (InputOn name) steps = 1 ∧ (normalized last).countP (OutputOn name) + 1 =
      (normalized first).countP (OutputOn name) + made (OutputOn name) steps :=
  one_receiver (processes_exact.spends _) (processes_exact.leaves _) (processes_exact.spends _)
    (processes_exact.leaves _) run (pairs run) (at_rest rest) one something

/-- **An output that is there once is never received twice.** -/
theorem never_twice {part : Process context} (run : (processes context).Run first steps last)
    (one : (normalized first).count part ≤ 1) (notAgain : ∀ ρ ∈ steps, part ∉ ρ.make) :
    steps.Pairwise fun ρ ρ' => ¬ (part ∈ ρ.take ∧ part ∈ ρ'.take) := by
  have := (processes_exact.spends (part = ·)).one_taker run one
    fun ρ member makes => notAgain ρ member (makes_eq_iff.mp makes)
  simpa only [takes_eq_iff] using this

/-- **The calculus has no default.** Whatever communicates in a process communicates also in each process that has more
components. So nothing goes on only where an output isn't there. -/
theorem goes_beside_more {larger : Process context} {ρ : Rule (Process context)}
    (step : (processes context).Step first ρ last) (more : normalized first ≤ normalized larger) :
    ∃ next, (processes context).Step larger ρ next := by
  obtain ⟨⟨name, payload, body, rfl⟩, enabled, _⟩ := step
  exact processes_open.goes_beside_more ⟨name, payload, body, rfl⟩ (fun _ => rfl) enabled more

/-! ## Runs that end

Closed processes made of the output `x!(0)` and the input `for(y <- x) 0`, on the name `x = @0`: what every run that
ends has done, and that such runs exist. -/

namespace Controls

open FragmentsOfTheStep.RhoPeekOutside (channelName message receiver discard normalized_zero)

/-- The only communication there is. -/
def meet : Rule (Process []) := communicates channelName (zero []) discard

/-- What was received is thrown away, so nothing is made. -/
theorem meet_makes : meet.make = 0 := by
  have nothing : receive (quote (zero [])) discard = zero [] := by
    change receive (quote (project null)) (project null) = project null
    rw [quote_project, RhoScopedInstanceReadout.receive_project]
    rfl
  exact (congrArg normalized nothing).trans normalized_zero

theorem meet_result (before : Multiset (Process [])) : meet.result before = before - {message, receiver} := by
  change before - {message, receiver} + meet.make = _
  rw [meet_makes, add_zero]

/-- A process whose components are such outputs and inputs. -/
def Simple (process : Process []) : Prop := ∀ part ∈ normalized process, part = message ∨ part = receiver

variable {first last : Process []} {steps : List (Rule (Process []))}

theorem only_meetings (run : (processes []).Run first steps last) (simple : Simple first) : ∀ ρ ∈ steps, ρ = meet := by
  induction run with
  | nil => exact fun _ member => absurd member List.not_mem_nil
  | cons step _ ih =>
      obtain ⟨⟨name, payload, body, rfl⟩, enabled, result⟩ := step
      rw [communicates_enabled_iff] at enabled
      have same : communicates name payload body = meet := by
        have output := simple _ (Multiset.mem_of_le enabled (Multiset.mem_cons_self _ _))
        have input := simple _ (Multiset.mem_of_le enabled (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _)))
        obtain ⟨rfl, rfl⟩ := output_injective (output.resolve_right output_ne_input)
        obtain ⟨_, rfl⟩ := input_injective (input.resolve_left output_ne_input.symm)
        rfl
      rw [same, meet_result] at result
      intro ρ member
      rcases List.mem_cons.mp member with rfl | later
      · exact same
      · exact ih (fun part there =>
          simple part (Multiset.mem_of_le (Multiset.sub_le_self _ _) (result ▸ there))) ρ later

theorem made_nothing (run : (processes []).Run first steps last) (simple : Simple first) (p : Process [] → Prop)
    [DecidablePred p] : made p steps = 0 :=
  made_eq_zero_iff.mpr fun ρ member ⟨x, makes, _⟩ => by
    rw [only_meetings run simple ρ member, meet_makes] at makes
    exact absurd makes (Multiset.notMem_zero x)

theorem message_is_output : OutputOn channelName message := ⟨_, rfl⟩
theorem receiver_is_input : InputOn channelName receiver := ⟨_, rfl⟩
theorem message_no_input : ¬ InputOn channelName message := fun ⟨_, same⟩ => output_ne_input same
theorem receiver_no_output : ¬ OutputOn channelName receiver := fun ⟨_, same⟩ => output_ne_input same.symm

/-- `x!(0) | for(y <- x) 0 | for(y <- x) 0` -/
def twoInputs : Process [] := join message (join receiver receiver)

/-- `x!(0) | x!(0) | for(y <- x) 0` -/
def twoOutputs : Process [] := join message (join message receiver)

theorem twoInputs_parts : normalized twoInputs = {message, receiver, receiver} := by
  rw [twoInputs, normalized_join, normalized_join, normalized_output, normalized_input]
  rfl

theorem twoOutputs_parts : normalized twoOutputs = {message, message, receiver} := by
  rw [twoOutputs, normalized_join, normalized_join, normalized_output, normalized_input]
  rfl

/-- Where one component is left, nothing is possible. -/
theorem alone (part : Process []) (single : normalized last = {part}) : ∀ next, ¬ RhoStep last next := by
  intro next event
  obtain ⟨_, ⟨name, payload, body, rfl⟩, enabled, _⟩ := processes_step_iff.mp event
  rw [communicates_enabled_iff, single] at enabled
  exact absurd (Multiset.card_le_card enabled) (by simp)

/-- **One output and two inputs**: a run ends, and in every run that ends exactly one input gets the output. -/
theorem one_output_two_inputs :
    ((processes []).Run twoInputs [meet] receiver ∧ ∀ next, ¬ RhoStep receiver next) ∧
      ∀ steps last, (processes []).Run twoInputs steps last → (∀ next, ¬ RhoStep last next) →
        taken (OutputOn channelName) steps = 1 ∧ taken (InputOn channelName) steps = 1 := by
  refine ⟨⟨.cons ⟨⟨_, _, _, rfl⟩, ?_, ?_⟩ (.nil _), alone receiver (normalized_input _ _)⟩,
    fun steps last run rest => ?_⟩
  · rw [meet, communicates_enabled_iff, twoInputs_parts, Multiset.insert_eq_cons, Multiset.insert_eq_cons]
    exact Multiset.cons_le_cons _ (Multiset.singleton_le.mpr (Multiset.mem_cons_self _ _))
  · rw [meet_result, twoInputs_parts, normalized_input, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.insert_eq_cons, Multiset.sub_cons, Multiset.erase_cons_head, Multiset.sub_singleton,
          Multiset.erase_cons_head]
  · have simple : Simple twoInputs := fun part member => by
      rw [twoInputs_parts] at member
      simpa using member
    refine one_output run rest ?_ ?_
    · rw [made_nothing run simple, twoInputs_parts]
      simp [Multiset.countP_cons_of_pos, Multiset.countP_cons_of_neg, message_is_output, receiver_no_output,
        ← Multiset.cons_zero]
    · rw [made_nothing run simple, twoInputs_parts]
      simp [Multiset.countP_cons_of_pos, Multiset.countP_cons_of_neg, message_no_input, receiver_is_input,
        ← Multiset.cons_zero]

/-- **Two outputs and one input**: a run ends, and in every run that ends the input got one output, and the other is
left. -/
theorem two_outputs_one_input :
    ((processes []).Run twoOutputs [meet] message ∧ ∀ next, ¬ RhoStep message next) ∧
      ∀ steps last, (processes []).Run twoOutputs steps last → (∀ next, ¬ RhoStep last next) →
        taken (InputOn channelName) steps = 1 ∧ (normalized last).countP (OutputOn channelName) = 1 := by
  refine ⟨⟨.cons ⟨⟨_, _, _, rfl⟩, ?_, ?_⟩ (.nil _), alone message (normalized_output _ _)⟩,
    fun steps last run rest => ?_⟩
  · rw [meet, communicates_enabled_iff, twoOutputs_parts, Multiset.insert_eq_cons, Multiset.insert_eq_cons]
    exact Multiset.cons_le_cons _ (Multiset.le_cons_self _ _)
  · rw [meet_result, twoOutputs_parts, normalized_output, Multiset.insert_eq_cons, Multiset.insert_eq_cons,
      Multiset.sub_cons, Multiset.erase_cons_head, Multiset.sub_singleton, Multiset.erase_cons_tail _ output_ne_input,
      ← Multiset.cons_zero receiver, Multiset.erase_cons_head, Multiset.cons_zero]
  · have simple : Simple twoOutputs := fun part member => by
      rw [twoOutputs_parts] at member
      simpa using member
    have outputs : (normalized twoOutputs).countP (OutputOn channelName) = 2 := by
      rw [twoOutputs_parts]
      simp [Multiset.countP_cons_of_pos, Multiset.countP_cons_of_neg, message_is_output, receiver_no_output,
        ← Multiset.cons_zero]
    have inputs : (normalized twoOutputs).countP (InputOn channelName) = 1 := by
      rw [twoOutputs_parts]
      simp [Multiset.countP_cons_of_pos, Multiset.countP_cons_of_neg, message_no_input, receiver_is_input,
        ← Multiset.cons_zero]
    have sent := made_nothing run simple (OutputOn channelName)
    have came := made_nothing run simple (InputOn channelName)
    obtain ⟨one, left⟩ := one_input (name := channelName) run rest (by omega) (by omega)
    exact ⟨one, by omega⟩

end Controls

#print axioms processes_step_iff
#print axioms processes_exact
#print axioms processes_open
#print axioms outputs_meet_inputs
#print axioms no_order
#print axioms one_output
#print axioms one_input
#print axioms every_pair
#print axioms never_twice
#print axioms goes_beside_more
#print axioms Controls.one_output_two_inputs
#print axioms Controls.two_outputs_one_input

end Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication
