module

public import Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication
public import Mettapedia.GSLT.Coordination.InteractionLaws.PrivateNames
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context
public import Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

/-!
# A new name of the rho calculus is private until it is told

`new x in P` makes a channel that nobody else has. This is `PrivateNames` for the communications of the rho calculus.
The new name is a variable, the first one of a context that has one name more. Who doesn't have it is a process that is
written without it, in the context before (`WithoutIt`). Processes are taken modulo the equations of the calculus, so it
is enough that one way to write the process is without the name (`withoutIt_iff`).

* **Private until told** (`private_until_told`): as long as no output on a name of the others carries the new name, a
  receiver who doesn't have it isn't sent it, and goes on without it. For `new x in mine | others` it is enough to look
  at the outputs of `mine` (`start_beside`).
* **Nobody else notices** (`unnoticed`): until then he can receive the same with and without all that carries the name.
* What is said at the new name stays there (`Controls.nobody_hears`). Once the name is told, who was sent it has it, and
  answers on it (`Controls.told_and_used`).
* **Difference**: the closed names of the calculus are quoted processes, and no secrets. Who is sent the process `p` can
  make the name `@p`, though nobody had it and nobody sent it (`Controls.quoted_name_made_up`). So the law is about
  names that are variables, as `new` binds them.

`RhoWithNew` is the calculus with `new`. There, the program that says something at a new name makes this name, and
nothing else is possible (`WithNew.privately_only_makes_the_name`); and the program that tells the name runs to its end
(`WithNew.disclosing_ends`). That no expression with only names that are in use is equal to the new one is
`FreshAllocation.cannot_quote_allocated`.

Literature: L. G. Meredith, M. Radestock, *A reflective higher-order calculus*, Electronic Notes in Theoretical Computer
Science 141(5), 2005. R. Milner, J. Parrow, D. Walker, *A calculus of mobile processes, I*, Information and Computation
100(1), 1992.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication

open Interaction
open Mettapedia.OSLF.Binding hiding instantiate instantiateArgs
open RhoSchema RhoQuotationClassFibres RhoEquationConstructorControls RhoIntrinsicReadback
open RhoScopedParallelInventory RhoScopedConstructorInventory RhoIntrinsicCanonicalBag
open RhoScopedInstanceReadout (receive receiveRaw receive_project)
open RhoScopedEventPresheaf (substitute_id substitute_comp substitute_join substitute_quote substitute_drop)
open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits.Equivalence (Rule)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open ContextualCommunicationProfiles ContextualCommunicationPlugging
open FragmentsOfTheStep.RhoChannelFragment

variable {context destination : Ctx sig}

local instance : DecidableEq (Process context) := Classical.decEq _

/-! ## Putting names for variables -/

theorem change_output (change : Sub sig context destination) (name : Name context) (payload : Process context) :
    bindQ change (outputClass name payload) = outputClass (bindQ change name) (bindQ change payload) := by
  induction name using Quotient.inductionOn with
  | _ name =>
    induction payload using Quotient.inductionOn with
    | _ payload => rfl

theorem change_input (change : Sub sig context destination) (name : Name context)
    (body : Process (Srt.nm :: context)) : bindQ change (inputClass name body) =
      inputClass (bindQ change name) (bindQ (liftSub change [Srt.nm]) body) := by
  induction name using Quotient.inductionOn with
  | _ name =>
    induction body using Quotient.inductionOn with
    | _ body => rfl

/-- Receiving goes along with it. -/
theorem change_receive (change : Sub sig context destination) (name : Name context)
    (body : Process (Srt.nm :: context)) : bindQ change (receive name body) =
      receive (bindQ change name) (bindQ (liftSub change [Srt.nm]) body) := by
  induction name using Quotient.inductionOn with
  | _ name =>
    induction body using Quotient.inductionOn with
    | _ body =>
      have left : receive (project name) (project body) = project (bind (receiveRaw name) body) :=
        receive_project name body
      have right : receive (project (bind change name)) (project (bind (liftSub change [Srt.nm]) body)) =
          project (bind (receiveRaw (bind change name)) (bind (liftSub change [Srt.nm]) body)) := receive_project _ _
      change bindQ change (receive (project name) (project body)) =
        receive (project (bind change name)) (project (bind (liftSub change [Srt.nm]) body))
      rw [left, right]
      change project (bind change (bind (receiveRaw name) body)) = _
      rw [bind_comp, bind_comp]
      congr 2
      funext sort position
      cases position with
      | zero => rfl
      | succ position =>
          change change sort position = bind _ (weaken (change sort position))
          rw [weaken, bind_rename]
          exact (bind_id _).symm

/-- A variable for a process is one component. -/
theorem normalized_variable (position : Var context Srt.pr) :
    (normalized (project (.var position) : Process context)).card = 1 := by
  rw [normalized_card, components_bagContents]
  rfl

/-- The substitution puts one component for each variable that stands for a process. -/
def OneForOne (change : Sub sig context destination) : Prop :=
  ∀ position : Var context Srt.pr, (normalized (project (change Srt.pr position))).card = 1

/-- Then a process has as many components as before. -/
theorem OneForOne.card {change : Sub sig context destination} (single : OneForOne change) :
    ∀ term : Term sig context Srt.pr,
      (normalized (project (bind change term))).card = (normalized (project term)).card
  | .var position => (single position).trans (normalized_variable position).symm
  | .op .nil .nil => by
      change (normalized (zero destination)).card = (normalized (zero context)).card
      rw [normalized_card, normalized_card, zero_components, zero_components]
  | .op .par (.cons first (.cons second .nil)) => by
      change (normalized (join (project (bind change first)) (project (bind change second)))).card =
        (normalized (join (project first) (project second))).card
      rw [normalized_join, normalized_join, Multiset.card_add, Multiset.card_add, single.card first, single.card second]
  | .op .out (.cons name (.cons payload .nil)) => by
      change (normalized (outputClass (project (bind change name)) (project (bind change payload)))).card =
        (normalized (outputClass (project name) (project payload))).card
      rw [normalized_output, normalized_output]
      rfl
  | .op .inp (.cons name (.cons body .nil)) => by
      change (normalized (inputClass (project (bind change name))
        (project (bind (liftSub change [Srt.nm]) body)))).card =
          (normalized (inputClass (project name) (project body))).card
      rw [normalized_input, normalized_input]
      rfl
  | .op .drp (.cons name .nil) => by
      change (normalized (drop (project (bind change name)))).card = (normalized (drop (project name))).card
      rw [normalized_card, normalized_card, drop_components, drop_components]
      rfl
  termination_by term => sizeOf term
  decreasing_by
    all_goals
      have outer := Args.cons.sizeOf_spec (S := sig) (bs := []) first (Args.cons (bs := []) second Args.nil)
      have inner := Args.cons.sizeOf_spec (S := sig) (bs := []) second Args.nil
      simp only [Term.op.sizeOf_spec]
      omega

/-- **And the components are those of before**, each with the names put in. -/
theorem OneForOne.normalized {change : Sub sig context destination} (single : OneForOne change)
    (process : Process context) :
    normalized (bindQ change process) = (normalized process).map (bindQ change) := by
  have each : ∀ part ∈ ContextualCommunicationProfiles.normalized process,
      ContextualCommunicationProfiles.normalized (bindQ change part) = {bindQ change part} := by
    intro part member
    refine normalized_singleton_of_card_one _ ?_
    have one := congrArg Multiset.card (normalized_component member)
    induction part using Quotient.inductionOn with
    | _ term => exact (single.card term).trans one
  conv_lhs => rw [← assemble_normalized process, ← assemble_substitution]
  refine normalized_assemble fun part member => ?_
  obtain ⟨before, there, rfl⟩ := Multiset.mem_map.mp member
  exact each before there

/-! ## With and without the new name

The new name is the first variable of the context. Who doesn't have it is a process that is written without it. -/

/-- The step into a context with one more name. -/
def elsewhere : Sub sig context (Srt.nm :: context) := fun _ position => .var position.succ

/-- The name or process is written without the new name. -/
def WithoutIt {sort : Srt} (value : TermQ rhoSourceE (Srt.nm :: context) sort) : Prop :=
  ∃ before : TermQ rhoSourceE context sort, bindQ elsewhere before = value

/-- It carries the new name. -/
def HasIt {sort : Srt} (value : TermQ rhoSourceE (Srt.nm :: context) sort) : Prop := ¬ WithoutIt value

/-- Puts the name `@0` for the new name, and leaves the others. -/
def forget : Sub sig (Srt.nm :: context) (Srt.nm :: context)
  | _, .zero => quoteRaw null
  | _, .succ position => .var position.succ

/-- Written without the new name is what doesn't change when another name is put for it. -/
theorem withoutIt_iff {sort : Srt} (value : TermQ rhoSourceE (Srt.nm :: context) sort) :
    WithoutIt value ↔ bindQ forget value = value := by
  constructor
  · rintro ⟨before, rfl⟩
    rw [substitute_comp]
    rfl
  · intro fixed
    refine ⟨bindQ (receiveRaw (quoteRaw null)) value, ?_⟩
    rw [substitute_comp]
    refine Eq.trans ?_ fixed
    congr 1
    funext sort position
    cases position <;> rfl

theorem elsewhere_oneForOne : OneForOne (elsewhere (context := context)) := fun _ => normalized_variable _

/-- The parts of a process that is written without the name are written without it. -/
theorem WithoutIt.part {process part : Process (Srt.nm :: context)} (without : WithoutIt process)
    (member : part ∈ normalized process) : WithoutIt part := by
  obtain ⟨before, rfl⟩ := without
  rw [elsewhere_oneForOne.normalized] at member
  obtain ⟨before, _, rfl⟩ := Multiset.mem_map.mp member
  exact ⟨before, rfl⟩

theorem output_without_iff {name : Name (Srt.nm :: context)} {payload : Process (Srt.nm :: context)} :
    WithoutIt (outputClass name payload) ↔ WithoutIt name ∧ WithoutIt payload := by
  simp only [withoutIt_iff]
  rw [change_output]
  exact ⟨output_injective, fun ⟨first, second⟩ => by rw [first, second]⟩

/-- What is received by one who doesn't have the name, from one who doesn't send it, doesn't carry it. -/
theorem received_without {name : Name (Srt.nm :: context)} {payload : Process (Srt.nm :: context)}
    {body : Process (Srt.nm :: Srt.nm :: context)} (receiver : WithoutIt (inputClass name body))
    (sent : WithoutIt payload) : WithoutIt (receive (quote payload) body) := by
  rw [withoutIt_iff] at receiver sent ⊢
  rw [change_input] at receiver
  rw [change_receive, substitute_quote, sent, (input_injective receiver).2]

theorem input_without {name : Name (Srt.nm :: context)} {body : Process (Srt.nm :: Srt.nm :: context)}
    (receiver : WithoutIt (inputClass name body)) : WithoutIt name := by
  rw [withoutIt_iff, change_input] at receiver
  exact (withoutIt_iff _).mpr (input_injective receiver).1

/-! ## Private until it is told -/

/-- **In the open**: an output on a name that those have too who don't have the new one. -/
def InTheOpen (part : Process (Srt.nm :: context)) : Prop :=
  ∃ name payload, WithoutIt name ∧ part = outputClass name payload

/-- **A receiver who doesn't have the new name** finds only outputs in the open, and doesn't make up the name. -/
theorem receiver_uninformed {name : Name (Srt.nm :: context)} (payload : Process (Srt.nm :: context))
    {body : Process (Srt.nm :: Srt.nm :: context)} (receiver : WithoutIt (inputClass name body)) :
    Uninformed HasIt InTheOpen (communicates name payload body) := by
  refine .of_seen (fun part uses carries => ?_) fun none part makes carries => ?_
  · rw [communicates_needs] at uses
    rcases Multiset.mem_cons.mp uses with rfl | same
    · exact ⟨name, payload, input_without receiver, rfl⟩
    · exact absurd (Multiset.mem_singleton.mp same ▸ receiver) carries
  · have sent := none (outputClass name payload) (by
      rw [communicates_needs]
      exact Multiset.mem_cons_self _ _)
    rw [HasIt, not_not, output_without_iff] at sent
    exact carries ((received_without receiver sent.2).part makes)

instance : DecidablePred (InteractionLaws.Told (HasIt (context := context) (sort := .pr)) InTheOpen) :=
  Classical.decPred _

/-- **A new name is private until it is told.** At the start no output in the open carries the new name, and no
communication before made one that does. Then a receiver who doesn't have the name isn't sent it, and goes on without
it. -/
theorem private_until_told {first last : Process (Srt.nm :: context)}
    {before after : List (Rule (Process (Srt.nm :: context)))} {name : Name (Srt.nm :: context)}
    {payload : Process (Srt.nm :: context)} {body : Process (Srt.nm :: Srt.nm :: context)}
    (run : (processes (Srt.nm :: context)).Run first (before ++ communicates name payload body :: after) last)
    (start : ∀ name payload, WithoutIt name → outputClass name payload ∈ normalized first → WithoutIt payload)
    (silent : ∀ ρ ∈ before, ∀ name payload, WithoutIt name → outputClass name payload ∈ ρ.make → WithoutIt payload)
    (receiver : WithoutIt (inputClass name body)) :
    WithoutIt payload ∧ WithoutIt (receive (quote payload) body) := by
  have quiet : ∀ parts : Multiset (Process (Srt.nm :: context)),
      (∀ name payload, WithoutIt name → outputClass name payload ∈ parts → WithoutIt payload) →
        ∀ part ∈ parts, ¬ InteractionLaws.Told HasIt InTheOpen part := by
    rintro parts none _ member ⟨carries, name, payload, without, rfl⟩
    exact carries (output_without_iff.mpr ⟨without, none name payload without member⟩)
  have sent := (Interaction.private_until_told processes_exact.finds (processes_exact.spends _) run (quiet _ start)
    (fun ρ member ⟨part, makes, told⟩ => quiet _ (silent ρ member) part makes told)
    (receiver_uninformed payload receiver)).1 (outputClass name payload) (by
      rw [communicates_needs]
      exact Multiset.mem_cons_self _ _)
  rw [HasIt, not_not, output_without_iff] at sent
  exact ⟨sent.2, received_without receiver sent.2⟩

/-- **Beside others.** `mine` has the new name, and `others` don't: this is `new x in mine | others`. Then it is enough
that no output of `mine` in the open carries the name. -/
theorem start_beside {mine : Process (Srt.nm :: context)} (others : Process context)
    (own : ∀ name payload, WithoutIt name → outputClass name payload ∈ normalized mine → WithoutIt payload) :
    ∀ name payload, WithoutIt name → outputClass name payload ∈ normalized (join mine (bindQ elsewhere others)) →
      WithoutIt payload := by
  intro name payload without member
  rw [normalized_join] at member
  rcases Multiset.mem_add.mp member with member | member
  · exact own name payload without member
  · exact (output_without_iff.mp (WithoutIt.part ⟨others, rfl⟩ member)).2

/-- **Nobody else notices.** Until the name is told, a receiver who doesn't have it can receive the same with and
without all that carries it. -/
theorem unnoticed {process : Process (Srt.nm :: context)} {name : Name (Srt.nm :: context)}
    {payload : Process (Srt.nm :: context)} {body : Process (Srt.nm :: Srt.nm :: context)}
    [DecidablePred (HasIt (context := context) (sort := .pr))]
    (untold : ∀ name payload, WithoutIt name → outputClass name payload ∈ normalized process → WithoutIt payload)
    (receiver : WithoutIt (inputClass name body)) : (communicates name payload body).Enabled (normalized process) ↔
      (communicates name payload body).Enabled ((normalized process).filter (¬ HasIt ·)) := by
  refine enabled_without (seen := InTheOpen) (fun part member told => ?_)
    (receiver_uninformed payload receiver) (fun _ _ no => by cases no)
  obtain ⟨carries, name, payload, without, rfl⟩ := told
  exact carries (output_without_iff.mpr ⟨without, untold name payload without member⟩)

/-! ## Examples

`x` is the new name, `pub` the name `@0`, that everybody has. -/

namespace Controls

/-- The new name. -/
def x : Name [Srt.nm] := project (.var .zero)

/-- The name `@0`. -/
def pub {context : Ctx sig} : Name context := quote (zero context)

/-- `for(y <- @0) y!(0)`: somebody who doesn't have the new name, and answers at the name that he is sent. -/
def stranger {context : Ctx sig} : Process context := inputClass pub (outputClass (project (.var .zero)) (zero _))

theorem stranger_without : WithoutIt (stranger (context := [Srt.nm])) := ⟨stranger, rfl⟩

theorem pub_without : WithoutIt (pub (context := [Srt.nm])) := ⟨pub, rfl⟩

theorem x_hasIt : HasIt x := by
  rw [HasIt, withoutIt_iff]
  intro same
  have read := congrArg RhoSchema.IntrinsicEncoding.encodeEquationClass same
  revert read
  decide

theorem communicates_makes (name : Name context) (payload : Process context) (body : Process (Srt.nm :: context)) :
    (communicates name payload body).make = normalized (receive (quote payload) body) := rfl

/-- An output and an input on one name communicate, beside whatever else is there. -/
theorem step_of_parts {first second : Process context} {name : Name context} {payload : Process context}
    {body : Process (Srt.nm :: context)} {rest : Multiset (Process context)}
    (before : normalized first = {outputClass name payload, inputClass name body} + rest)
    (afterwards : normalized second = rest + normalized (receive (quote payload) body)) :
    (processes context).Step first (communicates name payload body) second := by
  refine ⟨⟨name, payload, body, rfl⟩, ?_, ?_⟩
  · rw [communicates_enabled_iff, before]
    exact Multiset.le_add_right _ _
  · rw [communicates_result, before, add_tsub_cancel_left, afterwards]

/-- `y!(0)`, where `y` is the name that is received. -/
def answer {context : Ctx sig} : Process (Srt.nm :: context) := outputClass (project (.var .zero)) (zero _)

/-- Who receives the process `p` and answers has an output on the name `@p`. -/
theorem answer_received (payload : Process context) :
    receive (quote payload) answer = outputClass (quote payload) (zero _) := by
  induction payload using Quotient.inductionOn with
  | _ payload => exact receive_project (quoteRaw payload) (outputRaw (.var .zero) null)

theorem zero_received (payload : Process context) : receive (quote payload) (zero _) = zero _ := by
  induction payload using Quotient.inductionOn with
  | _ payload => exact receive_project (quoteRaw payload) null

theorem zero_parts : normalized (zero context) = 0 := by rw [normalized, read_zero, Multiset.map_zero]

/-- `@0!(*x) | for(_ <- x) 0`: the owner of the name sends it on `@0`, and receives on it. -/
def tells : Process [Srt.nm] := join (outputClass pub (drop x)) (inputClass x (zero _))

/-- **Once it is told, the stranger has the name, and uses it.** He is sent the name, answers on it, and the owner
receives the answer. -/
theorem told_and_used :
    (processes [Srt.nm]).Run (join tells stranger) [communicates pub (drop x) answer, communicates x (zero _) (zero _)]
      (zero _) ∧ outputClass x (zero _) ∈ (communicates pub (drop x) answer).make ∧ HasIt (outputClass x (zero _)) := by
  have answers : normalized (receive (quote (drop x)) answer) = {outputClass x (zero _)} := by
    rw [answer_received, quote_drop, normalized_output]
  refine ⟨.cons (m := join (inputClass x (zero _)) (outputClass x (zero _)))
    (step_of_parts (rest := {inputClass x (zero _)}) ?_ ?_) (.cons (step_of_parts (rest := 0) ?_ ?_) (.nil _)),
    ?_, fun without => x_hasIt (output_without_iff.mp without).1⟩
  · rw [tells, stranger, normalized_join, normalized_join, normalized_output, normalized_input, normalized_input,
      Multiset.insert_eq_cons, ← Multiset.singleton_add, add_right_comm]
    rfl
  · rw [normalized_join, normalized_input, normalized_output, answers]
  · rw [normalized_join, normalized_input, normalized_output, Multiset.insert_eq_cons, ← Multiset.singleton_add,
      add_comm, add_zero]
  · rw [zero_received, zero_parts, add_zero]
  · rw [communicates_makes, answers]
    exact Multiset.mem_singleton_self _

/-- `x!(0) | for(_ <- x) @0!(0)`: the owner says something at the name, hears it, and goes on in public. -/
def whispers : Process [Srt.nm] :=
  join (outputClass x (zero _)) (inputClass x (outputClass pub (zero _)))

/-- **As long as it isn't told, the stranger gets something else.** The owner talks at the new name and then in public,
and the stranger answers at the name that he is sent, which is `@0`. That he didn't get the new name is the law. -/
theorem whispered : (processes [Srt.nm]).Run (join whispers stranger)
      ([communicates x (zero _) (outputClass pub (zero _))] ++ communicates pub (zero _) answer :: [])
        (outputClass pub (zero _)) ∧ WithoutIt (receive (quote (zero _)) (answer (context := [Srt.nm]))) := by
  have goesOn : receive (quote (zero _)) (outputClass pub (zero _)) =
      outputClass (pub (context := [Srt.nm])) (zero _) :=
    receive_project (quoteRaw null) (outputRaw (quoteRaw null) null)
  have run : (processes [Srt.nm]).Run (join whispers stranger)
      ([communicates x (zero _) (outputClass pub (zero _))] ++ communicates pub (zero _) answer :: [])
        (outputClass pub (zero _)) := by
    refine .cons (m := join stranger (outputClass pub (zero _))) (step_of_parts (rest := {stranger}) ?_ ?_)
      (.cons (step_of_parts (rest := 0) ?_ ?_) (.nil _))
    · rw [whispers, stranger, normalized_join, normalized_join, normalized_output, normalized_input, normalized_input,
        Multiset.insert_eq_cons, ← Multiset.singleton_add]
    · rw [normalized_join, stranger, normalized_input, normalized_output, goesOn, normalized_output]
    · rw [normalized_join, stranger, normalized_input, normalized_output, Multiset.insert_eq_cons,
        ← Multiset.singleton_add, add_comm, add_zero]
      rfl
    · rw [answer_received, zero_add]
      rfl
  refine ⟨run, (private_until_told run ?_ ?_ stranger_without).2⟩
  · refine start_beside stranger fun name payload without member => ?_
    rw [whispers, normalized_join, normalized_output, normalized_input] at member
    rcases Multiset.mem_add.mp member with member | member
    · obtain ⟨rfl, -⟩ := output_injective (Multiset.mem_singleton.mp member)
      exact absurd without x_hasIt
    · exact absurd (Multiset.mem_singleton.mp member) output_ne_input
  · intro ρ member name payload _ made
    obtain rfl := List.mem_singleton.mp member
    rw [communicates_makes, goesOn, normalized_output] at made
    obtain ⟨-, rfl⟩ := output_injective (Multiset.mem_singleton.mp made)
    exact ⟨zero _, rfl⟩

/-- `x!(0) | for(_ <- @0) @0!(0)`: the owner says something at the new name, and a stranger listens in public. -/
def unheard : Process [Srt.nm] := join (outputClass x (zero _)) (inputClass pub (outputClass pub (zero _)))

/-- **What is said at the new name stays there**: nothing is possible. -/
theorem nobody_hears : ∀ next, ¬ FragmentsOfTheStep.RhoChannelFragment.RhoStep unheard next := by
  intro next event
  obtain ⟨_, ⟨name, payload, body, rfl⟩, enabled, _⟩ := processes_step_iff.mp event
  rw [communicates_enabled_iff, unheard, normalized_join, normalized_output, normalized_input] at enabled
  have output := Multiset.mem_of_le enabled (Multiset.mem_cons_self _ _)
  have input := Multiset.mem_of_le enabled (Multiset.mem_cons_of_mem (Multiset.mem_singleton_self _))
  rcases Multiset.mem_add.mp output with same | same
  · rcases Multiset.mem_add.mp input with same' | same'
    · exact output_ne_input (Multiset.mem_singleton.mp same').symm
    · have here := (output_injective (Multiset.mem_singleton.mp same)).1
      have there := (input_injective (Multiset.mem_singleton.mp same')).1
      exact x_hasIt (here ▸ there ▸ pub_without)
  · exact output_ne_input (Multiset.mem_singleton.mp same)

/-! ### A quoted process is no secret -/

open RhoSchema.IntrinsicEncoding (encodeEquationClass)

/-- The names in a process, those that are sent and received on, at any depth. -/
abbrev namesIn (process : Process []) : Set Mettapedia.OSLF.MeTTaIL.Syntax.Pattern :=
  Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context.allNames (encodeEquationClass process)

/-- **A name that is a quoted process can be made up.** Somebody sends the process `@0!(0)`, and who receives it answers
at the name of this process. Neither of them had the name in it, and nobody sent it. So the law is about names that are
variables, and not about the closed names of the calculus. -/
theorem quoted_name_made_up : ∃ (name : Name []) (ρ : Rule (Process [])), Communication ρ ∧
    (∀ part ∈ ρ.redex, encodeEquationClass name ∉ namesIn part) ∧
      ∃ part ∈ ρ.make, encodeEquationClass name ∈ namesIn part := by
  refine ⟨quote (outputClass pub (zero _)), communicates pub (outputClass pub (zero _)) answer, ⟨_, _, _, rfl⟩, ?_, ?_⟩
  · intro part member
    have other : encodeEquationClass (quote (outputClass pub (zero []))) ≠
        encodeEquationClass (pub (context := [])) := by decide
    have bound : encodeEquationClass (quote (outputClass pub (zero []))) ≠
        encodeEquationClass (project (.var .zero) : Name [Srt.nm]) := by decide
    have nothing : ∀ context : Ctx sig, encodeEquationClass (zero context) = .apply "PZero" [] := fun _ => rfl
    rw [communicates_needs] at member
    rcases Multiset.mem_cons.mp member with rfl | member
    · rw [namesIn, encode_output, outputPattern, encode_output, outputPattern, nothing]
      simp [Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context.allNames, other]
    · obtain rfl := Multiset.mem_singleton.mp member
      rw [namesIn, answer, encode_input, inputPattern, encode_output, outputPattern, nothing]
      simp [Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context.allNames, other, bound]
  · refine ⟨outputClass (quote (outputClass pub (zero _))) (zero _), ?_, ?_⟩
    · rw [communicates_makes, answer_received, normalized_output]
      exact Multiset.mem_singleton_self _
    · rw [namesIn, encode_output, outputPattern]
      simp [Mettapedia.Languages.ProcessCalculi.RhoCalculus.Context.allNames]

end Controls

/-! ## The calculus with `new`

`RhoWithNew` adds a binder `new` to the rho calculus. A step of a configuration opens it with a name that isn't reserved
in its world yet (`FreshAllocation.allocation_fresh`). These are the two programs above, written in that language. -/

namespace WithNew

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (Step engineBasePremises rewriteAt mem_rewriteAt_iff_stepAt)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (StructuralCongruence)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.FreshAllocation

set_option maxRecDepth 16384

/-- The steps of the language, on terms as they are written. -/
abbrev Steps : Pattern → Pattern → Prop := Step (engineBasePremises allocator) language

def nothing : Pattern := .apply "PZero" []
def everybodys : Pattern := .apply "NQuote" [nothing]
def send (name payload : Pattern) : Pattern := .apply "POutput" [name, payload]
def hear (name body : Pattern) : Pattern := .apply "PInput" [name, .lambda none body]
def beside (parts : List Pattern) : Pattern := .collection .hashBag parts none

/-- The first name that is made. -/
def made : Pattern := .fvar (Mettapedia.FreshString.fresh ∅)

/-- The world in which it is reserved. -/
def world : Pattern := reserve emptyWorld (Mettapedia.FreshString.fresh ∅)

/-- `new x in x!(0)` beside `for(_ <- @0) @0!(0)` -/
def privately : Pattern :=
  config emptyWorld (beside [restrict (send (.bvar 0) nothing), hear everybodys (send everybodys nothing)])

/-- Its state after the name was made. -/
def opened : Pattern := config world (beside [send made nothing, hear everybodys (send everybodys nothing)])

theorem privately_reducts : ∀ depth,
    rewriteAt (engineBasePremises allocator) language (depth + 1) privately = [opened]
  | 0 => by cbv
  | 1 => by cbv
  | depth + 2 => by cbv

theorem opened_reducts : ∀ depth, rewriteAt (engineBasePremises allocator) language depth opened = []
  | 0 => by cbv
  | 1 => by cbv
  | 2 => by cbv
  | depth + 3 => by cbv

/-- **The private program makes its name, and then nothing is possible**, at any depth of a derivation. The steps are
those on terms as they are written; that nothing is possible modulo the equations of the calculus either is
`Controls.nobody_hears`. -/
theorem privately_only_makes_the_name :
    (∀ next, Steps privately next ↔ next = opened) ∧ ∀ next, ¬ Steps opened next := by
  refine ⟨fun next => ⟨fun ⟨depth, step⟩ => ?_, ?_⟩, fun next ⟨depth, step⟩ => ?_⟩
  · have member := mem_rewriteAt_iff_stepAt.mpr step
    cases depth with
    | zero => exact absurd member List.not_mem_nil
    | succ depth =>
        rw [privately_reducts] at member
        exact List.mem_singleton.mp member
  · rintro rfl
    exact ⟨1, mem_rewriteAt_iff_stepAt.mp (by rw [privately_reducts 0]; exact List.mem_singleton_self _)⟩
  · have member := mem_rewriteAt_iff_stepAt.mpr step
    rw [opened_reducts] at member
    exact absurd member List.not_mem_nil

/-- A step modulo the equations of the calculus. -/
def StepsModulo (first second : Pattern) : Prop :=
  ∃ world' world'' before before' after after', first = config world' before ∧ StructuralCongruence before before' ∧
    Steps (config world' before') (config world'' after) ∧ StructuralCongruence after after' ∧
      second = config world'' after'

/-- `new x in (@0!(*x) | for(_ <- x) 0)` beside `for(y <- @0) y!(0)` -/
def disclosing : Pattern :=
  config emptyWorld (beside [restrict (beside [send everybodys (.apply "PDrop" [.bvar 0]), hear (.bvar 0) nothing]),
    hear everybodys (send (.bvar 0) nothing)])

theorem step_of_reduct {first second : Pattern} (depth : Nat)
    (member : second ∈ rewriteAt (engineBasePremises allocator) language depth first) : Steps first second :=
  ⟨depth, mem_rewriteAt_iff_stepAt.mp member⟩

/-- **The disclosing program runs to its end**: the name is made, it is sent, who received it answers on it, and the
owner hears the answer. -/
theorem disclosing_ends : Relation.ReflTransGen StepsModulo disclosing (config world nothing) := by
  let owner : List Pattern := [send everybodys (.apply "PDrop" [made]), hear made nothing]
  let stranger : Pattern := hear everybodys (send (.bvar 0) nothing)
  let answered : Pattern := beside [send (.apply "NQuote" [.apply "PDrop" [made]]) nothing, hear made nothing]
  have makes : StepsModulo disclosing (config world (beside (stranger :: owner))) := by
    refine ⟨emptyWorld, world, _, _, beside [beside owner, stranger], _, rfl, .refl _,
      step_of_reduct 1 (by decide_cbv), ?_, rfl⟩
    exact .trans _ _ _ (.par_comm _ _) (.par_flatten [stranger] owner)
  have sends : StepsModulo (config world (beside (stranger :: owner)))
      (config world (beside [send made nothing, hear made nothing])) := by
    refine ⟨world, world, _, _, answered, _, rfl, .refl _, step_of_reduct 2 (by decide_cbv), ?_, rfl⟩
    refine .par_cong _ _ rfl fun i first second => ?_
    match i with
    | 0 =>
        refine .apply_cong _ _ _ rfl fun i first second => ?_
        match i with
        | 0 => exact .quote_drop made
        | 1 => exact .refl _
    | 1 => exact .refl _
  have hears : StepsModulo (config world (beside [send made nothing, hear made nothing])) (config world nothing) := by
    refine ⟨world, world, _, _, beside [nothing], _, rfl, .refl _, step_of_reduct 2 (by decide_cbv), .par_singleton _,
        rfl⟩
  exact .trans (.trans (.single makes) (.single sends)) (.single hears)

end WithNew

#print axioms private_until_told
#print axioms unnoticed
#print axioms WithNew.privately_only_makes_the_name
#print axioms WithNew.disclosing_ends

end Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication
