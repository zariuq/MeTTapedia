module

public import Mettapedia.GSLT.Coordination.InteractionLaws.Accounts
public import Mettapedia.GSLT.Coordination.InteractionLaws.EachConditionAlone
public import Mettapedia.GSLT.Coordination.InteractionLaws.TakenOnce
public import Mettapedia.GSLT.Coordination.InteractionLaws.Uses
public import Mettapedia.GSLT.Coordination.InteractionLaws.Absence
public import Mettapedia.GSLT.Coordination.InteractionLaws.Order
public import Mettapedia.GSLT.Coordination.InteractionLaws.PrivateNames
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingRulesControls
public import Mettapedia.GSLT.Coordination.InteractionLaws.WaitingInLine
public import Mettapedia.GSLT.Coordination.InteractionLaws.BeforeOrAfter
public import Mettapedia.GSLT.Coordination.InteractionLaws.FiringAgain
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.WhatEndsAChoice
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.EqualThings
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.Transactions
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.OrderOfTurns
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.WithQuestions
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.MayRest
public import Mettapedia.GSLT.Coordination.InteractionLaws.HoldingAnew.Runs
public import Mettapedia.GSLT.Coordination.InteractionLaws.NewSpaces
public import Mettapedia.GSLT.Coordination.InteractionLaws.RholangReceives
public import Mettapedia.GSLT.Coordination.InteractionLaws.RhoCommunication
public import Mettapedia.GSLT.Coordination.InteractionLaws.RhoNewNames
public import Mettapedia.GSLT.Coordination.InteractionLaws.ConstraintHandlingRules
public import Mettapedia.GSLT.Coordination.InteractionLaws.ErlangReceive
public import Mettapedia.GSLT.Coordination.InteractionLaws.ErlangIdentities
public import Mettapedia.GSLT.Coordination.InteractionLaws.LiveWords
public import Mettapedia.GSLT.Coordination.InteractionLaws.LiveWordsInStores
public import Mettapedia.GSLT.Coordination.InteractionLaws.HalfComputed
public import Mettapedia.GSLT.Coordination.InteractionLaws.RepeatedPatterns

/-!
# Laws of interaction

Messages, and those who wait for them, behave alike in systems that were made apart from each other: one message wakes
one of two receivers, a join has all its messages or takes none, an answer and a cancellation exclude each other. These
modules state such laws once, for any state that holds things and any step that says what it takes, reads and makes. A
law asks only for the conditions that it needs, and each condition has a system that lacks it, meets the others, and
breaks the law.

* `Accounts`: the notion (`Interaction`), the conditions, and the two halves of the state equation over a run.
* `EachConditionAlone`: for each condition a system that lacks it alone.
* `TakenOnce`: what the steps of a run can take, together.
* `Uses`: what one step needs, what it leaves, and who can still do what.
* `Absence`: rules that go only if something isn't there: what comes instead, and two that exclude each other.
* `Order`: what is passed over isn't in the way and keeps its place; first come, first served.
* `BeforeOrAfter`: whether the transform or the atom comes first matters for who wins and for who is told, and not for
  what can happen.
* `FiringAgain`: when a rule that takes nothing fires again.
* `HoldingAnew`: such a rule that fires once each time that its choice holds and is looked at, whatever the order of the
  turns, and what it has to keep for that. In `HoldingAnew.MayRest`: when a rule that waits may rest. In
  `HoldingAnew.Transactions`: what the others see of several steps that are made as one.
* `PrivateNames`: who can get to know a name, and who notices what is done at it.
* `LiveWords`: which words a system knows. A word is dead if almost any other word could be written in its place, and
  nobody would notice. `LiveWordsInStores`: transforms that wait, as atoms of the store or in a second list.
* `HalfComputed` studies requests while a term is computing. `RepeatedPatterns` checks the
  additional equality when one variable captures several independently computing terms.

| law | theorem | conditions |
|---|---|---|
| of two receivers at most one gets a message; an answer and a cancellation exclude each other | `Interaction.Spends.one_taker`, `Interaction.Spends.never_both` | `Spends` |
| and either receiver can be the one | `Interaction.Open.either_never_both` | `Spends`, `Open` |
| messages and receivers meet in pairs: exactly one of two receivers; one of two messages, and the other stays | `Interaction.meetings`, `Interaction.exactly_one`, `Interaction.one_receiver` | `Spends`, `Leaves`, and no message is left beside a receiver |
| that is so where nothing more happens | `Interaction.Answers.at_rest` | `Answers` |
| a receiver that stays serves each message once | `Interaction.server_serves_all` | `Spends`, `Leaves` |
| a read leaves what it reads, and is in nobody's way | `Interaction.read_stays`, `Interaction.Open.after_reader` | `Finds`, `Leaves`; `Open` |
| a join has all its messages or takes none | `Interaction.Finds.all_there`, `Interaction.Finds.waits` | `Finds` |
| who is no longer possible was overtaken by one who took | `Interaction.Open.overtaken` | `Open`, `Leaves` |
| two takes, or a take and a read, are not met by one thing | `Interaction.Finds.one_use` | `Finds` |
| of alternatives the one whose messages are there | `Interaction.only_alternative` | `Answers`, `Finds` |
| a receiver goes on past messages that it doesn't want | `Interaction.Answers.passes_over` | `Answers` |
| and those keep their places | `Interaction.passed_over_in_place` | `KeepsPlaces`, `Leaves` |
| first come, first served | `Interaction.InOrder.run`, `Interaction.InOrder.oldest` | `InOrder` |
| what comes instead comes at once, and only if nothing is there now | `Interaction.Answers.decides`, `Interaction.AsksNow.default_only_if_none` | `Answers`; `AsksNow`, `Finds` |
| of two that make a mark and exclude the mark of the other never both go; exactly one goes | `Interaction.AsksNow.never_both`, `Interaction.exactly_one_goes` | `AsksNow`, `Leaves`; and `Answers`, `Spends` |
| what can happen while a program leaves transforms and adds atoms is what can happen when all are there at once, in every order | `BeforeOrAfter.puts_iff_run`, `BeforeOrAfter.transform_or_atom_first` | none asks for an absence, and the program is told nothing |
| a rule that takes nothing fires again with what has ended and holds again | `FiringAgain.fires_again` | `Prompt` |
| and not with what was there at every look since | `FiringAgain.not_again`, `FiringAgain.unseen` | `Sparing` |
| if it goes by what has happened, and not by what its looks have found, it fires once each time that its choice holds and is looked at | `HoldingAnew.Anew.each_time`, `HoldingAnew.by_looks_anew_iff` | |
| and equally often in every order of the turns | `HoldingAnew.same_firings_in_every_order` | each time that the choice holds has a look |
| for that it keeps of each firing whether something has come since that has to be absent | `HoldingAnew.by_what_came` | equal things are told apart |
| and nothing, if it takes something each time | `HoldingAnew.Journal.Fresh.takes_keeps_nothing` | the same |
| a transaction around one step is that step, and what comes and goes inside was never there for the others | `HoldingAnew.Journal.Fresh.one_step`, `HoldingAnew.Journal.Fresh.never_there` | equal things are told apart |
| a rule that waits may rest when all that kept it from firing still holds: then nothing is left to do, and if it looked again it would fail for the same reasons | `HoldingAnew.MayRest.done`, `HoldingAnew.MayRest.looks_again` | none of its own questions has changed what the question of a choice had read |
| and rest is reached, if a round leaves nothing over of what a choice uses or excludes | `HoldingAnew.rest_is_reached` | nobody else has touched what a question reads, and no choice has ended with which the rule has fired |
| a name is private until it is told, and it is told by one who knew it | `Interaction.private_until_told`, `Interaction.told_by_one_who_knew` | `Finds`, `Spends`; who doesn't know the name is `Uninformed` |
| a new name from the firing on that makes it | `Interaction.new_name_private` | the same, and `AsksNow` |
| what a system does depends on its live words only, and all dead words are alike | `LiveWords.rename_dead`, `LiveWords.Dead.swap_mem` | |
| each entry method alone has the same renaming symmetries as all methods together | `LiveWords.Plain.symmetries_only` | Steps depend on visible contents and each method adds exactly its visible input. |
| adding a family of operations preserves old runs | `LiveWords.old_programs_unchanged` | Each new operation needs a marker absent initially and never produced by old operations. |
| taking before or after a computation admits a common continuation | `HalfComputed.early_or_late` | Verdicts persist and produced outputs can follow the refinement of the captures. |
| repeated occurrences give one consistent value or stay open until comparison | `RepeatedPatterns.one_value`, `RepeatedPatterns.certain`, `Controls.wait_for_equality` | Fixed definitions and independent reductions. Settled unequal values are rejected. |
| and nobody else notices what is done at it | `enabled_without` | he is `Uninformed`, and excludes only what he can see |

## The systems

Each uses the step relation of its own model, and says which conditions it meets.

| system | module | steps | conditions on what steps do | on what can happen |
|---|---|---|---|---|
| `await`, `whenever`, `choose` in a store | `WaitingRules`, with programs in `WaitingRulesControls`, and new spaces in `NewSpaces` | `Equivalence.Agents.Fires` | all | `Open` |
| the same, with atoms and rules in a line | `WaitingInLine` | those of `Equivalence.Agents.Fires` that the line prefers | all | `Answers` |
| one firing of a `transform` | `WaitingRules` | `ConstraintMultisetRewriting.Step` | all but `FindsEach` | |
| Rholang's receives | `RholangReceives` | `Equivalence.Rholang.RhoRule` | all | `Open` |
| the rho calculus | `RhoCommunication`, and new names in `RhoNewNames` | `RhoChannelFragment.RhoStep` | all | `Open` |
| Constraint Handling Rules, refined semantics | `ConstraintHandlingRules` | `CHR.Step` | all | where a run ends no rule applies |
| Erlang's `receive`, with a time limit or in a loop | `ErlangReceive` | `ReceiveTimeout`, `Mailbox.selectFirst` | all | `Answers` |
| Erlang's processes, with the messages on their way | `ErlangIdentities` | `ActorSystem.step?` | all, from states that a program can reach | |

## Where they differ

* Two reads of a `transform` may be met by one atom, two heads of a rule of CHR may not
  (`WaitingRules.transform_reads_may_share`, `ConstraintHandlingRules.heads_are_apart`). This is the condition
  `FindsEach`.
* Which of several messages is received is open in the rho calculus, in Rholang, in CHR and for waiting rules in a store
  (`RhoCommunication.every_pair`, `RholangReceives.either_receive`, `ConstraintHandlingRules.either_item`,
  `WaitingRules.either_waiting`). In Erlang it is the oldest that is accepted (`ErlangReceive.receives_the_oldest`,
  `ErlangReceive.not_open`). This is the condition `Open`. Where it holds, no order of the messages is the order in
  which they are received (`Interaction.Open.no_order`), and a bag has no places (`Interaction.no_places_in_a_bag`). A
  space that is kept and searched in a line serves in order, as Erlang's mailbox does (`WaitingInLine.takes_in_order`,
  `ErlangReceive.serving_inOrder`).
* A default, something that comes instead if nothing is there now, needs a rule that asks for an absence. What a rule
  without one can do it can do beside whatever else is there (`Interaction.Open.goes_beside_more`), so the rho calculus
  and Rholang's receives have none (`RhoCommunication.goes_beside_more`, `RholangReceives.goes_beside_more`). Erlang has
  it as the limit zero (`ErlangReceive.gives_up_only_where_none`, `ErlangReceive.decides_at_once`), a store of waiting
  rules as `else` (`WaitingRules.else_only_if_none`, `WaitingRules.else_at_once`), and CHR by the order of its rules
  (`ConstraintHandlingRules.Controls.default_by_order`).
* A rule that takes nothing must remember for what it fired. With a propagation history it never fires twice with the
  same constraints, also if the absence that it asks for has ended and holds again (`FiringAgain.history_sparing`,
  `FiringAgain.standing_rule_refuses`). A `whenever` remembers only what its last look found, so then it fires again
  (`FiringAgain.whenever_fires_again`). The two agree exactly if no choice that has ended ever holds again
  (`FiringAgain.history_prompt_iff`). What ends and holds again between two looks the second one misses, so how often it
  fires depends on the order of the turns (`HoldingAnew.Controls.in_between`). A rule that goes by what has come since
  its firing misses nothing that it looks at, as if each choice were removed from the history as soon as it has ended
  (`HoldingAnew.by_what_came`, `HoldingAnew.anew_iff_removed`).
* What tells a name differs. In the rho calculus and among Rholang's receives nobody finds a receiver, so who waits with
  a name in his text tells it to nobody (`RhoCommunication.private_until_told`,
  `RholangReceives.name_private_until_told`). The rules that wait at a space can be listed, so there who waits in public
  tells what is in his text (`WaitingRules.NewSpaceControls.listed`). And the closed names of the rho calculus are
  quoted processes, which whoever is sent the process can make (`RhoCommunication.Controls.quoted_name_made_up`). A new
  name must be a variable there. In Erlang the name is the identity of a process, and only that process looks at what is
  sent there. So a name can go round among some processes although everybody knows the way to them
  (`ErlangIdentities.Controls.inside_is_not_told`).
* What makes a name new differs. In the rho calculus it is a variable that `new` binds. The step that makes a new space
  excludes all that names it (`WaitingRules.new_is_another`). An Erlang process is given the next number, which is new
  because no step makes an identity up. Nobody looks whether some value has it already (`ErlangIdentities.Counted.step`,
  `ErlangIdentities.Controls.new_needs_counted`).

Everything here is about models of the languages. That a system's code keeps to its model is another question.
-/

@[expose] public section
