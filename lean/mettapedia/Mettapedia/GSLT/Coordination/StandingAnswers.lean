module

public import Mettapedia.GSLT.Coordination.StandingAnswers.JudgedInSteps
public import Mettapedia.GSLT.Coordination.StandingAnswers.OneMoment
public import Mettapedia.GSLT.Coordination.StandingAnswers.SeveralFirings

/-!
# When the answers of a question stand

The condition of a rule can contain a question: a piece of program that reads the store, may change it, and gives
answers. Each answer can fire the rule, and between the question and the firing others may change the store. The rule
that these modules study: **what a question has read must still be so, except what it has changed itself.**

* `JudgedInSteps`: how that is judged. From one firing to the next only what has changed since the last judgement has to
  be looked at, and nobody has to know whose a change is.
* `OneMoment`: what it is worth. All that the question hasn't changed itself is as it read it, and nothing more is
  guaranteed: when it is as if the question had been asked at one moment, and what can happen otherwise.
* `SeveralFirings`: one question with many answers. What each firing changes counts for the next ones, also for answers
  that are rows of a list which the firings take away.

| law | theorem | conditions |
|---|---|---|
| a read stands later exactly if it stood before and nothing has met it since | `Reads.plain_append_iff` | its question changes nothing that it gives |
| judged in steps or from the read on, all verdicts are the same | `same_verdicts` | |
| a judgement may go on from now exactly if it is made now | `Reads.may_move_iff` | |
| what has fallen has fallen for all answers that rest on it | `refused_for_all` | the question doesn't change it itself, or read it anew |
| each change is looked at once for a read | `looks_once` | the judge moves what stands and remembers what has fallen |
| at a firing all is as it was read | `as_it_was` | what the question hasn't changed itself |
| a question that only looked is as if asked at the firing | `looked_only`, `asked_again` | its reads stand, or it has the same answers when it is asked again |
| so is one that did something | `firing_is_the_moment` | the others leave alone what it reads and changes, and what it has changed |
| or it has a moment of its own | `nobody_in_between`, `one_moment` | nobody is in between; what the others do there disturbs nothing before the moment and is noticed by nothing after it |
| if each firing changes what was read, one answer fires | `one_fires` | the question doesn't change it itself, or read it anew |
| an answer that is a row has its row, and as many stand as rows are left | `row_is_there`, `as_many_as_left` | the rank moves with the moment; none has come |

The rule doesn't promise that one moment explains a question: `Controls.lost_update`, `Controls.two_numbers` and
`Controls.seen_half_done` are the three ways in which it can fail.

A rule that takes nothing also has to know when it fires again with the same answers. That is in
`InteractionLaws.HoldingAnew.WithQuestions`.

Everything here is about a model. That a system's code keeps to it is another question.
-/

@[expose] public section
