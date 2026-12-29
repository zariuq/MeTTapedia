module

public import Mettapedia.GSLT.Dynamics.RuleChange.Spans
public import Mettapedia.GSLT.Dynamics.RuleChange.Books
public import Mettapedia.GSLT.Dynamics.RuleChange.Recheck
public import Mettapedia.GSLT.Dynamics.RuleChange.Sequences
public import Mettapedia.GSLT.Dynamics.RuleChange.Controls
public import Mettapedia.GSLT.Dynamics.RuleChange.Bags
public import Mettapedia.GSLT.Dynamics.RuleChange.Histories
public import Mettapedia.GSLT.Dynamics.RuleChange.Proofs
public import Mettapedia.GSLT.Dynamics.RuleChange.OpenFacts
public import Mettapedia.GSLT.Dynamics.RuleChange.Meanings
public import Mettapedia.GSLT.Dynamics.RuleChange.WaitingRules
public import Mettapedia.GSLT.Dynamics.RuleChange.WaitingInStores
public import Mettapedia.GSLT.Dynamics.RuleChange.Settings
public import Mettapedia.GSLT.Dynamics.RuleChange.Readers
public import Mettapedia.GSLT.Dynamics.RuleChange.Together
public import Mettapedia.GSLT.Dynamics.RuleChange.Classes
public import Mettapedia.GSLT.Dynamics.RuleChange.Drift
public import Mettapedia.GSLT.Dynamics.RuleChange.Untouched
public import Mettapedia.GSLT.Dynamics.RuleChange.Judge
public import Mettapedia.GSLT.Dynamics.RuleChange.OwnJudge
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Rules
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Behaviour
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Authored
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.HandOver
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Log
public import Mettapedia.GSLT.Dynamics.RuleChange.SixRuleLoop.Versions

/-!
# Changing the rules of a running system

A system runs by rules. Somebody changes them while it runs, and that may be the system itself. Which of the things that
were known about it are still true? What has to be looked at again, and what need not be?

A change says which rules stay, which go and which come. Seen as mathematics it is a pair of maps out of what is
shared, `old ← shared → new`. If rules only come, one map is enough. If rules also go, there may be no map from the
old system to the new one, and still there is much that can be said.

One thought runs through all of it. A proof uses rules in two ways. Either it *fires* some of them: this can happen,
because this rule fires and then that one. Or it *goes through all* of them: whichever rule fires, this stays true. For
the first kind look at the rules that go, for the second kind at the rules that come. A proof that something happens in
the end does both, so look at both. The rules that stay need no second look.

## 1. Which changes are well-behaved, and in which way?

**What is kept without any check**

| the change | what is kept | |
|---|---|---|
| rules only come | what can happen | `Book.can_mono`, `Book.positive_mono` |
| rules only go | what never happens | `Book.never_anti` |
| a rule is split into parts | what can happen, in more steps | `Book.within_of_split` |
| no step comes or goes at the states that the system gets to | all that can be said about steps | `Book.sat_iff_of_sameSteps` |
| some facts are touched only by rules that stay, and these look at nothing else | what can become of these facts | `Table.verdict_kept_iff` |
| any change | what the shared rules can do alone; each history and each proof that uses only them | `Book.can_of_shared_rules`, `Book.survives_iff` |

**What is kept after a check**

| what was known | to check | |
|---|---|---|
| this never happens, by an invariant | each rule that comes keeps the invariant | `Book.never_after` |
| this happens in the end, by a measure | each rule that comes lowers the measure; where only a rule that goes could fire, one that comes can | `Book.eventually_after`, `Book.goesOn_new_iff` |
| this can happen | in the place of each firing of a rule that goes there is a run of the new system | `Book.can_kept_iff` |

Nothing less is enough to keep the invariant, the measure, or all that can happen (`Book.never_leaves_iff`,
`Book.lowers_new_iff`, `Book.can_kept_iff`). To keep a single promise sometimes less will do: another measure, or
another run in the place of the one that is gone (`Book.eventually_after_of_ends`, `Book.can_of_repaired`).

**As maps.** A map between systems that carries each step to a step keeps what can happen next. One that carries a
step to a run keeps what can happen. One that covers, so that nothing new happens at the states that come from the old
system, keeps what never happens and what is true after every step. One that does both keeps every modal statement. A
change has two maps, and what it keeps is read off from these two (the table in `Spans`).

**As sub-categories.** The systems with the same stock of rules and the changes between them are a category
(`Theories`). A class of changes should be closed: two of them, one after the other, make a change of the same class.
Then it is a category itself. Every promise gives such a class: if each change keeps the promise, all of them in a row
do (`Theories.Preserves`). It is different for changes that were looked at separately and are made *at once*. A class
that contains with a change also its parts is good for this exactly if it is given by two lists, which rules may come
and which may go (`Theories.lists_both`, `Theories.separate_iff_lists`). "Small changes" are no such class. They add up
(`Theories.small_changes_add_up`), and in small steps one gets everywhere (`Drift.everywhere_in_small_steps`).

## 2. What to ask before a change

1. **What has to stay true?** That something can happen, that something never happens, or that something happens in the
   end? Each of them asks for another check. And is the number that is changed a part of the promise (`Settings`)?
2. **Which rules will be in force?** Not what the text says, but what the version that will run makes of it (`Readers`).
3. **Does each new rule keep what must never be broken?** At all states of the invariant, and not only at those that one
   has seen (`Book.never_leaves_iff`).
4. **In which state will the change find the system?** What the new version relies on has to hold at all states that the
   old one gets to (`Book.never_after_running_iff`).
5. **Was a rule that goes the only one for some case?** Then the system stands still there, unless a new rule takes over
   (`Book.goesOn_new_iff`).
6. **What is open at the moment of the change?** A question that was sent, a tool that runs, a rule that waits. Is there
   still a rule that takes the answer, and does it take it for what it was meant to be (`OpenFacts`, `Meanings`,
   `WaitingRules`)?
7. **Has somebody else changed something in the meantime?** A check of single rules is still good. Whether the whole
   goes on has to be looked at again (`Together`).
8. **Is this kept fully, or only nearly?** If only nearly: how much may one change lose, how many changes come before a
   repair, and is the new version compared with the last one or with the first (`Drift`)?
9. **Does the change touch what checks the changes?** The rules of the judge, the facts that it relies on, or what it
   will accept the next time (`Untouched`, `OwnJudge`, `Judge`)?
10. **What if it was wrong?** One can take the change back. But what has happened in the meantime stays
    (`Controls.whole_forgets_middle`, `SixRuleLoop.reminders_stay`), and to take back is a change, too, with the same
    questions. Can the earlier version read what was written since?

## 3. What a system tries when it changes itself, and what comes of it

The examples are changes of a small loop that talks to a language model and to tools (`SixRuleLoop`).

| the change | what comes of it |
|---|---|
| **a number**, a limit or a threshold | Looser: nothing is lost, and to check are only the firings that are new. Tighter: nothing new can happen, and to check is whether it still goes on. The promise may have to change with the number (`Limits.never_more_iff`). |
| **a wording** | No rule is changed. What was proved for every answer holds for every wording (`SixRuleLoop.any_wording`). How often the good answer comes is not in the rules. That has to be measured. |
| **a rule is added**: the loop may doze off | What it could do it still can. But now it can also rest without having said so, since the new rule breaks an invariant (`SixRuleLoop.lazy_rests_silently`). |
| **a rule is taken out**: no reminder any more | Nothing bad can happen that couldn't before. But at an answer that only this rule took the loop stands still (`SixRuleLoop.shared_stuck`). |
| **a rule is replaced**: the loop rests instead of being reminded | One check for the new rule, one for the place of the old one, and it is good (`SixRuleLoop.calm_never_silent`, `SixRuleLoop.calm_comes_back`). What only the old rule could do is gone (`SixRuleLoop.calm_does_not_think_on`). |
| **a rule is split** | The loop can do what it could, but another rule can come in between (`SixRuleLoop.split_may_not_rest`). |
| **an ability is taken away** while it is in use | All at once: the last result is never read (`SixRuleLoop.turn_never_comes`). With a hand-over, first what opens goes, and at last what closes: then it ends well (`SixRuleLoop.handed_over`). |
| **a rule that only the old version understands** stays in the text | The text is the same, and the rule is not there (`SixRuleLoop.waits_unread`). |
| **the checks are changed** | A list of rules that may come, which itself can only get shorter, keeps the promise for ever, if each rule on it does (`SixRuleLoop.good_list_iff`). If the checks may be loosened first, everything can come second (`Judge.Tests.first_the_tests_then_the_program`). |

None of these changes gives an error when it is made. What is wrong with it shows later: something happens that
shouldn't, or something doesn't happen any more. So the questions belong before the change.

## Where to find what

* `Spans`, `Books`, `Recheck`, `Sequences`, `Controls`: what a change is, what it keeps, what to check, changes in a
  row, and small systems in which each condition fails.
* `Bags`, `OpenFacts`, `Meanings`, `WaitingRules`, `WaitingInStores`: rules that take facts and make facts, and what
  becomes of the facts that lie there when the change comes.
* `Histories`, `Proofs`: which histories, logs and proofs survive.
* `Settings`, `Readers`, `Together`, `Classes`, `Drift`: numbers, wordings and readers, two changes at once, classes of
  changes, many small losses.
* `Untouched`, `OwnJudge`, `Judge`: changes that touch what checks the changes.
* `SixRuleLoop`: the example.
-/
