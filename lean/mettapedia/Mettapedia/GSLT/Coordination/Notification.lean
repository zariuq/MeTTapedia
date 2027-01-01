module

public import Mettapedia.GSLT.Coordination.Notification.LeastWakePolicy
public import Mettapedia.GSLT.Coordination.Notification.Activation
public import Mettapedia.GSLT.Coordination.Notification.BagQuestions
public import Mettapedia.GSLT.Coordination.Notification.HandingOn
public import Mettapedia.GSLT.Coordination.Notification.WaitingLine

/-!
# Telling those who wait

Parties wait for a shared state to let them proceed, and whoever changes the state has to tell them.
These modules ask how little has to be told and how little has to be known for it.

* `LeastWakePolicy`: the least policy that loses no wake-up, for notifiers that see all, part or
  nothing of the state; the least note of a waiter from which it can be carried out; the price of a
  coarser note.
* `Activation` characterizes permanently blocked requests and the exact condition under which
  local notifications suffice. A change of permission can enable a waiting communication.
* `BagQuestions`: the least policy computed for questions to a bag of atoms: one pattern, several
  patterns, absences, alternatives; an index by heads; and why a notifier that must not only hint but
  say for certain needs unbounded memory.
* `WaitingLine`: those who have been told stand in a line, sharers look together and takers alone, and
  nobody passes who has waited longer. When any number of workers decide as one, and why nobody starves.
* `HandingOn`: a message is handed along the line and stops at the rule that takes it. What this saves,
  why no wake-up is lost by it, and in which order the looks must be made so that the outcome depends on
  the order of arrival alone.

## Neighbours

That a notification is a hint, after which the waiter looks again, is the discipline of Lampson and
Redell (*Experience with processes and monitors in Mesa*, 1980). Computing from the program whom a
change can concern is automatic signalling: for monitors, Ferles, Van Geffen, Dillig and Smaragdakis
(*Symbolic reasoning for automatic signal placement*, PLDI 2018) prove by a solver, for each
critical section, that no signal, one signal or a broadcast is enough. Match algorithms for
production systems (Forgy, *Rete*, 1982; Miranker, *TREAT*, 1987) index rules by the tests of their
patterns, which is a note in the sense used here. A blocked transaction that waits for the variables
it has read (Harris, Marlow, Peyton Jones and Herlihy, *Composable memory transactions*, 2005) keeps
a note of another kind: what it looked at, not what it asked.
-/
