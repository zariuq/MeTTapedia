# A ranking that repairs itself

[priority.tcalc](priority.tcalc) keeps beliefs and goals in a single Transform
space. A fire report raises the score of fire from 2 to 10. Its continuation
remembers 2 and installs a one-shot receiver for fire reaching first place.
At that moment the receiver requests a retraction. The same repair rule
moves fire back down. Shelter stays ahead of water through both passes
because their scores tie.

Run from this directory with a CeTTa build that includes Transform and Relay.

```sh
cetta --lang tcalc priority.tcalc
cetta --lang relay --relay-text ranking priority.tcalc follow.metta
python3 -B check_priority.py --binary cetta
```

The first run ends with `(retracted (belief fire) 10 2)` and the original
ordering. [follow.metta](follow.metta) takes that settled space, adds a
revision raising water to 9, and uses the same program for each subsequent
step. Its result starts with `(Settled 3 ...)`. The update and two exchanges
put water before rain. An unknown goal gives `NoRevision`. The client follows
only a unique response to one revision with an inert reply. With N slots
it allows N steps including the revision. It returns
`Unresolved` on multiple successors or incomplete exploration.

## What stays local

The first argument of `next`, `at`, `score` and `revise` names a ranking.
Two rankings can share a space even when they use identical positions and
items. Each has a finite chain of `next` edges, one distinct item per `at`
slot, and a single integer `score` for each item. A repair reads an edge and
the two current scores, then exchanges the occupants only when the left
score is strictly lower. Only those two slots change. A revision consumes
the old score and applies the supplied continuation to it. No rule traverses
the chain or reconstructs the ranking.

[ReactiveRanking.lean](../../../lean/mettapedia/Mettapedia/Cybernetics/ReactiveRanking.lean)
studies the corresponding mathematical dynamics for any linearly ordered
score type. For fixed scores every maximal sequence ends at the same
descending ranking, preserving the population and the order inside each
tie. The exact exchange count is the initial number of strict inversions.

With N items already ranked, one revised score costs one exchange per item
crossed, at most N − 1. At every point during k interleaved revisions,
exchanges so far plus remaining inversions are at most the initial
inversions plus k × (N − 1). The bound counts individual exchanges. A bag
step may perform several disjoint exchanges. The theorem
`settles_with_service` allows arbitrary intervening activity after the last
revision. It suffices that a disordered ranking eventually gets some
exchange. An unrelated clock can otherwise run forever, leaving an
inverted pair untouched.

A new tie preserves the order at the moment it appears. Start with a before
b and scores 0 and 1. Raising a to 1 before the exchange keeps a first.
Doing so just afterwards keeps b first. Both are ranked. The test exercises
both outcomes. Replacing the strict comparison with a non-strict one gives
a cycle even with fixed evidence.
