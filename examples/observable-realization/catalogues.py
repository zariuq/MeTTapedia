"""What joint evidence is lost when a community reports only vote totals?

Each word is one possible world: equal digits mean equal denotations.
A query compares two positions. A catalogue is a set, not a prior.
"""

from functools import cache
from itertools import combinations
from math import inf


PREDICTIVE = ("0001", "0100", "0121")
AMBIGUOUS = ("0000", "0102", "0123")
TARGET = (0, 2)
QUESTIONS = tuple(combinations(range(4), 2))
MENU = tuple(q for q in QUESTIONS if q != TARGET)


def yes(word, query):
    i, j = query
    return word[i] == word[j]


def marginals(panel):
    return tuple(sum(yes(w, q) for w in panel) for q in QUESTIONS)


def condition(panel, query, result):
    return tuple(w for w in panel if yes(w, query) == result)


def verdict(panel):
    """Do the survivors force the target? Don't treat no survivors as a vote."""
    if not panel:
        return "inconsistent"
    values = {yes(w, TARGET) for w in panel}
    return values.pop() if len(values) == 1 else "undecided"


@cache
def plan(panel, menu=MENU):
    """Minimum worst-case number of legal questions, and a decision tree."""
    if not panel:
        raise ValueError("empty catalogue")
    answer = verdict(panel)
    if isinstance(answer, bool):
        return 0, answer
    best, tree = inf, None
    for q in menu:
        no, ok = (condition(panel, q, b) for b in (False, True))
        if not no or not ok:
            continue
        n, left = plan(no, menu)
        m, right = plan(ok, menu)
        if 1 + max(m, n) < best:
            best, tree = 1 + max(m, n), (q, left, right)
    return best, tree


def play(word, tree):
    if tree is None:
        raise ValueError("no deciding experiment")
    path = []
    while not isinstance(tree, bool):
        q, left, right = tree
        vote = yes(word, q)
        path.append((q, vote))
        tree = right if vote else left
    return tree, path


def obstruction(panel):
    return next(((a, b) for a, b in combinations(panel, 2)
                 if yes(a, TARGET) != yes(b, TARGET)
                 and all(yes(a, q) == yes(b, q) for q in MENU)), None)


def worlds(prefix="0"):
    """Generate each partition of four positions once, in first-use order."""
    if len(prefix) == 4:
        yield prefix
        return
    for label in range(int(max(prefix)) + 2):
        yield from worlds(prefix + str(label))


def smallest_disagreement():
    """Find equally scored catalogues disagreeing on feasibility, not decoder."""
    universe = tuple(worlds())
    for size in range(1, len(universe) + 1):
        previous = {}
        for panel in combinations(universe, size):
            scores = marginals(panel)
            works = obstruction(panel) is None
            if (scores, not works) in previous:
                other = previous[scores, not works]
                return (panel, other) if works else (other, panel)
            previous[scores, works] = panel
    raise AssertionError("no disagreement")


def verify():
    universe = tuple(worlds())
    assert len(set(universe)) == len(universe) == 15
    good, blocked = smallest_disagreement()
    assert len(good) == len(blocked) == 3
    assert marginals(good) == marginals(blocked)
    assert plan(good)[0] < inf and plan(blocked)[0] == inf
    checked = 0
    for size in range(1, 4):
        for panel in combinations(universe, size):
            depth, tree = plan(panel)
            assert (depth == inf) == (obstruction(panel) is not None)
            if tree is not None:
                traces = [play(w, tree) for w in panel]
                assert max(len(path) for _, path in traces) == depth
                for w, (result, path) in zip(panel, traces):
                    assert result == yes(w, TARGET)
                    assert all(q in MENU for q, _ in path)
            checked += 1
    assert marginals(PREDICTIVE) == marginals(AMBIGUOUS)
    assert plan(PREDICTIVE) == (1, ((1, 3), True, False))
    assert obstruction(AMBIGUOUS) == ("0102", "0123")
    assert verdict(condition(PREDICTIVE, (1, 3), True)) is False
    assert verdict(condition(AMBIGUOUS, (1, 3), True)) is True
    assert verdict(()) == "inconsistent"
    return checked


if __name__ == "__main__":
    print("Catalogues checked:", verify())
    print("Smallest disagreement found:", smallest_disagreement())
    for panel in (PREDICTIVE, AMBIGUOUS):
        print("\nModels:", panel, " votes:", marginals(panel))
        depth, tree = plan(panel)
        if tree is None:
            print("Indistinguishable by allowed probes:", obstruction(panel))
        else:
            for word in panel:
                answer, trace = play(word, tree)
                print(word, trace, "=>", TARGET, answer)
        print("After declaring 1 = 3:", verdict(condition(panel, (1, 3), True)))
