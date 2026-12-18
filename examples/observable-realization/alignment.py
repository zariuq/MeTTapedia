"""Identify translations using overlapping contacts, not privileged global names."""

from collections import Counter
from itertools import combinations, permutations, product


LABELS = (0, 1, 2)
DICTIONARIES = tuple(permutations(LABELS))
GRID = tuple((i, j + 3, (i + j) % 3) for i in LABELS for j in LABELS)
TRUTH = ((1, 2, 0), (0, 2, 1), (2, 0, 1), (2, 1, 0), (1, 0, 2), (0, 1, 2))


def meetings(people):
    """Three contacts for each pair of new participants."""
    for other in range(1, people, 2):
        yield 0, other, 0
        if other + 1 == people:
            yield 0, other, 1
        else:
            yield 0, other + 1, 1
            yield other, other + 1, 2


def record(truth, meeting):
    """The result mentions only participants and their own local names."""
    a, b, label = meeting
    return a, truth[a].index(label), b, truth[b].index(label)


def models(people, evidence):
    """Quotient out a common renaming by fixing a coordinate frame."""
    evidence = tuple(evidence)
    for others in product(DICTIONARIES, repeat=people - 1):
        charts = (LABELS, *others)
        if all(charts[a][x] == charts[b][y] for a, x, b, y in evidence):
            yield charts


def ask(charts, action):
    """Present local name x from participant a to b. Which name does b give it?"""
    a, x, b = action
    return charts[b].index(charts[a][x])


def next_experiment(possible, pairs):
    """Minimize the largest surviving cell, breaking ties in input order."""
    best = None
    size = len(possible)
    for a, b in pairs:
        for x in LABELS:
            action = (a, x, b)
            votes = Counter(ask(world, action) for world in possible)
            worst = max(votes.values())
            if worst < size:
                best = action
                size = worst
    return best


def grid_trial(truth):
    records = tuple(record(truth, entry) for entry in GRID)
    candidates = list(models(6, records))
    question = next_experiment(candidates, [(0, 3)])
    if question is None:
        raise AssertionError("the grid should leave a choice at the origin")
    predictions = [ask(h, question) for h in candidates]
    measured = ask(truth, question)
    revision = (*question, measured)
    revised = list(models(6, records + (revision,)))
    return records, candidates, question, predictions, measured, revised


def connected(people, agenda, keep):
    reached = {0}
    while True:
        before = len(reached)
        for a, b, color in agenda:
            if color in keep and (a in reached or b in reached):
                reached.update((a, b))
        if before == len(reached):
            return len(reached) == people


def verify():
    for n in range(1, 7):
        truth = TRUTH[:n]
        plan = tuple(meetings(n))
        hub = tuple((0, i, name) for i in range(1, n) for name in (0, 1))
        if (len(plan), len(hub)) != ((3 * (n - 1) + 1) // 2, 2 * (n - 1)):
            raise AssertionError((n, plan, hub))
        for schedule in (plan, hub):
            evidence = tuple(record(truth, event) for event in schedule)
            if len(list(models(n, evidence))) != 1:
                raise AssertionError(schedule)
            for i in range(len(evidence)):
                shortened = evidence[:i] + evidence[i+1:]
                if len(list(models(n, shortened))) < 2:
                    raise AssertionError((schedule, i))
    if not all(connected(6, GRID, pair) for pair in combinations(LABELS, 2)):
        raise AssertionError("incomplete two-color connectivity")
    for truth in (TRUTH, (LABELS,) * 6):
        records, possible, action, predicted, actual, revised = grid_trial(truth)
        if (*action, actual) != record(truth, (0, 3, 1)):
            raise AssertionError("this decision should reproduce the second anchor")
        if len(possible) != 2 or set(predicted) != set(LABELS) - {records[0][3]}:
            raise AssertionError((possible, action, predicted))
        if list(models(6, records + records[:1])) != possible:
            raise AssertionError("repeating the first contact conveyed information")
        if len(revised) != 1 or ask(revised[0], action) != actual:
            raise AssertionError((possible, action, actual, revised))
        for a, x, b in product(range(6), LABELS, range(6)):
            query = a, x, b
            if ask(truth, query) != ask(revised[0], query):
                raise AssertionError(query)
    return True


if __name__ == "__main__":
    verify()
    records, possible, action, predicted, observed, revised = grid_trial(TRUTH)
    print("Nine contacts, using local names:", records)
    print("Possible translations:", len(possible))
    print("Next question (from, local name, to):", action)
    print("Competing predictions:", predicted, "observed:", observed)
    print("Possible translations after revision:", len(revised))
    print("Nine participants, contacts:", len(tuple(meetings(9))), "vs. 16 via hub")
