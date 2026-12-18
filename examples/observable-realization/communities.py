"""Small independent checks on location, response diversity, permission and motive."""

from collections import defaultdict
from fractions import Fraction as Q
from functools import lru_cache
from itertools import permutations, product


def subsets(items):
    return [frozenset(x for x, yes in zip(items, flags) if yes)
            for flags in product((False, True), repeat=len(items))]


def rooms():
    """Two fresh demands. Each room asks for exactly 0, 1 or 2 active workers."""
    inputs = tuple(product(range(3), repeat=2))
    switches = tuple(product((0, 1), repeat=3))

    def local(first, second):
        return sum(tuple(first[d] + second[d] for d in world) == world for world in inputs)

    def central(signal):
        # A deterministic controller may choose an arbitrary joint output
        # per input class, not merely a threshold.
        cells = defaultdict(list)
        for world in inputs:
            cells[signal(world)].append(world)
        return sum(max(cell.count(choice) for choice in inputs) for cell in cells.values())

    return {
        "no fresh signal": central(lambda _: ()),
        "central, one fresh room": central(lambda w: w[0]),
        "local, identical rule": max(local(s, s) for s in switches),
        "local, thresholds 1 and 2": local((0, 1, 1), (0, 0, 1)),
        "central, both in time": central(lambda w: w),
    }


def threshold_check(n):
    legal = set()
    for assignment in product(range(1, n + 1), repeat=n):
        if all(sum(t <= d for t in assignment) == d for d in range(n + 1)):
            legal.add(assignment)
    if legal != set(permutations(range(1, n + 1))):
        raise AssertionError((n, legal))
    return len(legal)


def seasonal_support(active, losses):
    """Minimal rosters covering every regime after any announced losses."""
    members = sorted(set().union(*active))
    feasible = []
    for team in sorted(subsets(members), key=len):
        if any(other <= team for other in feasible):
            continue
        if all(all(team.intersection(s) - absent for s in active)
               for absent in subsets(sorted(team)) if len(absent) <= losses):
            feasible.append(team)
    return feasible


PEOPLE = ("Ari", "Bea")
GUIDES = ("local guide", "coordinator")
ROSTER = GUIDES + PEOPLE
INITIAL = frozenset((p, a, frozenset()) for p in PEOPLE for a in ("yes", "no"))


@lru_cache(maxsize=None)
def visit(team, budget, cell=INITIAL):
    """A contingent program works only if it covers every possible reply."""
    if not cell:
        return None
    for p, answer in product(PEOPLE, ("yes", "no")):
        if all(p == need and (p, answer) in receipts for need, _, receipts in cell):
            return ("visit" if answer == "yes" else "respect decline", p)
    if not budget:
        return None
    for q in ROSTER:
        if q not in team:
            continue
        arms = defaultdict(set)
        for need, answer, receipts in cell:
            if q in GUIDES:
                seen = need
            else:
                seen = answer if q == need else "no"
                if seen != "silent":
                    receipts = receipts | {(q, seen)}
            arms[seen].add((need, answer, receipts))
        plans = {seen: visit(team, budget - 1, frozenset(next_cell))
                 for seen, next_cell in sorted(arms.items())}
        if all(plans.values()):
            return ("ask", q, plans)
    return None


def grim_value(alpha, discount, moves, start, benefit=3, cost=1):
    """Evaluate one stationary deviation against grim play by finding its cycle."""
    state = start
    path = {}
    rewards = []
    while state not in path:
        path[state] = len(rewards)
        action = moves[state]
        mine = benefit * state - cost * action
        theirs = benefit * action - cost * state
        rewards.append(mine + alpha * theirs)
        state = state and action
    cut = path[state]
    stream = sum(discount**i * v for i, v in enumerate(rewards[:cut]))
    tail = sum(discount**i * v for i, v in enumerate(rewards[cut:]))
    return stream + discount**cut * tail / (1 - discount**(len(rewards) - cut))


def grim_credible(alpha, discount):
    return all(grim_value(alpha, discount, (0, 1), state) >=
               grim_value(alpha, discount, deviation, state)
               for state in (0, 1) for deviation in product((0, 1), repeat=2))


def helping_panel():
    """Ideal reservation prices: pleasure in giving, benefit, own repayment."""
    settings = ((1, 0), (1, 1), (2, 0))
    return {name: tuple(g + care*b + own*r for b, r in settings)
            for name, (g, care, own) in {"pleasure": (1, 0, 0),
                                         "recipient": (0, 1, 0),
                                         "exchange": (0, 0, 1)}.items()}


def truth_table(n):
    # The joint view is the exact number of positive replies in each group.
    names = tuple(range(n))
    queries = subsets(names)
    snapshots = tuple(product((0, 1), repeat=n))
    digest = {group: tuple(sum(x[i] for i in group) for x in snapshots)
              for group in queries}
    for known in queries:
        seen = defaultdict(list)
        for x in snapshots:
            seen[sum(x), tuple(x[i] for i in sorted(known))].append(x)
        for cell in seen.values():
            for x in cell:
                for i in names:
                    possible = {y[i] for y in cell}
                    expected = {x[i]} if i in known else {x[j] for j in names if j not in known}
                    if possible != expected:
                        raise AssertionError((x, known, i))
    return len(set(zip(*(values for group, values in digest.items() if len(group) == 2))))


def verify():
    def check(value, expected):
        if value != expected:
            raise AssertionError((value, expected))

    check(list(rooms().values()), [1, 3, 4, 9, 9])
    check([threshold_check(n) for n in range(1, 6)], [1, 2, 6, 24, 120])
    niches = [{"spring", "general"}, {"summer", "general"}]
    check(seasonal_support(niches, 0), [frozenset({"general"}), frozenset({"spring", "summer"})])
    check(seasonal_support(niches, 1), [frozenset({"general", "spring", "summer"})])
    check(seasonal_support(niches, 2), [])
    for team in subsets(ROSTER):
        for budget in range(5):
            ok = set(PEOPLE) <= team and bool(set(GUIDES) & team) and budget >= 2
            check(visit(team, budget) is not None, ok)
    yes = ("Ari", "yes", frozenset())
    admitted = ("Ari", "yes", frozenset({("Ari", "yes")}))
    declined = ("Ari", "no", frozenset({("Ari", "no")}))
    quiet = ("Ari", "silent", frozenset())
    check(visit(frozenset(ROSTER), 0, frozenset({yes})), None)
    check(visit(frozenset(ROSTER), 0, frozenset({admitted})), ("visit", "Ari"))
    check(visit(frozenset(ROSTER), 0, frozenset({declined})), ("respect decline", "Ari"))
    check(visit(frozenset(ROSTER), 4, frozenset({quiet})), None)
    for i, j in product(range(13), range(12)):
        a, d = Q(i, 12), Q(j, 12)
        check(grim_credible(a, d), 3*a <= 1 <= 3*a + d*(3-a))
    check(helping_panel(), {"pleasure": (1, 1, 1), "recipient": (1, 1, 2), "exchange": (0, 1, 0)})
    check([truth_table(n) for n in range(2, 6)], [3, 8, 16, 32])
    return True


if __name__ == "__main__":
    verify()
    for case, score in rooms().items():
        print(f"{case}: {score}/9 exact")
    print("Successful visit program:", visit(frozenset(ROSTER), 2))
    print("Without Bea:", visit(frozenset(ROSTER) - {"Bea"}, 4))
    print("Benefit 3, cost 1, discount 1/2:")
    for weight in (Q(0), Q(1, 4), Q(1, 2)):
        print(f"  other weight={weight}: grim={grim_credible(weight, Q(1, 2))}, "
              f"strictly prefers helping in final round={3*weight > 1}")
    print("Reservation prices (benefit, repayment) = (1,0), (1,1), (2,0):", helping_panel())
