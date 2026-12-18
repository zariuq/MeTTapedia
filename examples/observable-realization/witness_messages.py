"""Synthesize short messages for finite, revisable witness requests.

A world permits a set of witnesses. The public view can identify a group
of worlds. Later information may restrict a group to any nonempty subset.
A menu is justified there if every remaining world accepts some member.
The extra message must make one common member selectable after any such
restriction. Transmission cost is measured separately from encoding work.
"""

import argparse
from collections import deque
from itertools import combinations, product
import json


def matching(nodes):
    """Match strict subset to strict superset. Return both directions."""
    edges = {a: [b for b in nodes if a < b] for a in nodes}
    succ, prev = {}, {}
    for start in nodes:
        queue, via = deque([start]), {}
        while queue:
            a = queue.popleft()
            for b in edges[a]:
                if b in via:
                    continue
                via[b] = a
                if b in prev:
                    queue.append(prev[b])
                    continue
                # Reverse the augmenting path ending at the free right vertex b.
                while True:
                    a = via[b]
                    old = succ.get(a)
                    succ[a], prev[b] = b, a
                    if old is None:
                        break
                    b = old
                queue.clear()
                break
    return edges, succ, prev


def partition(rows):
    """A chain label for each profile and an antichain certifying optimality."""
    nodes = tuple(dict.fromkeys(rows))
    edges, succ, prev = matching(nodes)
    label = {}
    starts = [a for a in nodes if a not in prev]
    for i, a in enumerate(starts):
        while a is not None:
            label[a] = i
            a = succ.get(a)

    # Alternating paths from every unmatched left vertex. The complement
    # of the resulting minimum vertex cover gives a maximum antichain.
    left = {a for a in nodes if a not in succ}
    queue, right = deque(left), set()
    while queue:
        a = queue.popleft()
        for b in edges[a]:
            if b in right or b == succ.get(a):
                continue
            right.add(b)
            if prev[b] not in left:
                left.add(prev[b])
                queue.append(prev[b])
    witness = tuple(a for a in nodes if a in left and a not in right)
    if (len(witness) != len(starts) or len(label) != len(nodes)
            or any(a <= b or b <= a for a, b in combinations(witness, 2))
            or any(label[a] == label[b] and not (a <= b or b <= a)
                   for a, b in combinations(nodes, 2))):
        raise AssertionError("invalid chain or antichain certificate")
    return label, witness


def encode(worlds):
    """Reuse the same message alphabet in different public views."""
    groups = {}
    for i, (view, _) in enumerate(worlds):
        groups.setdefault(view, []).append(i)
    if not groups:
        raise ValueError("the catalogue must be inhabited")
    messages = [None] * len(worlds)
    lower_bound = ()
    for ids in groups.values():
        representative = {worlds[i][1]: i for i in ids}
        label, witness = partition(representative)
        for i in ids:
            messages[i] = label[worlds[i][1]]
        if len(witness) > len(lower_bound):
            lower_bound = tuple(representative[w] for w in witness)
    return tuple(messages), lower_bound


def verdict(rows, menu):
    """Reject impossible contexts and uncovered offers before choosing."""
    if not rows:
        return "inconsistent", None
    if any(not (menu & row) for row in rows):
        return "uncovered", None
    common = menu.intersection(*rows)
    if not common:
        return "disjunction only", None
    return "witness", min(common)


def subsets(items):
    for n in range(len(items) + 1):
        for part in combinations(items, n):
            yield frozenset(part)


def verify():
    """Compare with the literal definition, not an order-width test."""
    menus = tuple(subsets(range(3)))
    worlds = tuple(range(3))
    parts = tuple(s for s in subsets(worlds) if s)
    public = ((0, 0, 0), (0, 0, 1), (0, 1, 0), (0, 1, 1), (0, 1, 2))
    cases = 0
    for rows in product(menus, repeat=3):
        # Bad subcontexts are computed without the chain criterion.
        bad = []
        for part in parts:
            selected = [rows[i] for i in part]
            if any(verdict(selected, s)[0] == "disjunction only" for s in menus):
                bad.append(part)
        for view in public:
            def works(message):
                return all(len({(view[i], message[i]) for i in part}) > 1 for part in bad)

            catalogue = tuple(zip(view, rows))
            labels, witness = encode(catalogue)
            for menu in menus:
                for v, _, choices in announced(catalogue, labels, menu):
                    for i in worlds:
                        if view[i] == v and rows[i] & menu:
                            if choices[labels[i]] not in rows[i] & menu:
                                raise AssertionError((rows, view, menu, i, choices))
            minimum = min(len(set(c)) for c in product(range(3), repeat=3) if works(c))
            if minimum != len(witness) or max(labels) + 1 != minimum or not works(labels):
                raise AssertionError((rows, view, labels, witness, minimum))
            cases += 1
    # Here a first-fit assignment in input order can use three chains
    # even though a matching finds two.
    labels, lower = partition(map(frozenset, [[0], [1], [0, 1], [0, 2]]))
    if len(lower) != 2 or len(set(labels.values())) != 2:
        raise AssertionError("failed to reassign an earlier match")
    return cases


def announced(worlds, labels, offer):
    """Condition on trustworthy news that at least one offered reply works."""
    for view in dict.fromkeys(v for v, _ in worlds):
        kept = [(label, row) for label, (v, row) in zip(labels, worlds)
                if v == view and row & offer]
        before = verdict([row for _, row in kept], offer)
        choices = {}
        for msg in dict.fromkeys(label for label, _ in kept):
            status, reply = verdict([row for label, row in kept if label == msg], offer)
            if status != "witness":
                raise AssertionError((view, msg, status))
            choices[msg] = reply
        yield view, before, choices


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--worlds", default='[[0,[0]],[0,[0,1]],[0,[0,2]]]',
                        help="JSON rows [public view, list of accepted integer replies]")
    parser.add_argument("--offer", help="JSON list; learn that some listed reply works")
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    try:
        table = json.loads(args.worlds)
        if not isinstance(table, list):
            raise ValueError("expected a list of worlds")
        worlds = []
        for view, replies in table:
            if (type(view) is not int or not isinstance(replies, list)
                    or any(type(a) is not int for a in replies)):
                raise ValueError("expected [integer, [integers]]")
            worlds.append((view, frozenset(replies)))
        message, lower = encode(worlds)
        if args.offer is not None:
            offer = json.loads(args.offer)
            if not isinstance(offer, list) or not all(type(a) is int for a in offer):
                raise ValueError("the offer must be a list of integers")
    except (ValueError, TypeError) as error:
        parser.error(str(error))
    print("extra messages by world:", message)
    print("mutually incompatible worlds (zero-based):", lower)
    print("minimum labels:", len(lower), "fixed bits:", (len(lower) - 1).bit_length())
    if args.offer is not None:
        for view, before, choices in announced(worlds, message, frozenset(offer)):
            print("view:", view, "before message:", before, "reply by message:", choices)
    if args.check:
        print(verify(), "comparisons with exhaustive selection passed")


if __name__ == "__main__":
    main()
