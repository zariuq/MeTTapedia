"""An import experiment: when may a reviewer forget occurrence names?"""

from collections import Counter
from itertools import product


def run(modes, ids, visible):
    """Enumerate choices, including repeated results, for a two-article review."""
    bag = Counter()
    for i in ids:
        for x in range(2):
            for y in ([x] if modes[i] == "Share" else range(2)):
                bag[(x, y) if visible else (0, 0)] += 1
    return tuple(sorted(bag.items()))


def powerset(xs):
    items = tuple(xs)
    for bits in product([False, True], repeat=len(items)):
        yield frozenset(i for i, keep in zip(items, bits) if keep)


def renewals(shares, fresh, answers):
    """The empty range is inconsistent. A longer range is ambiguous."""
    if any(type(n) is not int or n < 0 for n in (shares, fresh, answers)):
        raise ValueError("use nonnegative integer counts")
    lo = max(0, (answers + 3 - 2*shares) // 4)
    hi = min(fresh, answers // 4)
    return range(lo, hi+1) if answers % 2 == 0 else range(0)


class Ledger:
    """Snapshot of fixed import groups. Identical policies can have distinct ids."""

    def __init__(self, modes, batches, can_distinguish):
        # Permissions and membership must come from the same snapshot.
        batches = {name: frozenset(ids) for name, ids in batches.items()}
        self.batches = frozenset(batches)
        self.visible = can_distinguish
        self.roles = {}
        for i, mode in enumerate(modes):
            if mode not in ("Share", "Fresh"):
                raise ValueError(f"unknown policy {mode}")
            pattern = frozenset(a for a, contents in batches.items() if i in contents)
            self.roles[i] = pattern, mode
        for contents in batches.values():
            if not set(contents) <= self.roles.keys():
                raise ValueError("undeclared occurrence")
        self.capacity = {}
        for pattern, mode in self.roles.values():
            self.capacity.setdefault(pattern, Counter())[mode] += 1
        self.full = self.encode(self.roles)

    def encode(self, ids):
        groups = {}
        for i in set(ids):
            pattern, mode = self.roles[i]
            rows, cost = groups.get(pattern, (0, 0))
            rows += 2 if mode == "Share" else 4
            if self.visible:
                cost += 2 if mode == "Share" else 6
            groups[pattern] = rows, cost
        return groups

    def apply(self, summary, name):
        if name not in self.batches:
            raise ValueError("this import needs a new grouping")
        return {**summary, **{key: value for key, value in self.full.items() if name in key}}

    def restore(self, summary):
        """Recover one revoked record when its compatible tallies are unique."""
        if self.visible:
            raise ValueError("use a revoked summary")
        if not summary.keys() <= self.full.keys():
            raise ValueError("unrecognized import class")
        result = {}
        ambiguous = False
        for pattern, (answers, cost) in summary.items():
            capacity = self.capacity[pattern]
            options = renewals(capacity["Share"], capacity["Fresh"], answers)
            if answers == 0 or cost != 0 or not options:
                raise ValueError("impossible answer total")
            ambiguous |= options.start + 1 != options.stop
            result[pattern] = answers, answers + 2*options.start
        return None if ambiguous else result

    def always_restorable(self):
        return all(c["Share"] < 2 or not c["Fresh"] for c in self.capacity.values())

    def report(self, summary, visible):
        if visible and not self.visible:
            raise ValueError("reopen the ledger before restoring this authority")
        answers = sum(a for a, _ in summary.values())
        if not answers:
            return ()
        if not visible:
            return (((0, 0), answers),)
        receipts = sum(r for _, r in summary.values())
        fresh = (receipts - answers) // 2
        share = (answers - 4 * fresh) // 2
        return tuple(((a, b), n) for a, b in product(range(2), repeat=2)
                     if (n := fresh + (share if a == b else 0)))


def compare(modes, batches, can_distinguish):
    ledger = Ledger(modes, batches, can_distinguish)
    by_code, by_future = {}, {}
    trials = 0
    for ids in powerset(range(len(modes))):
        summary = ledger.encode(ids)
        key = frozenset(summary.items())
        future = []
        # Union is commutative and idempotent, so subsets cover all histories.
        for commands in powerset(batches):
            merged = ids.union(*(batches[name] for name in commands))
            after = summary
            for name in sorted(commands):
                after = ledger.apply(after, name)
                assert ledger.apply(after, name) == after
            assert after == ledger.encode(merged)
            for visible in ([False, True] if can_distinguish else [False]):
                direct = run(modes, merged, visible)
                assert ledger.report(after, visible) == direct
                future.append(direct)
                trials += 1
        future = tuple(future)
        assert by_code.setdefault(key, future) == future
        assert by_future.setdefault(future, key) == key
    return len(by_code), trials


def check_upgrade(modes, batches):
    old, new = Ledger(modes, batches, False), Ledger(modes, batches, True)
    options = {}
    for ids in powerset(range(len(modes))):
        key = frozenset(old.encode(ids).items())
        options.setdefault(key, set()).add(frozenset(new.encode(ids).items()))
    assert old.always_restorable() == all(len(values) == 1 for values in options.values())
    for key, values in options.items():
        recovered = old.restore(dict(key))
        if len(values) == 1:
            assert frozenset(recovered.items()) in values
        else:
            assert recovered is None
    return len(options)


def verify():
    modes = ["Share", "Share", "Fresh"]
    whole = {"all": {0, 1, 2}}
    collapsed = Ledger(modes, whole, False)
    whole["first"] = {0}
    whole["all"].clear()
    assert collapsed.apply({}, "all") == collapsed.encode([0, 1, 2])
    assert collapsed.encode([0, 1]) == collapsed.encode([2])
    assert run(modes, {0, 1}, True) != run(modes, {2}, True)
    for probe in (lambda: collapsed.report(collapsed.encode([2]), True),
                  lambda: collapsed.apply({}, "first")):
        try:
            probe()
        except ValueError:
            pass
        else:
            raise AssertionError("an unsupported upgrade was accepted")
    for s, r in product(range(8), repeat=2):
        for a in range(2*s + 4*r + 3):
            assert list(renewals(s, r, a)) == [
                j for j in range(r+1) if any(2*i+4*j == a for i in range(s+1))]
    trials = 0
    for roles in product(("Share", "Fresh"), repeat=3):
        for a, b in product(powerset(range(3)), repeat=2):
            check_upgrade(roles, {"a": a, "b": b})
            for flag in (False, True):
                _, n = compare(roles, {"a": a, "b": b}, flag)
                trials += n
    return trials


if __name__ == "__main__":
    print(f"{verify()} direct comparisons passed")
    for a in (4, 7, 8):
        print(f"{a} answers → possible Fresh counts:", list(renewals(2, 1, a)))
    choices = ["Share", "Share", "Fresh"]
    for imports in ({"all": {0, 1, 2}}, {"first": {0}}, {"first": {0}, "second": {1}}):
        print(imports, "states (revoked only, restorable):",
              [compare(choices, imports, flag)[0] for flag in (False, True)])
