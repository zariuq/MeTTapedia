"""An experimenter over small probabilistic automata. All probabilities are exact."""
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction as Q

# A row contains physical occurrences, sampled uniformly in this example.
TABLE = {
    "early": {"start": (("0", "zero"), ("1", "one")),
              "zero": (("0", "zero"),), "one": (("1", "one"),)},
    "late": {"start": (("0", "start"), ("1", "start"))},
}


def outcomes(table, steps, state="start"):
    if not steps:
        return Counter({"": Q(1)})
    row = table[state]
    if not row:
        raise ValueError("incomplete probability row")
    out = Counter()
    for bit, child in row:
        for rest, p in outcomes(table, steps - 1, child).items():
            out[bit + rest] += p / len(row)
    return out


def select(models, budget):
    """Shortest separating sequence for a menu of repeated probes."""
    for k in range(1, budget + 1):
        laws = [outcomes(table, k) for table in models.values()]
        if any(other != laws[0] for other in laws[1:]):
            return k
    return None  # not a proof of equality beyond the budget


def posterior(prior, likelihood):
    raw = {key: mass * likelihood[key] for key, mass in prior.items()}
    norm = sum(raw.values())
    if not norm:
        return None  # record an anomaly, not a posterior of zeros
    return {key: mass / norm for key, mass in raw.items()}


def update(models, prior, observation):
    return posterior(prior, {key: outcomes(table, len(observation))[observation]
                             for key, table in models.items()})


def lcp(x, y, k):
    """Observe two k-bit tapes from the high end."""
    return k - (x ^ y).bit_length()


def raw_pairs(k, d):
    """One shared prefix, then two fresh suffixes. No repeated prefix charge."""
    shared = min(k, d)
    tail = k - shared
    for p in range(1 << shared):
        base = p << tail
        for a in range(1 << tail):
            for b in range(1 << tail):
                yield base + a, base + b


def histogram(k, d):
    """Multiplicity in each orbit. Index k means agreement through the cut."""
    return [0 if i < d else 1 << (2*k - i - 1) for i in range(k)] + [1 << k]


def survival(k, d):
    return Q(1, 1 << max(0, k-d))


def recover(s):
    """Return masses at 0,...,k-1, and >= k from exact agreement probabilities."""
    tails = [Q(1)] + [2*b - a for a, b in zip(s, s[1:])] + [Q(0)]
    if not s or s[0] != 1 or any(a < b for a,b in zip(tails, tails[1:])):
        raise ValueError("inconsistent with fair independent tails")
    return [a-b for a,b in zip(tails, tails[1:])]


@dataclass(frozen=True)
class Evidence:
    """One fixed depth over multiple independent trials with the same horizon."""
    k: int
    count: int
    limit: int

    @classmethod
    def empty(cls, k):
        return cls(k, 0, k)

    def observe(self, x, y):
        if not (0 <= x < (1 << self.k) and 0 <= y < (1 << self.k)):
            raise ValueError("tape outside the horizon")
        return Evidence(self.k, self.count + 1, min(self.limit, lcp(x, y, self.k)))

    def likelihood(self, d):
        if not 0 <= d <= self.k:
            raise ValueError("use the final bin for later commitments")
        return Q(1, 1 << ((2*self.k - d)*self.count)) if d <= self.limit else Q(0)


def main():
    prior = {key: Q(1,2) for key in TABLE}
    depth = select(TABLE, 2)
    print("One probe:", {h: dict(outcomes(t,1)) for h,t in TABLE.items()})
    print("Shortest distinguishing test:", depth, "probes")
    for record in ("11","10","20"):
        result = update(TABLE, prior, record)
        print(record, "->", "anomaly" if result is None else
              ", ".join(f"{h}: {p}" for h,p in result.items()))
    mixture = [Q(1,4), Q(0), Q(1,2), Q(0), Q(1,4)]
    s = [sum(w * survival(i,d) for d,w in enumerate(mixture)) for i in range(5)]
    print("Agreement by depth:", *s)
    print("Recovered masses at 0,1,2,3,>=4:", *recover(s))
    ledger = Evidence.empty(4).observe(0b0000,0b0001).observe(0b1111,0b1100)
    print("Fixed-depth trials:", ledger)
    print("Likelihood by depth:", *(ledger.likelihood(i) for i in range(5)))


if __name__ == "__main__":
    main()
