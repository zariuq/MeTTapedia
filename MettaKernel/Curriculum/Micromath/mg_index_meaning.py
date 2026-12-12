"""Finite source semantics for concrete structural index certificates."""
from check_micromath_x86_decision import CNF, require


class Meaning:
    def __init__(self, width):
        self.cnf = CNF()
        self.width = width
        self.true = self.cnf.fresh()
        self.cnf.clauses.append([self.true])
        self.colors = {}
        self.words = {}
        self.equal_gates = {}
        self.and_gates = {}

    def same(self, a, b):
        key = tuple(sorted((a, b)))
        if key not in self.equal_gates:
            v = self.cnf.fresh()
            self.cnf.clauses.extend(([-v, -a, b], [-v, a, -b], [v, -a, -b], [v, a, b]))
            self.equal_gates[key] = v
        return self.equal_gates[key]

    def both(self, xs):
        key = tuple(sorted(set(xs)))
        if not key:
            return self.true
        if len(key) == 1:
            return key[0]
        if key not in self.and_gates:
            self.and_gates[key] = self.cnf.all(key)
        return self.and_gates[key]

    def any(self, xs):
        return -self.both(-x for x in xs)

    def equate(self, a, b):
        self.cnf.clauses.extend(([-a, b], [a, -b]))

    def increment(self, xs):
        carry = self.true
        out = []
        for x in xs:
            out.append(-self.same(x, carry))
            carry = self.both((x, carry))
        return out, carry

    def word(self, n):
        """Constrain result bits from the source constructor, LSB first."""
        if n in self.words:
            return self.words[n]
        bits = [self.cnf.fresh() for _ in range(self.width)]
        self.words[n] = bits
        if n == ("Z",):
            self.cnf.clauses.extend([-b] for b in bits)
            return bits
        require(len(n) == 2 and n[0] in ("O", "E"), "non-numeral in source meaning")
        child = self.word(n[1])
        if n[0] == "O":  # 2*x+1
            self.cnf.clauses.append([bits[0]])
        else:             # 2*(x+1)
            child, _ = self.increment(child)
            self.cnf.clauses.append([-bits[0]])
        for i in range(1, self.width):
            self.equate(bits[i], child[i-1])
        return bits

    def less(self, a, b):
        lt, eq = -self.true, self.true
        for x, y in reversed(list(zip(a, b))):
            lt = self.any((lt, self.both((eq, -x, y))))
            eq = self.both((eq, self.same(x, y)))
        return lt

    def color(self, t):
        if t not in self.colors:
            self.colors[t] = self.cnf.fresh()
        return self.colors[t]

    def holds(self, fact):
        label = fact[0]
        if label == "Succ":
            inc, overflow = self.increment(self.word(fact[1]))
            return self.both([-overflow, *(self.same(a, b) for a, b in zip(inc, self.word(fact[2])))])
        if label == "LT":
            return self.less(self.word(fact[1]), self.word(fact[2]))
        require(label in ("TmsNth", "TpsNth"), "unknown source index judgment")
        ctor = "Hyp" if label == "TmsNth" else "Tp"
        cell, index, result = fact[1:]
        bits = self.word(index)
        choices, selected = [], []
        while cell[0] == ctor+"Cons":
            i = len(choices)
            require(i < 1 << self.width and len(cell) == 3, "list index exceeds chosen bit width")
            pick = self.both(bit if i & (1 << j) else -bit for j, bit in enumerate(bits))
            choices.append(pick)
            selected.append(self.both((pick, self.color(cell[1]))))
            cell = cell[2]
        require(cell == (ctor+"Nil",), "improper source list")
        return self.both((self.any(choices), self.same(self.any(selected), self.color(result))))


def frozen(t):
    return tuple(frozen(v) for v in t) if isinstance(t, list) else t


def structural_meaning(facts, goals):
    """Test a conjunction universally in the free Boolean coloring of payloads."""
    def bound(t):
        if not isinstance(t, tuple):
            return 0
        # Every n-digit numeral has value at most 2^(n+1)-2.
        if t[0] in ("O", "E"):
            return 1 + bound(t[1])
        return max((bound(x) for x in t[1:]), default=0)

    facts = list(map(frozen, facts))
    result, index_fact = map(frozen, goals)
    if result[0] == "WF":
        require(index_fact == ("LT", result[2][1], result[1]) and result[2][0] == "TV",
                "WF_VAR and LT obligations differ")
    else:
        require(result[0] == "Thm" and result[1][0] == "Ctx" and index_fact[0] == "TmsNth" and
                result[1][3] == index_fact[1] and result[2] == index_fact[3],
                "HYP and TmsNth obligations differ")
    inputs = facts+[index_fact]
    # Two spare bits cover every increment in this finite circuit, even at
    # the maximum value of a numeral of the captured depth.
    circuit = Meaning(max(2, 2+max(map(bound, inputs))))
    meanings = [circuit.holds(f) for f in inputs]
    circuit.cnf.clauses.append([-circuit.both(meanings)])
    return circuit.cnf, {
        "width": circuit.width, "row_meanings_and_goal": inputs,
        "color_bits": sorted([[bit, term] for term, bit in circuit.colors.items()]),
        "numeral_bits": sorted([[bits, term] for term, bits in circuit.words.items()]),
    }
