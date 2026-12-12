"""Replay a native Transform proof DAG in the stock Micromath kernel.

Each operator is a binary operation. An issued slot has the meaning
out = f(x,y), pointwise in its two formal arguments. No axiom insertion
is exposed. Only opaque symbols, conservative definitions and rules are used.
"""

import ctypes
from functools import cache
import subprocess
import tempfile
from pathlib import Path


class Body(ctypes.Structure):
    _fields_ = [(k, ctypes.c_uint64) for k in ("out", "f", "x", "y")]


class Receiver:
    def __init__(self, source, facts, stock, work):
        library = Path(tempfile.mkdtemp(dir=work)) / "micromath.so"
        subprocess.run(
            ["cc", "-std=gnu11", "-O2", "-shared", "-fPIC", stock / "kernel.c", "-o", library],
            check=True,
        )
        self.api = ctypes.CDLL(str(library))
        word = ctypes.c_uint64
        for n, result, arity in [
            ("init", ctypes.c_bool, 0),
            ("get_thm", ctypes.POINTER(Body), 1),
            ("new_node_opaque", word, 0),
            ("new_node_def", word, 4),
            ("rule_refl", ctypes.c_bool, 2),
            ("rule_proj1", ctypes.c_bool, 3),
            ("rule_proj2", ctypes.c_bool, 3),
            ("rule_substitute1", ctypes.c_bool, 5),
            ("rule_substitute2", ctypes.c_bool, 5),
        ]:
            fn = getattr(self.api, n)
            fn.argtypes, fn.restype = [word] * arity, result
        if not self.api.init():
            raise RuntimeError("stock Micromath initialization failed")
        self.source = source
        self.symbols = {"first": 0, "second": 1}
        self.instructions = []
        self.evals, self.goals, self.alignments = {}, {}, {}
        # Entries cache slot numbers allocated in this receiver alone.
        for method in ("issue", "compose", "symbol", "call", "alignment", "proof"):
            setattr(self, method, cache(getattr(self, method)))
        for n in source.opaque:
            self.symbols[n] = self.api.new_node_opaque()
            if self.symbols[n] < 2:
                raise RuntimeError("fresh opaque allocation failed")
        for atom in facts:
            if atom[0] == "returns":
                _, f, x, y, value, reason = atom
                self.add_unique(self.evals, (f, x, y), (value, reason))
            elif atom[0] == "aligned":
                _, a, b, evidence = atom
                self.add_unique(self.alignments, (a, b), evidence)
            elif atom[0] == "proved":
                _, p, left, r, reason = atom
                self.add_unique(self.goals, p, (left, r, reason))

    @staticmethod
    def add_unique(table, key, result):
        if key in table and table[key] != result:
            raise ValueError(f"ambiguous native receipt for {key}")
        table[key] = result

    def read(self, slot):
        t = self.api.get_thm(slot).contents
        return t.out, t.f, t.x, t.y

    def issue(self, name, *args):
        dest = len(self.instructions) + 1
        if not getattr(self.api, "rule_" + name)(*args, dest):
            raise ValueError(f"Micromath refused {name}{args}")
        self.instructions.append((name, args, dest))
        return dest

    def compose(self, f, x, y):
        if (x, y) == (0, 1):
            return f, self.issue("refl", f)
        dest = len(self.instructions) + 1
        out = self.api.new_node_def(f, x, y, dest)
        if not out or self.read(dest) != (out, f, x, y):
            raise ValueError("Micromath refused a composition definition")
        self.instructions.append(("define", (f, x, y), dest))
        return out, dest

    def symbol(self, expr):
        if isinstance(expr, str):
            if expr in self.symbols:
                return self.symbols[expr]
            return self.symbol(self.source.definitions[expr])
        tag, f, x, y = expr
        if tag not in ("compose", "app"):
            raise ValueError(f"unknown binary expression {tag}")
        return self.compose(self.symbol(f), self.symbol(x), self.symbol(y))[0]

    def call(self, f, x, y):
        value, reason = self.evals[f, x, y]
        a, b = self.symbol(x), self.symbol(y)
        if reason in ("proj1", "proj2"):
            proof = self.issue(reason, a, b)
        elif reason == "opaque":
            if f not in self.source.opaque:
                raise ValueError("unexpected opaque operation")
            _, proof = self.compose(self.symbol(f), a, b)
        elif reason[0] == "unfold":
            if self.source.definitions[f] != reason[1]:
                raise ValueError("definition does not belong to this signature")
            proof = self.call(reason[1], x, y)
        elif reason[0] == "apply":
            tag, h, left, r = f
            if tag != "compose":
                raise ValueError("unexpected composition")
            u, v = reason[1:]
            _, definition = self.compose(self.symbol(h), self.symbol(left), self.symbol(r))
            proof = self.issue(
                "substitute2",
                definition,
                self.call(left, x, y),
                self.call(r, x, y),
                self.call(h, u, v),
            )
        else:
            raise ValueError(f"unknown proof of application {reason!r}")
        if self.read(proof) != (self.symbol(value), self.symbol(f), a, b):
            raise ValueError(f"application root mismatch: {f, x, y}")
        return proof

    def reverse(self, eq):
        right = self.read(eq)[1]
        return self.issue(
            "substitute2",
            eq,
            self.issue("proj1", 0, 1),
            self.issue("proj2", 0, 1),
            self.issue("refl", right),
        )

    def chain(self, left, right):
        return self.issue(
            "substitute1", right, self.issue("proj1", 0, 1), self.issue("proj2", 0, 1), left
        )

    def alignment(self, left, r):
        evidence = self.alignments[left, r]
        if evidence == "identical" and left == r:
            return self.issue("refl", self.symbol(left))
        if not isinstance(evidence, tuple) or evidence[0] != "common":
            raise ValueError(f"invalid endpoint alignment {evidence!r}")
        if any(self.evals[f, "first", "second"][0] != evidence[1] for f in (left, r)):
            raise ValueError("conversion endpoints have different normal forms")
        return self.chain(
            self.reverse(self.call(left, "first", "second")), self.call(r, "first", "second")
        )

    def extend(self, slot, a, b):
        # Literal identity at an edge of a chain needs no extra instructions.
        return slot if a == b else self.chain(slot, self.alignment(a, b))

    def proof(self, n):
        left, r, reason = self.goals[n]
        expected_l, expected_r, authored = self.source.claims[n]
        if (left, r, reason) != (expected_l, expected_r, authored):
            raise ValueError(f"wrong submitted sequent or witness for {n}")
        if reason == "refl":
            slot = self.alignment(left, r)
        else:
            q = reason[1]
            a, b, _ = self.goals[q]
            slot = self.proof(q)
            if reason[0] == "symm":
                slot = self.reverse(slot)
                a, b = b, a
            else:
                s = reason[2]
                c, d, _ = self.goals[s]
                slot = self.chain(self.extend(slot, b, c), self.proof(s))
                b = d
            if left != a:
                slot = self.chain(self.alignment(left, a), slot)
            slot = self.extend(slot, b, r)
        if self.read(slot) != (self.symbol(expected_l), self.symbol(expected_r), 0, 1):
            raise ValueError(f"Micromath root mismatch for {n}")
        return slot
