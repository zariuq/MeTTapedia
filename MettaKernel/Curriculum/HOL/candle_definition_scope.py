"""Compare the original HOLR definitions to the protected Candle declaration history.

Ordinary tuple interning compares complete tagged nodes and child references. A
fresh tail constant expands only at its exact definition type. Original HOL
constants remain distinct even when two of their bodies happen to coincide.
"""

import mmap
import re
from array import array

from hol_sequent_identity import _term, read_sexpr


class Syntax:
    def __init__(self):
        self.ids = {}
        self.nodes = []

    def node(self, key):
        address = self.ids.get(key)
        if address is None:
            address = len(self.nodes)
            self.nodes.append(key)
            self.ids[key] = address
        return address

    def definition(self, eq):
        tag, fn, rhs = self.nodes[eq]
        head, op, lhs = self.nodes[fn]
        var = self.nodes[lhs]
        if (
            tag != "Comb"
            or head != "Comb"
            or self.nodes[op][:2] != ("Const", "=")
            or var[0] != "Var"
        ):
            raise ValueError("definition is not an equation with a variable on the left")
        return var[1], var[2], rhs

    def from_candle(self, root, helpers):
        todo = [(root, False)]
        result = []
        while todo:
            term, ready = todo.pop()
            tag, *args = term
            if tag in ("Tyvar", "Tyapp", "Const", "Var"):
                name, *children = args
                if tag == "Tyvar" and children or tag in ("Const", "Var") and len(children) != 1:
                    raise ValueError("wrong constructor arity")
                labels = (tag, name)
            elif tag in ("Comb", "Abs") and len(args) == 2:
                labels, children = (tag,), args
            else:
                raise ValueError("unknown protected constructor")
            if children and not ready:
                todo.append((term, True))
                todo.extend((c, False) for c in reversed(children))
                continue
            n = len(children)
            kids = tuple(result[-n:]) if n else ()
            if n:
                del result[-n:]
            if tag == "Const" and name in helpers:
                ty, rhs = helpers[name]
                if kids != (ty,):
                    raise ValueError("list-tail helper used at a different type")
                result.append(rhs)
            else:
                result.append(self.node(labels + kids))
        [out] = result
        return out


# Operand widths in the strict HOLR v1 stream. * and % precede a counted
# sequence of single addresses and pairs, respectively.
LAYOUT = {
    2: "u",
    3: "u*",
    4: "uu",
    5: "uu",
    6: "uu",
    7: "uu",
    16: "u",
    17: "uu",
    18: "uu",
    19: "uu",
    20: "u",
    21: "u",
    22: "uu",
    23: "uu",
    24: "%u",
    25: "%u",
    32: "uu",
    33: "uu",
    34: "u",
    35: "u",
    36: "uuuu",
    37: "u",
    48: "u*u",
    49: "uu",
    50: "u",
    51: "",
    52: "u*",
    53: "u*u",
    64: "u",
    65: "u",
    66: "u",
}


def source_declarations(path, syntax):
    names, types, terms = [], array("I"), array("I")
    declarations = []
    with path.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        if data[:8] != b"HOLRPLY1" or data[40:42] != b"\x01\x00" or data[43] != 0:
            raise ValueError("expected a validated strict HOLR v1 history")
        p = 44

        def nat():
            nonlocal p
            v = 0
            for shift in range(0, 63, 7):
                b = data[p]
                p += 1
                v |= (b & 127) << shift
                if b < 128:
                    if (shift and not b) or v >= 1 << 62:
                        raise ValueError("invalid integer in declaration history")
                    return v
            raise ValueError("invalid integer in declaration history")

        count = 0
        while p < len(data):
            op = data[p]
            p += 1
            if op == 127:
                if nat() != count or p + 8 != len(data):
                    raise ValueError("wrong END in declaration history")
                return declarations
            count += 1
            if op == 1:
                size = nat()
                names.append(data[p : p + size].decode("latin1"))
                p += size
                continue
            fields = []
            for slot in LAYOUT[op]:
                if slot == "u":
                    fields.append(nat())
                else:
                    width = 2 if slot == "%" else 1
                    length = nat() * width
                    if op == 3:
                        fields.extend(nat() for _ in range(length))
                    else:
                        for _ in range(length):
                            nat()
            if op == 2:
                types.append(syntax.node(("Tyvar", names[fields[0]])))
            elif op == 3:
                types.append(
                    syntax.node(("Tyapp", names[fields[0]], *(types[i] for i in fields[1:])))
                )
            elif op in (4, 5):
                terms.append(
                    syntax.node(("Var" if op == 4 else "Const", names[fields[0]], types[fields[1]]))
                )
            elif op in (6, 7):
                terms.append(
                    syntax.node(("Comb" if op == 6 else "Abs", terms[fields[0]], terms[fields[1]]))
                )
            elif op == 35:
                declarations.append(("const", *syntax.definition(terms[fields[0]])))
            elif op == 36:
                declarations.append(("type", *(names[i] for i in fields[:3])))
    raise ValueError("declaration history missing END")


def checked_type_predicates(text):
    predicates = {}
    for line in text.splitlines():
        if line.startswith("(type-definition "):
            _, name, abstraction, representation, predicate = read_sexpr(line)
            if name in predicates:
                raise ValueError("duplicate native type definition")
            predicates[name] = (abstraction, representation, _term(predicate, True))
    return predicates


def check_scope(path, event, prefix, issued, predicates, encode_native):
    syntax = Syntax()
    expected = source_declarations(path, syntax)
    helpers = {}
    actual = []
    type_names = set()
    with event.open("rb") as f, mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data:
        starts = [
            m.start() for m in re.finditer(rb"^\((?:ConstSpec|TypeDefn)\b", data, re.MULTILINE)
        ]
        for start in reversed(starts):
            stop = data.find(b"\n\n", start)
            block = data[start : stop if stop >= 0 else len(data)]
            decl = read_sexpr(block.decode("latin1").strip())
            if decl[0] == "TypeDefn":
                _, name, predicate, abstraction, representation = decl
                if predicates.get(name) != (
                    abstraction,
                    representation,
                    _term(encode_native(predicate), True),
                ):
                    raise ValueError("receiving type-definition predicate differs for " + name)
                type_names.add(name)
                actual.append(("type", name, abstraction, representation))
                continue
            _, bindings, claim = decl
            [(name, body)] = bindings
            var, ty, rhs = syntax.definition(syntax.from_candle(claim, helpers))
            if var != name or syntax.from_candle(body, helpers) != rhs:
                raise ValueError("ConstSpec binding disagrees with its defining equation")
            if name.startswith(prefix):
                if name != prefix + str(len(helpers)):
                    raise ValueError("forward or duplicate list-tail definition")
                helpers[name] = (ty, rhs)
            else:
                actual.append(("const", name, ty, rhs))
    if type_names != set(predicates):
        raise ValueError("receiving type-definition inventory differs from the native checker")
    if actual != expected or len(helpers) != issued:
        index = next((i for i, (a, b) in enumerate(zip(expected, actual)) if a != b), None)
        raise ValueError(
            f"protected declaration history differs from HOLR after erasure at {index}"
        )
    return len(actual)
