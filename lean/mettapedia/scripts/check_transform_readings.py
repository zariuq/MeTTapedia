#!/usr/bin/env python3
"""Compare checked Lean declaration readings with the ordinary Transform programs.

Use the JSONL stream from CheckModuleSources with MODULE_READINGS and
the corpus directory containing coverage.tsv. Names at free positions,
which variables are shared, operator heads, scoped argument indices,
typed endpoints and ordered premises are observable. The sequence of
rules is significant. The order of alternative readings of a rule is
not significant.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict
import csv
from dataclasses import dataclass
import json
import os
from pathlib import Path
import sys

import transform_declarations as declarations
from transform_tokens import check_language
import transform_telescope as telescope


def tree(value):
    return tuple(map(tree, value)) if isinstance(value, (list, tuple)) else value


text = telescope.label


def sort(expr):
    if isinstance(expr, str):
        return text(expr)
    head, *args = expr
    if head == "Arrow":
        a, b = args
        return "arrow", sort(a), sort(b)
    if not args:
        return text(head)
    return (text(head), *map(sort, args))


def apply(head, args):
    return ("apply", head, *args) if args else head


def use(name, depth, width):
    if width > depth:
        raise ValueError(f"{name} needs {width} slots at depth {depth}")
    return apply(("var", name), tuple(("bound", i) for i in range(depth - width, depth)))


def group(width, body):
    """A binding group keeps its width, also when it binds nothing."""
    for _ in range(width):
        body = "lam", body
    return "bind", width, body


def collection(kind, xs, tail):
    return "items", kind, tuple(xs), tail


@dataclass(frozen=True)
class Clause:
    owner: str
    index: int
    kind: str
    name: str
    source_sort: object
    result_sort: object
    source: tuple
    result: tuple
    premises: tuple
    demands: tuple
    occurrences: tuple
    locals: tuple
    formation: tuple = ()

    def normalized(self):
        slots = {(side, path, x): args for x, side, path, args in self.occurrences}
        if len(slots) != len(self.occurrences):
            raise ValueError(f"repeated occurrence address at {self.name}")
        local = {x: (scope, ty) for x, scope, ty in self.locals}
        # A quantified premise supplies a separate reply for every member.
        # Only names outside it can already be bound by the caller.
        caller = set()

        def value(p, place, path=(), depth=0, members=(), replies=None):
            head, *args = p

            def child(i):
                return value(args[i], place, path + (i,), depth, members, replies)

            if head == "var":
                x, = args
                if x in members:
                    return "member", members.index(x)
                if members and x not in caller:
                    return "local", replies.setdefault(x, len(replies))
                if place == ("right",) and x not in caller and self.kind == "rewrite":
                    return "free", x, local[x][1]
                caller.add(x)
                operands = slots.get((place, path, x))
                if operands is not None:
                    return apply(("var", x), tuple(value(a, (), (), depth, members, replies)
                                                    for a in operands))
                width = len(local[x][0]) if x in local else 0
                return use(x, depth, width)
            if head == "bound":
                return p
            if head == "op":
                children = tuple(value(a, place, path + (i,), depth, members, replies)
                                 for i, a in enumerate(args[1:]))
                return "op", args[0], *children
            if head == "lam":
                return "lam", value(args[1], place, path + (0,), depth + 1, members, replies)
            if head == "block":
                n, _, body = args
                return group(n, value(body, place, path + (0,), depth + n, members, replies))
            if head == "open":
                body = value(args[0], place, path + (0,), depth + 1, members, replies)
                return "apply", ("lam", body), child(1)
            if head == "items":
                kind, xs, rest = args

                def elem(i, item):
                    return value(item, place, path + (i,), depth, members, replies)

                return collection(kind, [elem(i, x) for i, x in enumerate(xs)],
                                  None if rest is None else elem(len(xs), ("var", rest)))
            if head == "apply":
                return ("apply", *(child(i) for i in range(len(args))))
            raise ValueError(f"unhandled term {p}")

        def condition(i, p, d, members=(), member_types=(), depth=0, replies=None):
            if p[0] != d[0]:
                raise ValueError(f"premise {i} is at the wrong port")

            def operand(n, t, level=depth):
                return value(t, ("premise", i, len(members), n), (), level, members, replies)

            if d[0] == "step":
                _, scope, a, b = d
                request = operand(0, p[1], len(scope))
                # Remainder.recursive_call proves the spelling change on
                # a matched prefix, including when a member is open.
                if not i and not members and not self.occurrences:
                    match self.source:
                        case ("op", op, ("items", "Vec", (("var", x),), rest)) if rest and x != rest:
                            if request == ("op", op, ("var", rest)):
                                request = "op", op, collection("Vec", (), ("var", rest))
                return "step", scope, a, b, request, operand(1, p[2], len(scope))
            if d[0] == "relation":
                return "relation", p[1], d[1:], tuple(operand(k, t) for k, t in enumerate(p[2:]))
            if d[0] == "each":
                _, xs, x, body = p
                _, scope, elem, demand = d
                ty = member_types[members.index(xs)] if xs in members else local[xs][1]
                if ty[1] != elem:
                    raise ValueError(f"{xs} has element sort {ty[1]}, expected {elem}")
                container = operand(0, ("var", xs), len(scope))
                return ("each", scope, ty, container,
                        condition(i, body, demand, (x,) + members, (elem,) + member_types, len(scope), {}))
            if d[0] == "fresh":
                _, x, body = p
                name = operand(1, ("var", x)) if x in members or x in local else ("literal", x)
                if body[0] == "var" and body[1] in local and not self.occurrences:
                    depth = max(depth, len(local[body[1]][0]))
                return "fresh", name, operand(0, body, depth)
            raise ValueError(f"unhandled condition {p}")

        lhs = value(self.source, ("left",))
        goals = tuple(condition(i, p, d) for i, (p, d) in
                      enumerate(zip(self.premises, self.demands, strict=True)))
        rhs = value(self.result, ("right",))
        if self.kind == "formation":
            relation, *indices = self.formation
            fields = tuple((x, ty) for x, scope, ty in self.locals if not scope)
            if len(fields) != len(self.locals) or not indices or tuple(indices) != fields[-len(indices):]:
                raise ValueError(f"{self.name} has an invalid index telescope")
            args = tuple(("var", x) for x, _ in indices)
            sorts = self.source_sort, self.result_sort, *(t for _, t in indices)

            def call(a, b):
                return "relation", relation, sorts, (a, b, *args)

            return fields, (*goals, call(lhs, lhs), call(rhs, rhs)), call(lhs, rhs)
        if self.formation:
            raise ValueError(f"{self.name} has an unexpected formation annotation")
        return self.source_sort, self.result_sort, lhs, rhs, goals


def groups(node):
    """Write the binding groups of a typed family term as in a program."""
    if not isinstance(node, tuple):
        return node
    if len(node) == 3 and node[0] == "block":
        return group(node[1], groups(node[2]))
    return tuple(map(groups, node))


def movement(port):
    """Project a typed family port to the corresponding Transform condition."""
    match port:
        case ("call", scope, (), (("step" | "path" | "equation") as tag, a, b, x, y)):
            return tag, scope, a, b, x, y
        case ("call", (), (), ("relation", name, ts, args)):
            return "relation", name, ts, args
        case ("each", scope, ty, carrier, (child,)):
            return "each", scope, ty, carrier, movement(child)
        case ("fresh", (), name, subject):
            return "fresh", name, subject
    raise ValueError(f"unrepresented movement premise {port}")


@dataclass(frozen=True)
class Family:
    owner: str
    index: int
    name: str
    fields: tuple
    head: tuple
    premises: tuple

    @property
    def kind(self):
        return {"relation": "inference", "step": "rewrite", "equation": "equation"}[self.head[0]]

    def normalized(self):
        head, premises = groups(self.head), groups(self.premises)
        if self.kind == "inference":
            return self.fields, premises, head
        return (*head[1:], tuple(map(movement, premises)))


class Native:
    """Bind identifiers at their actual binder. Only local replies may be renamed."""

    def __init__(self, rows, header=None):
        self.header = header
        self.products = {text(r[1]): r[4][1] for r in rows
                         if r[0] == "mode" and len(r) > 4 and r[4][0] == "telescope"}
        self.modes = {text(row[1]): tuple(map(sort, row[4][1:])) for row in rows
                      if row[0] == "mode" and len(row) > 4 and row[4][0] == "sorts"}
        self.types = {text(row[1]): sort(row[2]) for row in rows if row[0] == "result-sort"}
        self.carriers = {text(row[1]): sort(row[3][1]) for row in rows
                         if row[0] == "collection" and isinstance(row[1], str)}

    def sort(self, expr, bound=()):
        if self.header is not None:
            return telescope.dependent_sort(expr, bound)
        return sort(expr)

    def endpoints(self, expr, bound=()):
        if isinstance(expr, tuple) and expr[0] == "sorts":
            left, right = expr[1:]
            return self.sort(left, bound), self.sort(right, bound)
        ty = self.sort(expr, bound)
        return ty, ty

    def term(self, node, bound=(), members=(), replies=None):
        def arg(p):
            return self.term(p, bound, members, replies)

        if isinstance(node, str):
            if node.startswith("$!"):
                if not members:
                    raise ValueError(f"escaping member reply {node}")
                return "local", replies.setdefault(node, len(replies))
            if node in members:
                return "member", members.index(node)
            if node in bound:
                return "bound", bound.index(node)
            if node.startswith("$"):
                return "var", node[1:]
            raise ValueError(f"unbound operand {node}")
        head, *args = node
        if head == "@apply":
            return "apply", *map(arg, args)
        if head == "@bind":
            width, term = args
            if not isinstance(width, str) or not width.isascii() or not width.isdecimal():
                raise ValueError(f"invalid binding group width {width}")
            body = term
            for _ in range(int(width)):
                if not (isinstance(body, tuple) and len(body) == 2 and
                        isinstance(body[0], str) and body[0].endswith(".")):
                    raise ValueError("the block is wider than its sequence of binders")
                body = body[1]
            return "bind", int(width), arg(term)
        if head == "literal-name":
            return "literal", text(args[0])
        if isinstance(head, tuple) and head[0] == "Free":
            return "free", text(args[0]), sort(head[1])
        if isinstance(head, str) and head.endswith("."):
            body, = args
            return "lam", self.term(body, (head[:-1],) + bound, members, replies)
        name = None if isinstance(head, tuple) else text(head)
        if name is None or name in self.carriers:
            kind, _ = sort(head) if name is None else self.carriers[name]
            tail = None
            if args and isinstance(args[-1], tuple) and args[-1][0] == "@rest":
                tail = arg(args.pop()[1])
            carrier = collection(kind, map(arg, args), tail)
            return carrier if name is None else ("op", name, carrier)
        if not head.startswith('"'):
            raise ValueError(f"unhandled operator {head}")
        return "op", name, *map(arg, args)

    def goal(self, form, scope=(), bound=(), members=(), replies=None):
        def arg(p):
            return self.term(p, bound, members, replies)

        h, *args = form
        if h == "scope":
            sorts, sub = args
            if sorts[0] != "sorts":
                raise ValueError(f"unknown telescope {sorts}")
            for ty in sorts[1:]:
                binder, sub = sub
                if not binder.endswith("."):
                    raise ValueError(f"expected a binder at {binder}")
                scope, bound = (self.sort(ty, bound),) + scope, (binder[:-1],) + bound
            return self.goal(sub, scope, bound, members, replies)
        if h in ("step", "path", "equation"):
            return h, scope, *self.endpoints(args[0], bound), arg(args[1]), arg(args[2])
        if h == "relation":
            name, sorts, *fields = args
            if not sorts or sorts[0] != "sorts":
                raise ValueError(f"expected relation argument sorts at {name}")
            types = tuple(self.sort(ty, bound) for ty in sorts[1:])
            return "relation", text(name), types, tuple(map(arg, fields))
        if h == "fresh":
            return "fresh", arg(args[1]), arg(args[2])
        if h == "each":
            ty, carrier, (name, body) = args
            if not name.endswith("."):
                raise ValueError(f"expected a member binder at {name}")
            return ("each", scope, sort(ty), arg(carrier),
                    self.goal(body, scope, bound, (name[:-1],) + members, {}))
        raise ValueError(f"unknown premise {form}")

    def inference(self, parts, marked):
        *body, bar, result = parts
        if bar != "---":
            raise ValueError("malformed inference")
        fields = ()
        if body and (not body[0] or isinstance(body[0][0], tuple)):
            variables = body.pop(0)
            if not all(x.startswith("$") for x, _ in variables):
                raise ValueError("malformed inference telescope")
            fields = tuple((x[1:], self.sort(t)) for x, t in variables)
        types = dict(fields)

        def infer_type(term, scope):
            match term:
                case ("var", x):
                    return types[x]
                case ("bound", i):
                    return scope[i]
                case ("op", op, *_):
                    return self.types[op]
                case ("apply", f, *args):
                    ty = infer_type(f, scope)
                    for _ in args:
                        if ty[0] != "arrow":
                            raise ValueError(f"application of {ty}")
                        ty = ty[2]
                    return ty
            raise ValueError(f"unknown operand type {term}")

        def judgment(node, scope=(), bound=()):
            tag, *args = node
            if tag == "prove":
                ts, a, arrow, b = args
                relation = {"~>": "step", "~>*": "path", "=": "equation"}[arrow]
                return relation, *self.endpoints(ts, bound), self.term(a, bound), self.term(b, bound)
            if tag == "check" and len(args) == 1 and args[0][0] == "apart":
                _, left, right = args[0]
                x, y = self.term(left, bound), self.term(right, bound)
                return "apart", infer_type(x, scope), infer_type(y, scope), x, y
            name = text(tag)
            values = tuple(self.term(x, bound) for x in args)
            if name in self.products:
                fields, result, _ = telescope.telescope(self.products[name], values)
                if result != name:
                    raise ValueError(f"{name} has a different result")
                types = tuple(ty if self.header else declarations.simple(ty) for _, ty in fields)
            else:
                types = self.modes[name]
            return "relation", name, types, values

        def ports(children, scope=(), bound=(), hypotheses=()):
            for node in children:
                tag, *args = node
                if tag == "fresh":
                    (name, ty), *rest = args
                    outer = tuple((q, (None, *bs)) for q, bs in hypotheses)
                    yield from ports(rest, (self.sort(ty, bound), *scope), (name, *bound), outer)
                elif tag == "with":
                    fact, *rest = args
                    yield from ports(rest, scope, bound, ((fact, bound), *hypotheses))
                else:
                    active = tuple(judgment(q, scope, bs) for q, bs in hypotheses)
                    yield "call", scope, active, judgment(node, scope, bound)

        premises = tuple(ports(body))
        if marked:
            premises = tuple(map(movement, premises))
        return fields, premises, judgment(result)

    def instance(self, field, kind):
        if kind in ("formation", "inference"):
            return self.inference(field, kind == "formation")
        at, types, left, relation, right, *rest = field
        if at != "at" or relation != {"rewrite": "~>", "equation": "="}[kind]:
            raise ValueError(f"unexpected {kind} {field}")
        goals = ()
        if rest:
            (when, *ps), = rest
            if when != "when":
                raise ValueError(f"unknown condition {rest}")
            goals = tuple(map(self.goal, ps))
        return *self.endpoints(types), self.term(left), self.term(right), goals


def frame(reading):
    """Recognize congruence by its single hole and all independent other fields."""
    a, b, lhs, rhs, ps = reading
    if a != b or len(ps) != 1 or ps[0][0] != "step":
        return None
    _, scope, u, v, before, after = ps[0]
    if u != v or len(scope) > 1:
        return None

    def parameter(arg):
        if scope:
            if len(arg) != 3 or arg[0] != "apply" or arg[2] != ("bound", 0):
                return None
            arg = arg[1]
        return arg if arg[0] == "var" else None

    used = {parameter(before), parameter(after)}
    if None in used or len(used) != 2:
        return None
    shape = ("body",) + scope if scope else ()
    if scope:
        before, after = ("lam", before), ("lam", after)
    if lhs[0] == rhs[0] == "op" and lhs[1] == rhs[1]:
        name, left, right = lhs[1], lhs[2:], rhs[2:]
    elif lhs[0] == rhs[0] == "items":
        name, left, right = a, (lhs,), (rhs,)
    else:
        return None
    each = vector = False
    if (len(left) == len(right) == 1 and left[0][0] == right[0][0] == "items"
            and left[0][1] == right[0][1] and left[0][3] is not None
            and left[0][3] == right[0][3]):
        tail = left[0][3]
        if scope or tail[0] != "var" or tail in used:
            return None
        used.add(tail)
        each = left[0][1] != "Vec"
        vector = not each
        left, right = left[0][2], right[0][2]
        if each and len(left) != 1:
            return None
    if len(left) != len(right):
        return None
    changed = [i for i, (x, y) in enumerate(zip(left, right)) if x != y]
    if len(changed) != 1:
        return None
    i, = changed
    if left[i] != before or right[i] != after or (vector and i != len(left) - 1):
        return None
    for j, field in enumerate(left):
        if j != i:
            if field[0] != "var" or field in used:
                return None
            used.add(field)
    return (name, "each" if each else str(i), *([shape] if shape else []))


def programs(root):
    count = Counter()
    with (root / "coverage.tsv").open() as f:
        for record in csv.DictReader(f, delimiter="\t"):
            source = record["source"]
            key = source.partition("/")[2]
            label = record["theory"]
            if label:
                key += "/" + label
            if label and record["interpreted_in"]:
                key += "@" + Path(record["interpreted_in"].split()[0]).stem
            # A bare library is tried once to obtain its closed entries.
            # That first probe reserves index zero without emitting a program.
            if source not in count and label:
                count[source] = 1
            target = root / source / f"{count[source]}.tcalc"
            count[source] += 1
            yield key, target, record


def literal_carriers(headers):
    """Read the atomic families from the selected source signature."""
    if "ordinary-constructors" in headers:
        return headers["ordinary-constructors"]["literalCarriers"]
    if "parametric" in headers:
        kinds = {"String": "String", "Int": "Integer", "Bool": "Bool"}
        return tuple((kinds[kind], sort) for sort, params, kind in headers["parametric"]["sorts"]
                     if kind in kinds and not params)
    # The pure indexed telescope grammar has no atomic carrier declarations.
    return ()


def check_object_signature(headers, rows):
    signatures = [r[1:] for r in rows if r[0] == "object-signature"]
    if len(signatures) != 1:
        return f"expected one object signature, received {len(signatures)}"
    if "ordinary-constructors" in headers and "literalCarriers" not in headers["ordinary-constructors"]:
        return "missing the source literal carrier inventory"
    carriers = literal_carriers(headers)
    expected = {name: (kind, *params) for kind, name, *params in carriers}
    if len(expected) != len(carriers):
        return "repeated source carrier"
    for row in signatures[0]:
        if (not isinstance(row, tuple) or len(row) < 2 or not isinstance(row[1], str)
                or not row[1].startswith('"')):
            return f"malformed literal carrier {row}"
        kind, quoted, *args = row
        name = text(quoted)
        want = expected.pop(name, ())
        if not want or kind != want[0] or len(args) != len(want) - 1:
            return f"literal carrier {kind} disagrees at {name}"
        if kind == "Token":
            try:
                word = check_language(want[1], args[0])
            except (TypeError, KeyError, ValueError, IndexError) as err:
                return f"unreadable token language {name}, {err}"
            if word is not None:
                return f"token languages differ at {name} on {word!r}"
    return f"missing carriers for {list(expected)}" if expected else None


def signatures(headers, rows, entries, codes=None):
    if gap := check_object_signature(headers, rows):
        yield gap
    machine = [r for r in rows if r[0] in ("step", "native-binder")]
    if machine != [("step", "one"), ("native-binder", "lam")]:
        yield f"unexpected step or binding declarations {machine}"
    declarations_seen = {r[0] for r in rows} - {
        "step", "native-binder", "rewrite", "equation", "context", "mode", "family", "infer",
        "result-sort", "congruence", "collection", "telescope", "object-signature",
    }
    if declarations_seen:
        yield f"unaccounted declarations {declarations_seen}"
    if headers.keys() & {"dependent", "parametric"}:
        hypotheses = dict.fromkeys(fact[1] for c in entries if c.kind == "inference"
                                    for port in c.premises if port[0] == "call"
                                    for fact in reversed(port[2]) if fact[0] == "relation")
        if tuple(hypotheses) != tuple(declarations.classes(rows)):
            yield "different heads for local assumptions"
    for kind, header in headers.items():
        try:
            if kind == "dependent":
                telescope.declarations(header, rows, entries, codes)
            elif kind == "parametric":
                declarations.parametric(header, rows, entries)
            elif kind == "ordinary-constructors":
                declarations.ordinary(header, rows)
            elif kind == "ordinary-judgments":
                declarations.judgments(header, rows)
            else:
                raise ValueError(f"unknown header {kind}")
        except (ValueError, KeyError, TypeError, IndexError) as err:
            yield f"{kind} declarations differ, {err}"


def compare(owner, entries, rows, headers=None):
    expected = defaultdict(list)
    for r in entries:
        expected[r.kind, r.index].append(r)
    headers = headers or {}
    dependent = headers.get("dependent", {})
    codes = declarations.sort_codes(dependent)
    yield from signatures(headers, rows, entries, codes)
    schemes = declarations.Schemes(headers["parametric"]) if "parametric" in headers else None

    def reading(clause):
        parts = clause.normalized()
        if schemes:
            return schemes.reading(clause, parts)
        return codes.endpoints(parts) if codes else parts

    native = Native(rows, headers.get("dependent"))
    data = defaultdict(list)
    for row in rows:
        if row[0] == "infer":
            kind = "formation" if row[1].startswith('"') else "inference"
            name = text(row[1])
            # Alternatives are emitted together at their declaration.
            # Compare multisets so each distinct proof choice is counted.
            if not data[kind] or data[kind][-1][0] != name:
                data[kind].append((name, []))
            data[kind][-1][1].append(row[2:])
        elif row[0] in ("rewrite", "equation"):
            fields = row[2:]
            # A cancellation may be printed at its unique declared result sort.
            if row[0] == "equation" and len(fields) == 3 and fields[1] == "=":
                l, _, r = fields
                roots = {native.types[text(t[0])] for t in (l, r)
                         if isinstance(t, tuple) and text(t[0]) in native.types}
                if len(roots) != 1:
                    raise ValueError(f"unresolved cancellation {row[1]}")
                fields = (("at", *roots, *fields),)
            data[row[0]].append((text(row[1]), fields))
    actual = Counter(tuple(map(sort, r[1:])) for r in rows if r[0] == "context")
    granted = Counter(tuple(map(sort, p)) for p in telescope.positions(dependent, rows))
    if absent := granted - actual:
        yield f"missing contexts {absent}"
    actual -= granted
    seen = Counter()
    upcoming = Counter((k, rs[0].name) for (k, _), rs in expected.items())
    for (kind, i), readings in sorted(expected.items()):
        pos = seen[kind]
        name = readings[0].name
        upcoming[kind, name] -= 1
        if not all(c.name == name for c in readings):
            raise ValueError(f"{owner} {i} has multiple names")
        current = data[kind][pos] if pos < len(data[kind]) else None
        try:
            values = Counter(map(reading, readings))
            given = Counter()
            if current is not None and current[0] == name:
                seen[kind] += 1
                given.update(native.instance(p, kind) for p in current[1])
            # A single occurrence can contribute both traversals and
            # contractions. A traversal can only account for the cases
            # which keep the enclosing constructor and the other fields.
            if kind == "rewrite":
                used = set()
                for case in values - given:
                    posn = frame(case)
                    if posn is not None and actual[posn] and posn not in used:
                        used.add(posn)
                        values[case] -= 1
                        if not values[case]:
                            del values[case]
                actual.subtract(used)
            if values and not given and (current is None or name != current[0]):
                yield f"{kind} {i}/{name} expected, saw {current and current[0]}"
                if current is None or upcoming[kind, current[0]]:
                    continue
                # A changed label leaves a comparable body at this ordinal.
                seen[kind] += 1
                given.update(native.instance(p, kind) for p in current[1])
            if values != given:
                missing = next(iter(values - given), None)
                extra = next(iter(given - values), None)
                yield (f"{kind} {i}/{name} Lean {values.total()}, CeTTa {given.total()}"
                       f"\n    only in Lean {str(missing)[:480]}\n    only in CeTTa {str(extra)[:480]}")
        except (IndexError, ValueError, KeyError) as err:
            yield f"{kind} {i}/{name} has an unreadable position, {err}"
    for kind in data:
        if seen[kind] != len(data[kind]):
            yield f"{len(data[kind]) - seen[kind]} unaccounted {kind} positions"
    if +actual:
        yield f"unaccounted contexts {+actual}"


def load_records(paths):
    owners = defaultdict(list)
    headers = defaultdict(dict)
    for path in paths:
        with path.open() as f:
            for line in f:
                data = json.loads(line)
                if isinstance(data, dict):
                    name = data["owner"]
                    kind = data.get("format", data.get("kind", "dependent"))
                    if kind in headers[name]:
                        raise ValueError(f"repeated {kind} header for {name}")
                    headers[name][kind] = {k: tree(v) for k, v in data.items()}
                    owners.setdefault(name, [])
                else:
                    fields = tree(data)
                    clause = Family(*fields) if len(fields) == 6 else Clause(*fields)
                    owners[clause.owner].append(clause)
    if not owners:
        raise ValueError("no declaration readings")
    return owners, headers


def selections(corpus, owners):
    index = {}
    for key, path, row in programs(corpus):
        if key not in owners and not row["theory"] and row["result"] != "refusal":
            # An entry-less file can have one closed theory.
            names = [name for name in owners if name.startswith(key + "/")]
            if len(names) == 1:
                key = names[0]
        if key in index:
            raise ValueError(f"ambiguous program {key}")
        index[key] = (path, row)
    return index


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("readings", type=Path, nargs="+")
    parser.add_argument("--cetta", type=Path, default=os.environ.get("CETTA_ROOT"))
    parser.add_argument("--require-complete", action="store_true",
                        help="check the entire ledger including declarations without rules and refusals")
    parser.add_argument("--controls", action="store_true",
                        help="also alter issued programs to check which differences are detected")
    args = parser.parse_args()
    if args.cetta is None:
        parser.error("set CETTA_ROOT or use --cetta to locate the Transform reader")
    sys.path.insert(0, str(args.cetta / "tests" / "tcalc"))
    from guest_derivations import forms

    owners, headers = load_records(args.readings)
    index = selections(args.corpus, owners)
    if args.require_complete:
        missing = sorted(index.keys() - owners.keys())
        if missing:
            parser.error(f"missing Lean readings for {', '.join(missing)}")
    positions = cases = errors = failed = refused = 0
    inventories = Counter()
    controls = Counter()
    if args.controls:
        import transform_reading_controls as changes
    for name, items in owners.items():
        positions += len({("equation" if i.kind == "formation" else i.kind, i.index) for i in items})
        cases += len(items)
        if name not in index:
            print(f"{name} has no matching program")
            failed += 1
            continue
        path, row = index[name]
        data = headers[name]
        if row["result"] == "refusal" or "refusal" in data:
            if (row["result"] == "refusal" and set(data) == {"refusal"} and
                    data["refusal"].get("reason") and row["detail"] and not items):
                refused += 1
            else:
                print(name, "disagreement on admission", row["result"], list(data))
                failed += 1
            continue
        if not path.is_file():
            print(f"{name} has no successful lowering")
            failed += 1
            continue
        rows = forms(path.read_bytes().decode("utf-8"))
        gaps = list(compare(name, items, rows, data))
        if args.require_complete:
            if set(data) not in ({"dependent"}, {"parametric"}, {"ordinary-constructors"},
                                 {"ordinary-constructors", "ordinary-judgments"}):
                gaps.append(f"incomplete declaration header {list(data)}")
            if "ordinary-constructors" in data and "ordinary-judgments" not in data:
                if any(r[0] in ("mode", "infer", "family") for r in rows):
                    gaps.append("missing the judgment declaration header")
        if "dependent" in data and row["interpreted_in"]:
            target = row["interpreted_in"].split()[-1]
            if data["dependent"]["target"][-1] != target:
                gaps.append(f"expected {target}, got {data['dependent']['target']}")
        if args.controls and not gaps:
            gaps.extend(changes.exercise(name, items, rows, data, compare, controls))
        inventories.update(data.keys())
        if gaps:
            failed += 1
            errors += len(gaps)
            for gap in gaps:
                print(name, gap)
    if inventories:
        print("Checked declaration inventories", dict(inventories))
    if args.controls:
        changes.report(controls)
    print(f"{len(owners) - failed - refused}/{len(owners) - refused} programs agree across "
          f"{positions} source positions and {cases} typed readings, "
          f"{refused} agreed refusals, {errors} discrepancies")
    return int(bool(failed))


if __name__ == "__main__":
    raise SystemExit(main())
