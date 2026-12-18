"""Compare a declared regular language with the emitted interval automaton.

The source is the sequence of lexical items independently decoded by Lean.
A product state contains a derivative of this expression and a state of
the Transform automaton. Its outgoing intervals are constant between the
endpoints of both alphabets. Revisiting a product state closes that branch.
"""

from collections import deque
from functools import lru_cache


EMPTY = ("empty",)
EPS = ("epsilon",)
UPPER = ((65, 90), (192, 214), (216, 222))
LOWER = ((97, 122), (223, 246), (248, 255))
CLASSES = {"letter": UPPER + LOWER, "digit": ((48, 57),), "upper": UPPER,
           "lower": LOWER, "char": ((0, 0xD7FF), (0xE000, 0x10FFFF))}


def union(*terms):
    choices = frozenset(x for t in terms for x in (t[1] if t[0] == "or" else (t,)) if x != EMPTY)
    return EMPTY if not choices else next(iter(choices)) if len(choices) == 1 else ("or", choices)


def cat(*terms):
    if EMPTY in terms:
        return EMPTY
    parts = tuple(x for t in terms for x in (t[1:] if t[0] == "cat" else (t,)) if x != EPS)
    return EPS if not parts else parts[0] if len(parts) == 1 else ("cat", *parts)


def difference(left, right):
    if left == EMPTY or left == right:
        return EMPTY
    return left if right == EMPTY else ("minus", left, right)


def star(term):
    return EPS if term in (EMPTY, EPS) else term if term[0] == "star" else ("star", term)


@lru_cache(maxsize=4096)
def nullable(term):
    match term:
        case ("epsilon",) | ("star", _):
            return True
        case ("or", choices):
            return any(map(nullable, choices))
        case ("cat", *parts):
            return all(map(nullable, parts))
        case ("minus", a, b):
            return nullable(a) and not nullable(b)
        case _:
            return False


@lru_cache(maxsize=16384)
def derivative(term, point):
    match term:
        case ("range", ranges):
            return EPS if any(lo <= point <= hi for lo, hi in ranges) else EMPTY
        case ("or", choices):
            return union(*(derivative(t, point) for t in choices))
        case ("cat", first, *rest):
            left = cat(derivative(first, point), *rest)
            return union(left, derivative(cat(*rest), point)) if nullable(first) else left
        case ("star", body):
            return cat(derivative(body, point), term)
        case ("minus", a, b):
            return difference(derivative(a, point), derivative(b, point))
        case _:
            return EMPTY


def expression(items, boundaries):
    tokens = deque(items)

    def charset(ranges):
        for lo, hi in ranges:
            boundaries.update((lo, hi + 1))
        return "range", ranges

    def literal(c):
        return charset(((ord(c), ord(c)),))

    def atom():
        t = tokens.popleft()
        if t == "(":
            result = choice()
            if tokens.popleft() != ")":
                raise ValueError("unclosed token group")
            return result
        if t in ("[", "{"):
            kind, text = tokens.popleft()
            if kind != "string" or tokens.popleft() != ("}" if t == "{" else "]"):
                raise ValueError("malformed character class or sequence")
            return (cat if t == "{" else union)(*map(literal, text))
        if isinstance(t, tuple) and t[0] == "character":
            return literal(t[1])
        if t == "eps":
            return EPS
        if t == "ident":
            first = charset(CLASSES["letter"])
            return cat(first, star(union(first, charset(CLASSES["digit"]), literal("_"), literal("'"))))
        return charset(CLASSES[t])

    def sequence():
        parts = []
        while tokens and tokens[0] not in ("|", "-", ")"):
            value = atom()
            while tokens and tokens[0] in ("+", "*", "?"):
                op = tokens.popleft()
                if op == "?":
                    value = union(EPS, value)
                else:
                    value = cat(value, star(value)) if op == "+" else star(value)
            parts.append(value)
        if not parts:
            raise ValueError("missing token expression")
        return cat(*parts)

    def choice():
        result = sequence()
        while tokens and tokens[0] in ("|", "-"):
            result = (union if tokens.popleft() == "|" else difference)(result, sequence())
        return result

    result = choice()
    if tokens:
        raise ValueError("unconsumed token expression")
    return result


@lru_cache(maxsize=512)
def check_language(source, table):
    """Return a shortest distinguishing word, or None for equality."""
    limits = {0, 0xD800, 0xE000, 0x110000}
    initial = expression(source, limits)
    tag, start, *rows = table
    if tag != "dfa" or not 0 <= int(start) < len(rows):
        raise ValueError("missing DFA start state")
    transitions = []
    for row in rows:
        accept, *edges = row
        if accept not in ("0", "1"):
            raise ValueError("bad DFA acceptance flag")
        next_point = 0
        steps = []
        for edge in edges:
            lo, hi, dest = map(int, edge)
            if not (next_point <= lo <= hi < 0x110000 and 0 <= dest < len(rows)):
                raise ValueError("inconsistent DFA transitions")
            limits.update((lo, hi + 1))
            next_point = hi + 1
            steps.append((lo, hi, dest))
        transitions.append((accept == "1", steps))
    alphabet = [i for i in sorted(limits) if i < 0x110000 and not 0xD800 <= i < 0xE000]
    queue = deque([(initial, int(start), "")])
    seen = {(initial, int(start))}
    while queue:
        term, state, word = queue.popleft()
        accepted, edges = transitions[state] if state is not None else (False, ())
        if accepted != nullable(term):
            return word
        for point in alphabet:
            dest = next((t for lo, hi, t in edges if lo <= point <= hi), None)
            successor = derivative(term, point), dest
            if successor not in seen:
                seen.add(successor)
                queue.append((*successor, word + chr(point)))
    return None
