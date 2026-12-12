"""Many-sorted signature of the elementary equational lessons."""


def substitute(t, env):
    if isinstance(t, tuple):
        return tuple(substitute(x, env) for x in t)
    return env.get(t, t)


def seq(t):
    return ("list-of", t)


def fn(a, b):
    return ("function", a, b)


def pair(a, b):
    return ("product", a, b)


def opt(a):
    return ("option", a)


A, B, C = "?A", "?B", "?C"
SIGNATURE = {
    "zero": ("Nat",),
    "s": ("Nat", "Nat"),
    "true": ("Bool",),
    "false": ("Bool",),
    "plus": ("Nat", "Nat", "Nat"),
    "double": ("Nat", "Nat"),
    "lt": ("Bool", "Nat", "Nat"),
    "not": ("Bool", "Bool"),
    "andb": ("Bool", "Bool", "Bool"),
    "orb": ("Bool", "Bool", "Bool"),
    "eqb": ("Bool", "Bool", "Bool"),
    "compareNat": ("Bool", "Nat", "Nat"),
    "nil": (seq(A),),
    "cons": (seq(A), A, seq(A)),
    "consB": (seq(A), A, seq(A)),
    "nilB": (seq(A),),
    "append": (seq(A), seq(A), seq(A)),
    "len": ("Nat", seq(A)),
    "rev": (seq(A), seq(A)),
    "map": (seq(B), fn(A, B), seq(A)),
    "ap": (B, fn(A, B), A),
    "comp": (fn(A, C), fn(B, C), fn(A, B)),
    "sum": ("Nat", seq("Nat")),
    "some": (opt(A), A),
    "none": (opt(A),),
    "head": (opt(A), seq(A)),
    "pair": (pair(A, B), A, B),
    "fst": (A, pair(A, B)),
    "snd": (B, pair(A, B)),
    "leaf": ("Tree",),
    "node": ("Tree", "Tree", "Nat", "Tree"),
    "tsize": ("Nat", "Tree"),
}


def declared(s, poly=False):
    a, b, c = (A, B, C) if poly else ("type-A", "type-B", "type-C")
    return {
        "N": "Nat",
        "LA": seq(a),
        "LB": seq(b),
        "EA": a,
        "EB": b,
        "List": seq(a),
        "ListB": seq(b),
        "Element": a,
        "Left": a,
        "Right": b,
        "Pair": pair(a, b),
        "Fn": fn(a, b),
        "FnB": fn(b, c),
    }.get(s, s)
