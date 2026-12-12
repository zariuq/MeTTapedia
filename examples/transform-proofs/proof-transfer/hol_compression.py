"""Lossless HOL proof receipts. The encoder proposes cuts; Transform expands them."""

from collections import Counter
from functools import lru_cache
import re
import time

from common import HERE
from dedukti import Parser
from lesson import CETTA, display, parse, source_forms
from sources import run

LIB = HERE / "compression"


def tree(t):
    if isinstance(t, str):
        return t
    if t[0] in ("fn", "forall"):
        ((v, a),) = t[1]
        return ("lam" if t[0] == "fn" else "pi", v, tree(a), tree(t[2]))
    if t[0] == "->":
        return ("arrow", tree(t[1]), tree(t[2]))
    head = tree(t[0])
    args = tuple(map(tree, t[1:]))
    return (
        (*head, *args)
        if isinstance(head, tuple) and head[0] == "call"
        else ("call", head, *args)
    )


def dk(t):
    if isinstance(t, str):
        return t
    tag, *xs = t
    if tag in ("pi", "lam"):
        name, typ, body = xs
        arrow = "->" if tag == "pi" else "=>"
        return f"({name} : {dk(typ)} {arrow} {dk(body)})"
    if tag == "arrow":
        return f"({dk(xs[0])} -> {dk(xs[1])})"
    if tag != "call":
        raise ValueError(f"unknown Dedukti syntax {tag}")
    return "(" + " ".join(map(dk, xs)) + ")"


def fit(pattern, term, bindings):
    if isinstance(pattern, str):
        if pattern.startswith("$"):
            return bindings.setdefault(pattern, term) == term
        return pattern == term
    return (
        isinstance(term, tuple)
        and len(pattern) == len(term)
        and all(fit(p, x, bindings) for p, x in zip(pattern, term))
    )


def declarations(text):
    out = {}
    for line in text.splitlines():
        m = re.fullmatch(r"(?:(thm|def) )?(\w+) : (.*)\.", line)
        if not m:
            raise ValueError("unrecognized receiver declaration")
        typ, _, body = m[3].partition(" := ")
        out[m[2]] = (m[1], typ, body)
    return out


class Forms:
    def __init__(self):
        self.forms = source_forms(LIB / "hol-forms.tcalc")
        self.tel = source_forms(LIB / "telescope.tcalc")
        self.templates = []
        for f in self.forms:
            if f[0] == "rule":
                _, _, (_, (_, i, form)), (_, (_, j, term)) = f
                if i != j or len(set(form[1:])) != len(form[1:]):
                    raise ValueError(f"malformed proof notation {form}")
                self.templates.append((form, term))
        self.tags = {f[0] for f, _ in self.templates}

    def encode(self, roots, signatures):
        @lru_cache(maxsize=None)
        def smallest(t):
            if isinstance(t, str):
                return t
            h, *args = t
            default = (
                tuple(map(smallest, args)) if h == "call" else (h, *map(smallest, args))
            )
            if (
                h == "call"
                and isinstance(default[0], str)
                and default[0]
                in self.tags | {"intro", "lam", "pi", "arrow", "use", "apply"}
            ):
                default = ("apply", *default)
            choices = [default]
            for f, p in self.templates:
                env = {}
                if fit(p, t, env):
                    choices.append((f[0], *(smallest(env[v]) for v in f[1:])))
            return min(choices, key=lambda x: len(display(x)))

        encoded = {}
        for k, body in roots.items():
            term, typ = body, signatures[k]
            depth = 0
            while (
                isinstance(term, tuple)
                and isinstance(typ, tuple)
                and term[0] == "lam"
                and typ[0] == "pi"
                and term[1:3] == typ[1:3]
            ):
                depth += 1
                term, typ = term[3], typ[3]
            raw = smallest(body)
            shortened = ("intro", str(depth), smallest(term)) if depth else raw
            encoded[k] = min((raw, shortened), key=lambda x: len(display(x)))
        smallest = None
        return encoded

    def decode(self, roots, signatures, definitions, work):
        """Reconstruct from the wire roots, local definitions and declared types alone."""
        nodes, numbers, calls, telescopes = [], {}, [], []

        def intern(value):
            if value not in numbers:
                numbers[value] = len(nodes)
                nodes.append(value)
            return "n" + str(numbers[value])

        @lru_cache(maxsize=None)
        def address(t):
            if isinstance(t, str):
                return intern(("atom", t))
            h, *xs = t
            if h == "use":
                if (
                    len(xs) != 1
                    or not xs[0].isdecimal()
                    or int(xs[0]) >= len(addresses)
                ):
                    raise ValueError("unknown or forward shared proof reference")
                return addresses[int(xs[0])]
            args = tuple(address(x) for x in xs)
            if isinstance(h, str) and h in self.tags:
                key = intern(("macro", h, *args))
                calls.append(("expand", key, (h, *args)))
                return key
            if h in ("lam", "pi", "arrow"):
                return intern(("shape", h, *args))
            if h == "apply":
                return intern(("shape", "call", *args))
            return intern(("shape", "call", address(h), *args))

        addresses = []
        for term in definitions:
            addresses.append(address(term))
        root_ids = {}
        for k, wire in roots.items():
            if isinstance(wire, tuple) and wire[0] == "intro":
                _, n, body = wire
                if not n.isdecimal() or int(n) == 0:
                    raise ValueError("invalid telescope length")
                count = int(n)
                typ = signatures[k]
                frames = []
                unary = "z"
                for _ in range(count):
                    if typ[0] != "pi":
                        raise ValueError("binder exceeds the declared telescope")
                    frames.append(
                        (intern(("literal", typ[1])), intern(("literal", typ[2])))
                    )
                    typ = typ[3]
                    unary = ("s", unary)
                stub = "range"
                for x, a in reversed(frames):
                    stub = ("pi", x, a, stub)
                child = address(body)
                root = intern(("telescope", k))
                telescopes.append(("open", root, unary, stub, child, "end"))
                root_ids[k] = root
            else:
                root_ids[k] = address(wire)
        expansions = {}

        def fire(facts, rules):
            if not facts:
                return
            path = work / "expansion.tcalc"
            config = "\n".join(map(display, rules))
            for lo in range(0, len(facts), 2048):
                path.write_text(
                    config
                    + "\n"
                    + "\n".join(map(display, facts[lo : lo + 2048]))
                    + "\n"
                )
                output = run(
                    [
                        CETTA,
                        "--lang",
                        "tcalc",
                        "--profile",
                        "step=every;observe=outcomes",
                        path,
                    ],
                    work,
                )
                lines = output.splitlines()
                if not lines or "(finished true)" not in lines[-1]:
                    raise ValueError("unfinished expansion")
                (store,) = (
                    parse(line) for line in lines if line.startswith("(outcome ")
                )
                for tag, key, val in store[1:]:
                    if tag != "expanded" or key in expansions:
                        raise ValueError("stuck or ambiguous expansion")
                    expansions[key] = val

        fire(calls, self.forms)
        fire(telescopes, self.tel)
        built = {}

        def expand(t):
            if isinstance(t, tuple):
                return tuple(expand(x) for x in t)
            return built[t] if t.startswith("n") and t[1:].isdigit() else t

        for i, node in enumerate(nodes):
            key = "n" + str(i)
            if node[0] in ("atom", "literal"):
                built[key] = node[1]
            elif node[0] == "shape":
                built[key] = tuple(expand(x) for x in node[1:])
            else:
                built[key] = expand(expansions[key])
        address = expand = None
        return {k: built[v] for k, v in root_ids.items()}


def factor(roots):
    """Charge each shared definition and every citation against the unshared spelling."""
    counts = Counter()

    def visit(t):
        if isinstance(t, tuple):
            counts[t] += 1
            for x in t:
                visit(x)

    for t in roots.values():
        visit(t)
    entries = []

    @lru_cache(None)
    def rewrite(t):
        if not isinstance(t, tuple):
            return t
        candidate = tuple(rewrite(x) for x in t)
        n = counts[t]
        if n > 1 and t[0] != "intro":
            k = len(entries)
            link = ("use", str(k))
            if (n - 1) * len(display(candidate)) > n * len(display(link)) + len(
                f"(share {k} )"
            ):
                entries.append(candidate)
                return link
        return candidate

    out = {k: rewrite(t) for k, t in roots.items()}
    # Drop the self-referential closures, including their proof DAG and occurrence counts.
    visit = rewrite = None
    # Definitions precede their uses, including references inside larger shared terms.
    return out, entries


def compress_file(text, root, work):
    decls = declarations(text)
    reachable = set()
    pending = [root]
    while pending:
        k = pending.pop()
        if k not in reachable:
            reachable.add(k)
            pending.extend(re.findall(r"\bthm_[0-9]+\b", decls[k][2]))
    selected = {
        k: (typ, body) for k, (_, typ, body) in decls.items() if k in reachable and body
    }
    originals = {k: tree(Parser(body).exp()) for k, (_, body) in selected.items()}
    types = {k: tree(Parser(typ).exp()) for k, (typ, _) in selected.items()}
    forms = Forms()
    encoded = forms.encode(originals, types)
    roots, shared = factor(encoded)
    records = [("share", str(i), t) for i, t in enumerate(shared)] + [
        ("body", k, t) for k, t in roots.items()
    ]
    wire = "\n".join(map(display, records)) + "\n"
    # Parse the written artifact. A computed hash or the pre-serialization object is insufficient.
    received = [parse(line) for line in wire.splitlines()]
    saved = [t for tag, k, t in received if tag == "share"]
    bodies = {k: t for tag, k, t in received if tag == "body"}
    start = time.monotonic()
    rebuilt = forms.decode(bodies, types, saved, work)
    decode_s = time.monotonic() - start
    if rebuilt != originals:
        raise ValueError("expanded receipt differs from an original source operand")
    result = []
    for k, (role, typ, body) in decls.items():
        if k in rebuilt:
            body = dk(rebuilt[k])
        result.append(
            (role + " " if role else "")
            + k
            + " : "
            + typ
            + (" := " + body if body else "")
            + "."
        )
    size = sum(len(display(t)) for t in bodies.values()) + sum(
        len(display(r)) for r in records if r[0] == "share"
    )
    return wire, "\n".join(result) + "\n", size, decode_s
