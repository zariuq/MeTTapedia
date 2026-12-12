"""Generate schedules on CeTTa, then re-fire their positive rules on sealed native spaces.

A proposed application carries the rule name, ordered premises and claimed
output. Acceptance requires tc_fire to construct that exact output from the
actual premise occurrence handles. The selection of rule files, space roles
and input declarations belongs to the receiver.
"""

from importlib import import_module
import ctypes as c
from pathlib import Path
import subprocess
import sys
import os

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
syntax = import_module("proof_source")
PROJECT, frozen, read_sexpr = syntax.PROJECT, syntax.frozen, syntax.read_sexpr
support = import_module("check")
choose, execute = support.choose, support.execute

OWNER, REQUEST, EVIDENCE, RESULT = 1, 2, 3, 4
OWNED = {
    "theory",
    "allows",
    "context",
    "sorted",
    "typed",
    "independent-index",
    "fixed-index",
    "path",
    "motive",
    "bit",
}
WANTED = {"request", "prove"}


def sexpr(x):
    return "(" + " ".join(map(sexpr, x)) + ")" if isinstance(x, tuple) else x


def forms(text):
    return frozen(read_sexpr("(" + "\n".join(s.partition(";")[0] for s in text.splitlines()) + ")"))


def space(fact):
    head = fact[0]
    if head in OWNED:
        return OWNER
    if head in WANTED:
        return REQUEST
    if head == "checked":
        return RESULT
    return EVIDENCE


def rules(path):
    result = {}
    for entry in forms(path.read_text()):
        if entry[0] in ("step", "store", "observe"):
            continue
        match entry:
            case ("rule", name, ("read", *kids), ("make", out)) if name not in result and kids:
                if space(out) in (OWNER, REQUEST):
                    raise ValueError(f"{name} cannot write receiver declarations or requests")
                result[name] = (tuple(kids), out)
            case _:
                raise ValueError(f"outside the positive rule fragment: {entry!r}")
    return result


def proposals(program, initial, work):
    data = [("step", "every"), ("store", "set"), ("observe", "outcomes"), *initial]
    for name, (kids, out) in program.items():
        trace = ("issued", name, ("parents", *kids), out)
        data.append(("rule", name, ("read", *kids), ("make", out, trace)))
    file = work / "proposal.tcalc"
    file.write_text("\n".join(map(sexpr, data)) + "\n")
    binary = choose("cetta", PROJECT.parent / "hyperon/cetta-megalodon-source-20261104/cetta")
    lines = execute([binary, "--lang", "tcalc", file], work).splitlines()
    if "(finished true)" not in lines[-1]:
        raise RuntimeError("Transform exploration incomplete")
    (final,) = [f for f in lines if f.startswith("(outcome ")]
    atoms = frozen(read_sexpr(final))[1:]
    return [t for t in atoms if t[0] == "issued"], {t for t in atoms if t[0] == "checked"}


def library(work):
    kernel = Path(os.environ.get("TCALC_ROOT", PROJECT.parent / "tcalc")).resolve()
    so = work / "positive.so"
    subprocess.run(
        [
            "cc",
            "-std=gnu11",
            "-O1",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-fPIC",
            "-shared",
            "-I",
            kernel,
            kernel / "tcalc.c",
            HERE / "positive.c",
            kernel / "compiled/ordinary_flat_cesta_runtime.S",
            "-o",
            so,
        ],
        check=True,
        cwd=kernel / "compiled",
    )
    lib = c.CDLL(str(so))
    word, byte, integer = c.c_uint32, c.c_uint8, c.c_int
    words, bytes_, ints = c.POINTER(word), c.POINTER(byte), c.POINTER(integer)
    for name, result, arguments in [
        ("positive_init", c.c_bool, []),
        ("positive_constructor", integer, [word]),
        ("positive_context", c.c_bool, [word]),
        ("tc_v", word, [integer]),
        ("tc_app", word, [integer, words]),
        ("positive_rule", integer, [word, bytes_, words, byte, word]),
        ("tc_protect", None, [byte]),
        ("tc_publishers", c.c_bool, [byte, ints, integer]),
        ("tc_seal", None, []),
        ("tc_post", word, [byte, word]),
        ("positive_fire", word, [integer, word, words]),
        ("tc_term", word, [word]),
        ("tc_node", None, [word, bytes_, words, ints, c.POINTER(words)]),
    ]:
        fn = getattr(lib, name)
        fn.argtypes, fn.restype = arguments, result
    return lib


def vec(ctype, items):
    return (ctype * len(items))(*items)


class Board:
    def __init__(self, lib, program, owner, requests):
        self.lib = lib
        self.parents = {}
        self.symbols, self.heads, self.rules, self.handles = {}, {}, {}, {}
        if not lib.positive_init():
            raise RuntimeError("native store initialization failed")
        allowed = {OWNER: [], EVIDENCE: [], RESULT: []}
        for name, (kids, out) in program.items():
            vs = {}

            def collect(t):
                if isinstance(t, tuple):
                    for child in t[1:]:
                        collect(child)
                elif t.startswith("$") and t not in vs:
                    vs[t] = len(vs)

            for x in (*kids, out):
                collect(x)
            if not lib.positive_context(len(vs)):
                raise ValueError("rule context exceeds native bound")
            rid = lib.positive_rule(
                len(kids),
                vec(c.c_uint8, [space(x) for x in kids]),
                vec(c.c_uint32, [self.term(x, vs) for x in kids]),
                space(out),
                self.term(out, vs),
            )
            if rid < 0:
                raise ValueError(f"invalid rule {name}")
            self.rules[name] = rid
            allowed[space(out)].append(rid)
        if not lib.positive_context(0):
            raise RuntimeError("cannot close rule context")
        for t in owner:
            self.post(t, OWNER)
        for dest, ids in allowed.items():
            lib.tc_protect(dest)
            if not lib.tc_publishers(dest, vec(c.c_int, ids), len(ids)):
                raise RuntimeError("publisher installation failed")
        lib.tc_seal()
        for t in requests:
            self.post(t, REQUEST)

    def term(self, t, vs=None):
        if isinstance(t, str) and t.startswith("$"):
            if vs is None or t not in vs:
                raise ValueError("nonground fact")
            return self.lib.tc_v(vs[t])
        if isinstance(t, tuple):
            label, *args = t
            if not args:
                raise ValueError("expected an atom or a non-nullary application")
        else:
            label, args = t, []
        sig = (label, len(args))
        if sig not in self.symbols:
            idx = self.lib.positive_constructor(len(args))
            if idx < 0:
                raise ValueError("native constructor allocation failed")
            self.symbols[sig] = idx
            self.heads[idx] = sig
        ts = vec(c.c_uint32, [self.term(x, vs) for x in args])
        value = self.lib.tc_app(self.symbols[sig], ts)
        if not value:
            raise ValueError("invalid native term")
        return value

    def decode(self, t):
        kind, head, arity, args = c.c_uint8(), c.c_uint32(), c.c_int(), c.POINTER(c.c_uint32)()
        self.lib.tc_node(t, c.byref(kind), c.byref(head), c.byref(arity), c.byref(args))
        if kind.value != 5:
            raise ValueError("the issued result is not a constructor")
        label, n = self.heads[head.value]
        if n != arity.value:
            raise ValueError("native arity changed")
        return (label, *(self.decode(args[i]) for i in range(n))) if n else label

    def post(self, t, role):
        if space(t) != role:
            raise ValueError("input crosses the receiver boundary")
        h = self.lib.tc_post(role, self.term(t))
        if not h:
            raise RuntimeError("initial post refused")
        self.handles[t] = h

    def replay(self, traces):
        pending = list(traces)
        while pending:
            later = []
            for _, name, (_, *kids), out in pending:
                if any(k not in self.handles for k in kids):
                    later.append(("issued", name, ("parents", *kids), out))
                    continue
                child = vec(c.c_uint32, [self.handles[k] for k in kids])
                issued = self.lib.positive_fire(self.rules[name], len(kids), child)
                if not issued or self.lib.tc_term(issued) != self.term(out):
                    raise ValueError(f"native kernel refused the proposed firing {name}")
                self.parents.setdefault(issued, tuple(self.handles[k] for k in kids))
                self.handles[out] = issued
            if len(later) == len(pending):
                raise ValueError("no licensed derivation of the remaining premises")
            pending = later
        return {
            self.decode(self.lib.tc_term(h)) for t, h in self.handles.items() if space(t) == RESULT
        }

    def proof_size(self, root):
        pending = [self.handles[root]]
        seen = set()
        while pending:
            handle = pending.pop()
            if handle in seen or handle not in self.parents:
                continue
            seen.add(handle)
            pending.extend(self.parents[handle])
        return len(seen)


def play(lib, program, owner, requests, work):
    trace, original = proposals(program, [*owner, *requests], work)
    b = Board(lib, program, owner, requests)
    checked = b.replay(trace)
    if checked != original:
        raise ValueError("the two native execution routes disagree")
    return b, checked, len(trace)
