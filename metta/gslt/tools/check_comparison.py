#!/usr/bin/env python3
"""Are two terms convertible?  Tests of the machine that metta/gslt/lib/gslt_comparison.metta derives from a module.

  check_comparison.py CETTA [--questions FILE] [--mixed N] [--jobs N] [--pin]

1. Small questions about two authored languages, Megalodon's terms and pairs, with the answers their rules give, through
   the public entry tcalc:compare-with.
2. Modules a comparison cannot be derived from: the refusal names the theory, the rule and the field, and says what the
   author has to write.
3. Which of two defined names unfolds first is what the module's author says, and no answer depends on it.
4. The program emitted for Megalodon's conversion must match the pinned regression fixture byte for byte.
   --pin writes the file anew. Review the change before updating the checksum.
5. Questions the Megalodon kernel asked while it checked documents, and N questions per document that pair a side of
   one with a side of another. Each is asked twice: the derived comparison, and conv.lazy of the checker in the runtime's
   tests/tcalc/modules/megalodon_kernel.tcalc, read by demand. Both run on the same engine, so their steps and times compare.
"""
import argparse
import hashlib
import json
import random
import re
import subprocess
import sys
import tempfile
import time
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent.parent
MODULES = HERE / "examples/evaluation"
MEGALODON, PAIRS = "MegalodonConversion", "PairsConversion"
PINNED = HERE / "tests/comparison/megalodon_conversion.tcalc"
PINNED_SHA256 = "fa70b74a83380a6f8e7faca2d13a213dfba7f0b5bb2c41cb04d738e1eb3704a1"
sys.setrecursionlimit(100000)

MEGALODON_DEFS = [("id", '"Lam"("Prop", ^.#0)'),
                  ("twice", '"Lam"("Arr"("Prop","Prop"), ^."Lam"("Prop", ^."App"(#1, "App"(#1, #0))))'),
                  ("konst", '"Lam"("Prop", ^."Lam"("Prop", ^.#1))')]
P, Q, F = '"Named"(p)', '"Named"(q)', '"Named"(f)'
MEGALODON_CASES = [  # answer, left, right
    ("yes", f'"App"("Lam"("Prop", ^.#0), {P})', P),
    ("no", P, Q),
    ("yes", f'"App"("Named"(id), {P})', P),
    ("yes", f'"App"("App"("Named"(twice), {F}), {P})', f'"App"({F}, "App"({F}, {P}))'),
    ("no", f'"App"("App"("Named"(twice), {F}), {P})', f'"App"({F}, {P})'),
    ("yes", f'"App"("App"("Named"(konst), {P}), {Q})', f'"App"("App"("Named"(konst), {P}), {P})'),
    ("yes", f'"Lam"("Prop", ^."App"({F}, #0))', F),
    ("no", f'"Lam"("Prop", ^."App"("App"({F}, #0), #0))', F),
    ("yes", f'"TypeLam"(^."TypeApp"({F}, #0))', F),
    ("yes", '"TypeApp"("TypeLam"(^."Lam"(#0, ^.#0)), "Prop")', '"Named"(id)'),
    ("yes", '"All"("Prop", ^."Imp"(#0, #0))', '"All"("Prop", ^."Imp"("App"("Named"(id), #0), #0))'),
    ("no", '"All"("Prop", ^."Imp"(#0, #0))', '"All"("Base"(i), ^."Imp"(#0, #0))'),
    ("no", '"Lam"("Prop", ^.#0)', '"Lam"("Base"(i), ^.#0)'),
]
X, Y, D, E = '"Named"(x)', '"Named"(y)', '"Named"(d)', '"Named"(e)'
PAIRS_DEFS = [("d", f'"Pair"({X}, {X})'), ("e", f'"Fst"({D})')]
PAIRS_CASES = [
    ("yes", f'"Fst"("Pair"({X}, {Y}))', X),
    ("no", f'"Fst"("Pair"({X}, {Y}))', Y),
    ("yes", f'"Pair"("Fst"({X}), "Snd"({X}))', X),
    ("no", f'"Pair"("Snd"({X}), "Fst"({X}))', X),
    ("yes", D, f'"Pair"({X}, {X})'),
    ("yes", E, X),
    ("no", E, Y),
    ("yes", f'"Fst"({D})', f'"Snd"({D})'),
    ("no", f'"Fst"({X})', f'"Snd"({X})'),
]


def checkout(binary):
    for directory in (binary.parent, binary.parent.parent):
        if (directory / "lib/tcalc_gslt_cek_occurrences.metta").is_file():
            return directory
    raise ValueError(f"cannot locate CeTTa libraries for {binary.name}")


def run(args, text, suffix, option=(), *, check=False):
    with tempfile.NamedTemporaryFile("w", suffix=suffix) as f:
        f.write(text)
        f.flush()
        begun = time.time()
        out = subprocess.run([args.cetta, *option, f.name], cwd=checkout(args.cetta), capture_output=True, text=True,
                             timeout=args.timeout, check=check)
        return out.stdout + out.stderr, time.time() - begun


def library(args):
    paths = [checkout(args.cetta) / "lib/tcalc_gslt_cek_occurrences.metta", HERE / "lib/gslt_comparison.metta"]
    return "".join(f"!(import! &self {json.dumps(str(p))})\n" for p in paths)


def generate(module, record=False):
    entry = "tcalc:compare-record-generate" if record else "tcalc:compare-generate"
    return (f'({entry} {json.dumps(str(MODULES / module) + ".module")} "Conversion" "Computation" LNil '
            '(strategy "WeakHead"))')


def generated(args, record=False):
    """the comparison derived for Megalodon, as a program"""
    with tempfile.TemporaryDirectory() as d:
        target = Path(d) / "comparison.tcalc"
        job = (library(args) + f'!(case {generate(MEGALODON, record)} (((tcalc:comparison $l $w $text) '
               f'(fs:write {json.dumps(str(target))} $text)) ($o $o)))\n')
        out, _ = run(args, job, ".metta", check=True)
        if not target.is_file():
            raise SystemExit("the comparison was not generated: " + out[-2000:])
        return target.read_text()


def pinned(args):
    """Reproduce the program and check the independent fixture identity."""
    text = generated(args)
    if args.pin:
        PINNED.write_text(text)
    if text != PINNED.read_text():
        raise SystemExit(f"the generator no longer emits {PINNED.name}")
    digest = hashlib.sha256(PINNED.read_bytes()).hexdigest()
    if digest != PINNED_SHA256:
        raise SystemExit(f"unexpected digest {digest} for {PINNED.name}")
    print("the emitted program matches the pinned comparison fixture")
    return text


def small(args, module, definitions, cases):
    atoms = "LNil"
    for name, body in reversed(definitions):
        atoms = f'(LCons ("defined" (LCons {json.dumps(name)} (LCons {json.dumps(body)} LNil))) {atoms})'
    job = library(args) + f"(= (the-atoms) {atoms})\n(= (the-comparison) {generate(module)})\n"
    for _, left, right in cases:
        job += f'!(tcalc:compare-with (the-comparison) "Tm" (the-atoms) {json.dumps(left)} {json.dumps(right)} 100000)\n'
    out, _ = run(args, job, ".metta")
    got = re.findall(r"^\(compared (\w+)\)$", out, re.M)
    wrong = [(want, g, left, right) for (want, left, right), g in zip(cases, got) if want != g]
    if len(got) != len(cases) or wrong:
        raise SystemExit(f"{module}: {len(got)} answers of {len(cases)}; wrong: {wrong}\n{out[-1500:]}")
    print(f"{module}: {len(cases)} of {len(cases)} small questions answered as the rules give them")


ETA = '"Eta" . domain:Tp, f:Tm | x # f |- "Lam"(domain, ^x."App"(f, x)) = f;'
UNFOLD = '"Unfold" . name:Name, body:Tm | "defined"(name, body) |- "Named"(name) ~> body;'
REFUSED = [  # the rule, what stands in its place, the start of the reason, where
    (ETA, ETA.replace(" | x # f", ""), "x may be free in f", '("Conversion" ("Eta" "body"))'),
    (ETA, '"Eta" . domain:Tp, f:Tm |- "Lam"(domain, ^."App"(f, #0)) = f;', "the binder of this field may be free in f",
     '("Conversion" ("Eta" "body"))'),
    (ETA, '"Eta" . f:Tm, g:Tm |- "App"(f, g) = "App"(g, f);', "an equation must read C(...) = x", '("Conversion" "Eta")'),
    (ETA, ETA.replace("domain:Tp", "n:Name, domain:Tp").replace("x # f", 'x # f, "defined"(n, f)'),
     "an equation may only have conditions b # f", '("Conversion" "Eta")'),
    (UNFOLD, UNFOLD.replace("(name, body) |-", "(body, name) |-"), "a rewrite C(x, ...) ~> y that asks a table needs",
     '("Conversion" "Unfold")'),
    ("Unfold: later;", "", "when Unfold waits at two heads, which fires first?", '("Conversion" "Unfold")'),
    ("Unfold: later;", "Unfold: twice;", "when Unfold waits at two heads, which fires first?", '("Conversion" "Unfold")'),
]


def refusals(args):
    text = (MODULES / MEGALODON).with_suffix(".module").read_text()
    with tempfile.TemporaryDirectory() as d:
        job = library(args)
        for i, (rule, other, _, _) in enumerate(REFUSED):
            assert text.count(rule) == 1, rule
            path = Path(d) / f"refused{i}.module"
            path.write_text(text.replace(rule, other))
            job += f'!(tcalc:compare-generate {json.dumps(str(path))} "Conversion" "Computation" LNil (strategy "WeakHead"))\n'
        out, _ = run(args, job, ".metta")
    got = re.findall(r'^\(tcalc:compare-refused "(.*?)" (.*)\)$', out, re.M)
    if len(got) != len(REFUSED) or any(not g[0].startswith(r[2]) or g[1] != r[3] for g, r in zip(got, REFUSED)):
        raise SystemExit(f"refusals: {got}\n{out[-1500:]}")
    print(f"refusals: {len(got)} of {len(REFUSED)} name the rule and say what is missing")


def unfoldings(args):
    """id = \\x. x, then other = id: unfolding other alone makes the two alike, unfolding id first takes more"""
    text = (MODULES / MEGALODON).with_suffix(".module").read_text()
    atoms = f'(LCons ("defined" (LCons "id" (LCons {json.dumps(MEGALODON_DEFS[0][1])} LNil)))'
    atoms += f' (LCons ("defined" (LCons "other" (LCons {json.dumps(chr(34) + "Named" + chr(34) + "(id)")} LNil))) LNil))'
    with tempfile.TemporaryDirectory() as d:
        job = library(args) + f"(= (the-atoms) {atoms})\n"
        for word in ("later", "earlier"):
            path = Path(d) / f"{word}.module"
            path.write_text(text.replace("Unfold: later;", f"Unfold: {word};"))
            job += ('!(case (gslt:obs-run (tcalc:compare-question (tcalc:compare-generate '
                    f'{json.dumps(str(path))} "Conversion" "Computation" LNil (strategy "WeakHead")) "Tm" (the-atoms) '
                    '"\\"Named\\"(id)" "\\"Named\\"(other)" 100000)) (((Ran $out $f $h) (unfolded '
                    '(gslt:length (gslt:obs-atoms-of wait-left $out)) (gslt:length (gslt:obs-atoms-of wait-right $out)) '
                    '(gslt:obs-atoms-of verdict $out))) ($o $o)))\n')
        out, _ = run(args, job, ".metta")
    got = re.findall(r"^\(unfolded (\d+) (\d+) \(LCons \(verdict (\w+)\) LNil\)\)$", out, re.M)
    if got != [("0", "1", "yes"), ("1", "2", "yes")]:
        raise SystemExit(f"the order of unfolding: {got}\n{out[-1500:]}")
    print("the author's word decides which name unfolds first (1 unfolding later first, 3 earlier first), not the answer")


def ranked_entries(args):
    """Lists can retain sparse or equal ranks from a kernel environment."""
    term = json.dumps(MEGALODON_DEFS[0][1])
    other = json.dumps('"Named"(id)')
    rhs = json.dumps('"Named"(other)')
    job = library(args) + f'(= (ranked-comparison) {generate(MEGALODON)})\n'
    expected = []
    for label, left, right, waits in [
        ("sparse", "7", "99", (0, 1)), ("reverse-rank", "99", "7", (1, 2)),
        ("equal-rank", "7", "7", (1, 2)), ("largest-rank", "7", "9223372036854775807", (0, 1)),
        ("ordinal-after-explicit", "7", "", (1, 2)),
    ]:
        atoms = (f'(LCons ("defined" {left} (LCons "id" (LCons {term} LNil))) '
                 f'(LCons ("defined" {right} (LCons "other" (LCons {other} LNil))) LNil))')
        job += (f'!(case (gslt:obs-run (tcalc:compare-question (ranked-comparison) "Tm" {atoms} '
                f'{other} {rhs} 1000)) '
                f'(((Ran $out $f $h) (rank-case "{label}" (gslt:length (gslt:obs-atoms-of wait-left $out)) '
                '(gslt:length (gslt:obs-atoms-of wait-right $out)) (gslt:obs-atoms-of verdict $out))) ($o $o)))\n')
        expected.append((label, str(waits[0]), str(waits[1]), "yes"))
    bad = ["-1", "1.0", "1.5", "9223372036854775808", '"7"']
    for rank in bad:
        job += (f'!(tcalc:compare-with (ranked-comparison) "Tm" (LCons ("defined" {rank} '
                f'(LCons "id" (LCons {term} LNil))) LNil) {json.dumps(P)} {json.dumps(Q)} 200)\n')
    out, _ = run(args, job, ".metta")
    got = re.findall(r'^\(rank-case "([^"]+)" (\d+) (\d+) \(LCons \(verdict (\w+)\) LNil\)\)$', out, re.M)
    refused = re.findall(r'^\(tcalc:compare-refused "a declaration rank must be a nonnegative signed 64-bit integer" '
                         r'\("defined" (.+)\)\)$', out, re.M)
    if got != expected or refused != bad:
        raise SystemExit(f"ranked tables: {got}, refusals {refused}\n{out[-1500:]}")
    print(f"declaration ranks: {len(got)} sparse, mixed or tied observations; {len(bad)} invalid ranks refused")


def nonlinear_tables():
    text = (MODULES / (PAIRS + ".module")).read_text()
    decl = '"Named" . name:Name |- name : Tm;'
    alias = '"Alias" . left:Tm, right:Tm |- "alias" left right : Tm;'
    base = text.replace(decl, decl + "\n      " + alias)
    return [(label, base.replace(UNFOLD, rule)) for label, rule in [
        ("repeated-key", '"Unfold" . x:Tm, z:Tm | "defined"(x, x, z) |- "Alias"(x, x) ~> z;'),
        ("result-is-key", '"Unfold" . x:Tm, y:Tm | "defined"(x, y, x) |- "Alias"(x, y) ~> x;'),
    ]]


def table_entries(args):
    """Check the ordered table selected for a waiting head through the public question loader."""
    def cons(values):
        tail = "LNil"
        for value in reversed(values):
            tail = f"(LCons {value} {tail})"
        return tail

    name, p, q = ('"Named"(d)', '"Named"(p)', '"Named"(q)')
    first, other = ("defined", ["d", p]), ("fallback", ["d", q])
    checks = [
        ("other-relation", [("unrelated", ["d", p])], name, p, "no"),
        ("too-many-fields", [("defined", ["d", p, q])], name, p, "no"),
        ("no-body", [("defined", ["d"])], name, p, "no"),
        ("first-body", [first, ("defined", ["d", q])], name, q, "no"),
        ("duplicate", [first, first], name, p, "yes"),
        ("reversed", [("defined", ["d", q]), first], name, q, "yes"),
        ("primary-over-fallback", [other, first], name, q, "no"),
        ("fallback", [other], name, q, "yes"),
        ("shared-table", [other, first], '"Alias"(d)', q, "yes"),
        ("different-constructors", [other, first], name, '"Alias"(d)', "no"),
        ("alias-of-unmentioned-definition", [("defined", ["e", q]), ("defined", ["d", '"Named"(e)'])],
         name, q, "yes"),
    ]
    text = (MODULES / (MEGALODON + ".module")).read_text()
    decl = '"Named" . name:Name |- name : Tm;'
    assert text.count(decl) == text.count(UNFOLD) == text.count("Unfold: later;") == 1
    text = text.replace(decl, decl + '\n      ' + decl.replace('"Named"', '"Alias"'))
    fallback = UNFOLD.replace('"Unfold"', '"Backup"').replace('"defined"', '"fallback"')
    text = text.replace(UNFOLD, UNFOLD + '\n      ' + fallback + '\n      ' +
                        fallback.replace('"Backup"', '"AliasUnfold"').replace('"Named"', '"Alias"'))
    text = text.replace("Unfold: later;", "Unfold: later; Backup: later; AliasUnfold: later;")
    with tempfile.TemporaryDirectory() as d:
        path = Path(d) / "MultipleTables.module"
        path.write_text(text)
        job = library(args) + (f'(= (comparison-under-test) (tcalc:compare-generate {json.dumps(str(path))} '
                               '"Conversion" "Computation" LNil (strategy "WeakHead")))\n')
        for label, rows, left, right, _ in checks:
            facts = cons([f"({json.dumps(table)} {cons(list(map(json.dumps, fields)))})" for table, fields in rows])
            job += (f'!(table-case {json.dumps(label)} (tcalc:compare-with (comparison-under-test) "Tm" '
                    f'{facts} {json.dumps(left)} {json.dumps(right)} 1000))\n')
        for label, invalid in nonlinear_tables():
            bad = Path(d) / (label + ".module")
            bad.write_text(invalid)
            job += (f'!(tcalc:compare-generate {json.dumps(str(bad))} "Conversion" "Computation" LNil '
                    '(strategy "WeakHead"))\n')
        out, _ = run(args, job, ".metta")
    got = re.findall(r'^\(table-case "([^"]+)" \(compared (yes|no)\)\)$', out, re.M)
    expected = [(label, answer) for label, _, _, _, answer in checks]
    if got != expected:
        raise SystemExit(f"table entries: expected {expected}, got {got}\n{out[-1800:]}")
    if out.count('(tcalc:compare-refused "table lookup needs distinct key variables and a separate result variable" '
                 '("Conversion" "Unfold"))') != 2:
        raise SystemExit(f"a nonlinear table declaration passed: {out[-1000:]}")
    print(f"table entries: {len(got)} keyed questions; repeated key and repeated result refused")


# ---- captured questions ----
def read(path):
    docs, nodes, defs = {}, {}, []
    for line in open(path):
        p = line.split()
        if not p or p[0] == "#" or line.startswith("#"):
            continue
        if p[0] == "doc":
            here = docs.setdefault(p[1], [])
        elif p[0] == "n":
            nodes[int(p[1])] = p[2:]
        elif p[0] == "d":
            defs.append(tuple(map(int, p[1:])))
        else:
            here.append((nodes, defs, int(p[1]), int(p[2]), p[3]))
            nodes, defs = {}, []
    return docs


KIDS = {">": 2, "A": 2, "I": 2, "L": 2, "F": 2, "a": 2, "P": 1, "l": 1, "f": 1}


def mix(p, q):
    nodes, off = dict(p[0]), max(p[0]) + 1
    for i, v in q[0].items():
        nodes[i + off] = [v[0]] + [str(int(x) + off) if j < KIDS.get(v[0], 0) else x for j, x in enumerate(v[1:])]
    defs = {d[0]: d for d in p[1]}
    for n, place, ty, body in q[1]:
        defs.setdefault(n, (n, place, ty + off, body + off))
    return nodes, list(defs.values()), p[2], q[3] + off, "?"


def unary(n, s, z):
    return f"({s} " * n + z + ")" * n


def cells(xs):
    out = "nil"
    for x in reversed(xs):
        out = f"(cell {x} {out})"
    return out


def derived_terms(nodes, name_atom=lambda n: f"c{n}", index_atom=lambda n: f"i{n}"):
    """a term in the presentation's own syntax: term and type binders share one index space"""
    memo = {}

    def place(ctx, kind, i):
        same = [p for p, k in enumerate(ctx) if k == kind]
        beyond = len(ctx) + 2 * (i - len(same)) + (kind == "t")
        return unary(same[i] if i < len(same) else beyond, "s", "z")

    def go(i, ctx=()):
        if (i, ctx) not in memo:
            t, *a = nodes[i]
            kid = lambda j, c=ctx: go(int(a[j]), c)
            ap = lambda c, *xs: f'(ap "{c}" {cells(xs)})'
            under = lambda j, kind: f"(lam none {kid(j, (kind,) + ctx)})"
            memo[i, ctx] = {
                "v": lambda: f"(bv {place(ctx, 't', int(a[0]))})", "o": lambda: ap("Prop"),
                "b": lambda: ap("Base", f"(fv {index_atom(a[0])})"), ">": lambda: ap("Arr", kid(0), kid(1)),
                "P": lambda: ap("Forall", under(0, "t")), "D": lambda: f"(bv {place(ctx, 'm', int(a[0]))})",
                "R": lambda: ap("Prim", f"(fv {index_atom(a[0])})"), "N": lambda: ap("Named", f"(fv {name_atom(a[0])})"),
                "A": lambda: ap("App", kid(0), kid(1)), "I": lambda: ap("Imp", kid(0), kid(1)),
                "L": lambda: ap("Lam", kid(0), under(1, "m")), "F": lambda: ap("All", kid(0), under(1, "m")),
                "a": lambda: ap("TypeApp", kid(0), kid(1)), "l": lambda: ap("TypeLam", under(0, "t")),
                "f": lambda: ap("TypeAll", under(0, "t"))}[t]()
        return memo[i, ctx]
    return go


def ask_derived(args, program, question):
    nodes, defs, left, right, _ = question
    term, known = derived_terms(nodes), {d[0] for d in defs}
    facts = [f'(holds "defined" {i} {cells([f"(fv c{d[0]})", term(d[3])])})'
             for i, d in enumerate(sorted(defs, key=lambda d: d[1]))]
    facts += [f'(entry (ap "Named" (cell (fv c{n}) nil)) none)'
              for n in sorted({v[1] for v in nodes.values() if v[0] == "N"}) if int(n) not in known]
    pair = f'"Tm" {term(left)} {term(right)}'
    text = "\n".join([program, "(halt (verdict yes))", "(halt (verdict no))", *facts, f"(question {pair})",
                      f"(compare {pair})", ""])
    out, seconds = run(args, text, ".tcalc", ["--lang", "tcalc", "--profile", "budget=1000000"])
    answer = set(re.findall(r"\(verdict (yes|no)\)", out))
    return answer.pop() if len(answer) == 1 else "none", steps(out), seconds


def module_terms(nodes):
    memo = {}

    def name(i):
        bits = []
        while i:
            bits.append("i" if i & 1 else "o")
            i >>= 1
        out = "(nm.nil)"
        for b in reversed(bits):
            out = f"(nm.{b} {out})"
        return out

    def go(i):
        if i not in memo:
            t, *a = nodes[i]
            nat = lambda: unary(int(a[0]), "nat.s", "(nat.z)")
            head = {"v": "Tp.var", "o": "Tp.prop", "b": "Tp.base", ">": "Tp.arr", "P": "Tp.all", "D": "Tm.db",
                    "R": "Tm.prim", "N": "Tm.named", "A": "Tm.app", "I": "Tm.imp", "L": "Tm.lam", "F": "Tm.all",
                    "a": "Tm.typeApp", "l": "Tm.typeLam", "f": "Tm.typeAll"}[t]
            args = [] if t == "o" else [nat()] if t in "vbDR" else [name(int(a[0]))] if t == "N" else [go(int(x)) for x in a]
            memo[i] = "(" + " ".join([head, *args]) + ")"
        return memo[i]
    return go


def ask_module(args, kernel, question):
    nodes, defs, left, right, _ = question
    term, root = module_terms(nodes), {}
    ranks = {p: i for i, p in enumerate(sorted(d[1] for d in defs))}
    for n, place, ty, body in defs:
        at = root
        while n:
            at, n = at.setdefault(n & 1, {}), n >> 1
        at["entry"] = f"(te.def {term(ty)} {term(body)}) {unary(ranks[place], 'nat.s', '(nat.z)')}"

    def trie(at):
        return f"(tt.node {at.get('entry', '(te.absent) (nat.z)')} {trie(at[0]) if 0 in at else '(tt.nil)'} " \
               f"{trie(at[1]) if 1 in at else '(tt.nil)'})"
    call = f"(conv.lazy {trie(root)} {term(left)} {term(right)})"
    out, seconds = run(args, f"{kernel}\n(demand {call})\n", ".tcalc", ["--lang", "tcalc", "--profile", "budget=1000000"])
    found = re.search(r"\(value " + re.escape(call) + r" \(bool\.([tf])\)\)", out)
    return {"t": "yes", "f": "no"}[found.group(1)] if found else "none", steps(out), seconds


def steps(out):
    found = re.search(r"\(explored \(states (\d+)\)", out)
    return int(found.group(1)) if found else 0


def middle(xs):
    return sorted(xs)[len(xs) // 2]


def captured(args, program):
    kernel = (checkout(args.cetta) / "tests/tcalc/modules/megalodon_kernel.tcalc").read_text()
    rng, failed, results = random.Random(7), False, {"captured": [], "mixed": []}
    for doc, questions in read(args.questions).items():
        for kind, items in (("captured", questions),
                            ("mixed", [mix(*rng.sample(questions, 2)) for _ in range(args.mixed)] if len(questions) > 1 else [])):
            with ThreadPoolExecutor(args.jobs) as pool:
                got = list(pool.map(lambda q: (ask_derived(args, program, q), ask_module(args, kernel, q)), items))
            bad = [i for i, (q, (d, m)) in enumerate(zip(items, got)) if d[0] != m[0] or q[4] not in ("?", d[0])]
            failed |= bool(bad)
            results[kind] += got
            if items:
                print(f"{doc}: {len(items)} {kind}: {dict(Counter(d[0] for d, _ in got))}"
                      + (f"; DISAGREE at {bad[:10]}" if bad else "; both routes agree"))
    for kind, got in results.items():
        if got:
            print(f"{kind}, derived / module: steps median {middle([d[1] for d, _ in got])} / {middle([m[1] for _, m in got])}"
                  f", total {sum(d[1] for d, _ in got)} / {sum(m[1] for _, m in got)}"
                  f"; milliseconds median {1000 * middle([d[2] for d, _ in got]):.0f} / {1000 * middle([m[2] for _, m in got]):.0f}"
                  f", total {1000 * sum(d[2] for d, _ in got):.0f} / {1000 * sum(m[2] for _, m in got):.0f}")
    if failed:
        raise SystemExit(1)


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("cetta", type=lambda p: Path(p).resolve())
    ap.add_argument("--questions", default=HERE / "tests/comparison/megalodon_questions.txt")
    ap.add_argument("--mixed", type=int, default=10)
    ap.add_argument("--jobs", type=int, default=4)
    ap.add_argument("--timeout", type=float, default=120)
    ap.add_argument("--pin", action="store_true")
    ap.add_argument("--fixture-only", action="store_true", help="compare generated text with the regression fixture")
    options = ap.parse_args()
    if options.fixture_only:
        pinned(options)
        raise SystemExit(0)
    small(options, MEGALODON, MEGALODON_DEFS, MEGALODON_CASES)
    small(options, PAIRS, PAIRS_DEFS, PAIRS_CASES)
    refusals(options)
    unfoldings(options)
    table_entries(options)
    ranked_entries(options)
    captured(options, pinned(options))
