"""Differentials on exact finite laws, physical occurrences and live edits."""
import argparse
from collections import Counter
from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import random
import subprocess

from contracts import (Population, direct, ground, histogram, hist_ground, hist_memo,
                       hist_scan, encounter, memo_walk, focused, contract_edges, pattern)
from experiment import TABLE, Evidence, raw_pairs, select, update, recover, survival
from residuals import demo
from discover import discover, evaluate, machines
from iteration import verify as check_iteration
from identify import verify as check_identification
from memory import verify as check_memory
from menu import verify as check_menus
from paths import verify as check_paths
from ledger import verify as check_ledger
from branch_views import verify as check_branches
from communities import verify as check_communities
from alignment import verify as check_alignment
from contexts import verify as check_contexts
from catalogues import verify as check_catalogues
from witness_messages import verify as check_messages

HERE = Path(__file__).resolve().parent


def expect(got, expected):
    if got != expected:
        raise AssertionError((got, expected))


def check_counts():
    rng = random.Random(1997)
    for k in range(8):
        for d in range(k+2):
            h = hist_ground(k,d)
            for method in (hist_scan, hist_memo, histogram):
                expect(method(k,d), h)
            expect(sum(h), 2**(2*k-min(k,d)))
            expect(h[-1] / Q(sum(h)), survival(k,d))
            if d <= k:
                words = Counter(raw_pairs(k,d))
                prior = Evidence.empty(k)
                score = Q(1)
                for _ in range(5):
                    a,b = rng.randrange(2**k), rng.randrange(2**k)
                    prior = prior.observe(a,b)
                    score *= Q(words[a,b], words.total())
                    expect(prior.likelihood(d), score)
        weights = [rng.randrange(1,10) for _ in range(k+1)]
        dist = [Q(w,sum(weights)) for w in weights]
        s = [sum(w*survival(i,d) for d,w in enumerate(dist)) for i in range(k+1)]
        expect(recover(s),dist)
    for n in (1,2,4,8):
        p = Population(n)
        w = [1]*n
        for pin in (False,True):
            expect(p.query(pin),ground(w,pin))
        for _ in range(12):
            i = rng.randrange(n)
            w[i] = rng.randrange(5)
            p.change(i,w[i])
            for pin in (False,True):
                expect(p.query(pin),ground(w,pin))
    for n in (8,256):
        for pin, size in [(False,15),(True,52)]:
            table = direct(n,pin)
            expect(len(table),size)
            expect(sum(table.values()),n**4)
            # Selecting a representative without pinning zero gives n**4.
            expect(sum(m for p,m in table.items() if p[0] == -1), n**3 if pin else 0)
    expect(pattern((7,3,7,5),False),pattern((0,2,0,1),False))
    for n in range(1,15):
        graph = [[rng.randrange(n) for _ in range(rng.randrange(15))] for _ in range(n)]
        allowed = {i for i in range(n) if rng.getrandbits(1)}
        for x in range(n):
            count = len(list(encounter(graph,allowed,x)))
            for method in (memo_walk,focused,contract_edges):
                expect(method(graph,allowed,x),count)
    # Same degree colouring, different triangular queries.
    cycle = [[(i-1)%6,(i+1)%6] for i in range(6)]
    triangles = [[j for j in range(6) if j//3==i//3 and i!=j] for i in range(6)]
    expect([focused(g,set(range(6)),0) for g in (cycle,triangles)], [0,2])


def check_worlds():
    prior = dict.fromkeys(TABLE, Q(1,2))
    expect(select(TABLE,1),None)
    expect(select(TABLE,2),2)
    expect(update(TABLE,prior,"00")["early"],Q(2,3))
    expect(update(TABLE,prior,"01")["early"],0)
    expect(update(TABLE,prior,"02"),None)
    expect([bool(v) for _,v in demo()], [False,True,False])

def partition(world):
    """Independent fixed-point reference using block masses, not a basis."""
    blocks = dict.fromkeys(next(iter(world.values())), 0)
    while True:
        identifiers = {}
        refined = {}
        for s in blocks:
            row = []
            for table in world.values():
                counts = Counter((o,blocks[t]) for o,t in table[s])
                row.append(tuple(sorted((k,Q(v,len(table[s]))) for k,v in counts.items())))
            refined[s] = identifiers.setdefault((blocks[s],tuple(row)),len(identifiers))
        if blocks == refined:
            return refined
        blocks = refined


def check_discovery():
    w = machines()
    expect(discover(w,"early","late"),(None,4))
    tree,_ = discover(w,"early","late",True)
    expect([evaluate(w,s,tree) for s in ("early","late")],[Q(1,2),Q(1,4)])
    rng = random.Random(37)
    for n in range(2,7):
        for _ in range(24):
            w = {a:{s:tuple((rng.randrange(2),rng.randrange(n))
                            for _ in range(rng.randint(1,3))) for s in range(n)}
                 for a in range(2)}
            classes = partition(w)
            for target in range(1,n):
                tree,_ = discover(w,0,target,True)
                expect(tree is None,classes[0] == classes[target])
                if tree is not None:
                    expect(evaluate(w,0,tree) != evaluate(w,target,tree),True)


def run_lines(binary, language, profile, name, *, source=None):
    path = Path(binary).resolve()
    target = [str(HERE / (name+".metta"))] if source is None else ["-e", source]
    result = subprocess.run([str(path), "--lang", language, "--profile", profile, *target],
                            cwd=path.parent, text=True, capture_output=True, timeout=60)
    if result.returncode:
        raise RuntimeError(f"{name} ({profile}) exited {result.returncode}: {result.stderr[-500:]}")
    return result.stdout.splitlines()


def runner(binary, language, profile, name, *, source=None):
    """These fixtures contain no embedded commas or strings."""
    words = run_lines(binary, language, profile, name, source=source)
    for word in words:
        if not (word.startswith("[") and word.endswith("]")):
            raise ValueError(word)
    return [Counter(word[1:-1].split(", ") if word != "[]" else []) for word in words]


def check_entered_work(binary):
    """Compare one retained PeTTa handle to two calls that each read at entry."""
    program = (HERE / "live-work.metta").read_text()
    edit = "(add-atom &self (= (tag blue) new))"
    take = "(work-take $h 1)"
    drain = "(work-take $h 10)"
    for token in (edit, take, drain):
        expect(program.count(token), 1)
    original = ["first", "second"]
    edits = [
        (edit, original + ["new"]),
        (edit.replace("new", "first"), original + ["first"]),
        ("(remove-atom &self (= (tag blue) second))", ["first"]),
        (edit.replace("blue", "red"), original),
    ]
    def bag(values):
        return "(" + " ".join(values) + ")"

    checked = 0
    for change, current in edits:
        for n in range(6):
            # The release boundary is after n answers, not n operator steps.
            entered = min(2, (n + 1) // 2)
            all_answers = original * entered + current * (2 - entered)
            status = "complete" if n > 4 else "more-possible"
            effects = ["(enter 0)", "(enter 1)"]
            effects.insert(entered, "revise")
            source = program.replace(edit, change).replace(take, f"(work-take $h {n})")
            words = run_lines(binary, "petta", "extended", "live-work", source=source)
            expect(words, effects + ["true", f"(pair (taken {bag(all_answers[:n])} {status}) "
                                     f"(taken {bag(all_answers[n:])} complete))", bag(current)])
            checked += 1
    # Insufficient work yields no answers yet. Both calls run after revision.
    source = program.replace(take, f"(let $b (work-budget $h 1) {take})").replace(
        drain, f"(let $b (work-budget $h 100000) {drain})")
    after = edits[0][1]
    expect(run_lines(binary, "petta", "extended", "live-work", source=source),
           ["revise", "(enter 0)", "(enter 1)", "true",
            f"(pair (taken () paused) (taken {bag(after * 2)} complete))", bag(after)])
    # Cancelling after the first result must not enter the other call.
    expect(run_lines(binary, "petta", "extended", "live-work",
                     source=program.replace(drain, "(work-cancel $h)")),
           ["(enter 0)", "revise", "true", "(pair (taken (first) more-possible) ())", bag(after)])
    return checked + 2


def signal_sweep(binary, profile):
    """Run the actual scanner and callbacks. Only initialization and calls vary."""
    definitions, sep, _ = (HERE / "first-signal.metta").read_text().partition("!(scan 0")
    if not sep or "(= (unshared " not in definitions:
        raise ValueError("first-signal definitions must precede the example calls")
    words = list(product(range(2), repeat=4))
    cases = 0
    for archive in words:
        program = [line for line in definitions.splitlines()
                   if not line.startswith("!(add-atom &archive ")]
        program.extend(f"!(add-atom &archive (Signal {i} {v}))" for i, v in enumerate(archive))
        expected = ["()"] * 8
        labels = ["initialization"] * 8
        for sample, budget, callback in product(words, range(5), ("confirm", "unshared")):
            cell = "(Full (Bits " + " ".join(map(str, sample)) + "))"
            program.extend((f"!(count (transform &sample (take $old) {cell}))",
                            f"!(scan 0 {budget} (lam ({callback} (idx 0))))",
                            "!(get-atoms &sample)"))
            first = next((i for i in range(budget) if archive[i]), None)
            if first is None:
                reply, final = "pending", cell
            else:
                a = sample[first]
                b = a if callback == "confirm" else 0
                status = "Confirmed" if a == b else "Mismatch"
                reply = f"({status} {first} {a} {b})"
                final = f"(Used {first} {a})"
            expected.extend(("1", reply, final))
            labels.extend([(sample, budget, callback)] * 3)
            cases += 1
        actual = runner(binary, "tmetta", profile, "first-signal", source="\n".join(program))
        expect(len(actual), len(expected))
        for label, got, want in zip(labels, actual, expected):
            if got != Counter([want]):
                raise AssertionError((profile, archive, label, got, want))
    return cases


def intervention_sweep(binary, profile):
    """Predict all four histories algebraically, then check the program's state transitions."""
    definitions, sep, _ = (HERE / "intervention.metta").read_text().partition("!(count ")
    if not sep or "(= (discover " not in definitions:
        raise ValueError("intervention definitions must precede the example calls")
    total = 0
    for n in range(8):
        source = [definitions]
        checks = []
        for word in product("AB", repeat=n):
            plan = "stop"
            for action in reversed(word):
                plan = f"(Then {action} {plan})"
            # The parity of preceding B probes determines the expected A.
            clocks = [word[:i].count("B") % 2 for i in range(n)]
            colours = {p for op, p in zip(word, clocks) if op == "A"}
            for mode in ("quiet", "flip"):
                source.append(f"!(outcomes {plan} {mode})")
                bag = Counter()
                for a, b in product(range(2), repeat=2):
                    tape = "end"
                    for op, phase in reversed(list(zip(word, clocks))):
                        bit = b if op == "B" else a ^ (phase if mode == "flip" else 0)
                        tape = f"(Saw {bit} {tape})"
                    bag[tape] += 1
                checks.append((plan, mode, bag))
            separated = len(colours) == 2
            expect(checks[-1][-1] != checks[-2][-1], separated)
            source.append(f"!(count (reify (difference {plan})))")
            checks.append((plan, "difference", Counter(["4" if separated else "0"])))
            total += 1
        init, *out = runner(binary, "tmetta", profile, "intervention", source="\n".join(source))
        expect(init, Counter(["()"]))
        expect(len(out), len(checks))
        for got, (plan, mode, want) in zip(out, checks):
            if got != want:
                raise AssertionError((profile, plan, mode, got, want))
    return total


def publication_sweep(binary, profile):
    """Truth-table projection independent of solving the two agents' equations."""
    definitions, sep, _ = (HERE / "feedback.metta").read_text().partition("!(let* ")
    if not sep or "(= (publish " not in definitions:
        raise ValueError("observer definitions must precede the example calls")
    source = [definitions]
    checks = []
    for row in product(range(2), repeat=4):
        table = "(Table " + " ".join(map(str, row)) + ")"
        for view, x, report in product(("full", "first"), range(2), range(2)):
            answers = {row[2*x+y] for y in range(2)
                       if (y if view == "full" else x*y) == report}
            verdict = "inconsistent" if not answers else "undetermined"
            if len(answers) == 1:
                verdict = f"(Settled {min(answers)})"
            public = f"!(publish {view} {table} {x} {report})"
            private = (f"!(verdict (duo {view} (lam (test {table} (idx 0)))) "
                       f"(Report {x} {report}) (lam (left (idx 0))))")
            source.extend([public, private])
            checks.extend([(public, verdict),
                           (private, "undetermined" if answers else "inconsistent")])
    init, *out = runner(binary, "tmetta", profile, "feedback", source="\n".join(source))
    expect(init, Counter(["()"]))
    expect(len(out), len(checks))
    for got, (question, want) in zip(out, checks):
        if got != Counter([want]):
            raise AssertionError((profile, question, got, want))
    return len(checks)


def selector_sweep(binary, profile):
    """Compare every occurrence, including equal-valued alternatives."""
    program = (HERE / "selector.metta").read_text()
    original = "(= (two) (amb 1 2))"
    expect(program.count(original), 1)
    trials = 0
    for size in range(5):
        for labels in product("12", repeat=size):
            choices = labels[-1] if labels else "(empty)"
            for label in reversed(labels[:-1]):
                choices = f"(amb {label} {choices})"
            trial = program.replace(original, f"(= (two) {choices})")
            if labels:
                trial += "\n!(keep)\n!(renew)\n"
            got = runner(binary, "tmetta", profile, "selector", source=trial)
            diagonal = [f"(Pair {x} {x})" for x in labels]
            square = [f"(Pair {x} {y})" for x, y in product(labels, repeat=2)]
            policies = [diagonal, square]
            keep = Counter(f"(Sessions {a} {b})" for ps in policies for a, b in product(ps, repeat=2))
            renew = Counter(f"(Sessions {a} {b})" for a, b in product(diagonal + square, repeat=2))
            counts = [Counter([str(keep.total())]), Counter([str(renew.total())])]
            if labels:
                expect(got[:3], list(map(Counter, [diagonal, square, diagonal + square])))
                expect(got[-6:], [Counter(square), Counter(diagonal), *counts, keep, renew])
            else:
                # An empty top-level generator need not print a result line.
                expect(got[-2:], counts)
            trials += 1
    return trials


def check_tmetta(binary, profile):
    def compare(name, expected):
        expect(runner(binary, "tmetta", profile, name), list(map(Counter,expected)))

    bits = ["0","1"]
    pairs = [f"(Pair {x} {y})" for x,y in product(bits, repeat=2)]
    diag = pairs[::3]
    rows = [f"(Observed two {x} (EarlyMass {'4 6' if x in diag else '0 2'}))" for x in pairs]
    entry = ["(entry e1 two (Pair 0 0) (EarlyMass 4 6))"]
    compare("scientist", [["()"]]*9 + [bits,bits,diag,pairs,["two"],rows,["anomaly"],
            ["()"],entry,["1"],["1"],["indistinguishable"],["(EarlyMass 4 8)"],entry,diag,pairs])
    compare("literal-edits", [["()"], ["absent"], ["()"], ["()"], ["2"], ["found-x"],
                              ["1"], ["found-y"], ["0"], ["()"], ["pending"], ["1"], ["()"], ["0"]])
    choices = [f"(Pair {x} {y})" for x, y in product((1, 2), repeat=2)]
    shared = choices[::3]
    compare("selector", [shared, choices, shared + choices, ["(Pair red red)"], ["red"],
                         ["(Pair blue blue)"], ["red"], ["(Pair blue green)"], ["green"], ["red"],
                         ["(Report (Answer red red) (Method red blue))"],
                         choices, shared, ["20"], ["36"]])
    compare("residuals", [["()"],["(Result red red blue blue red (Pair 1 red))"],
            ["(Advance 0 blue (Yield 1 green done) (Yield 0 green second))"],["Exhausted"]])
    compare("shadows", [["(Mass 8 32)"]]*4 + [["(Mass 1024 1048576)"]])
    def log(a, b, c):
        return f"(Saw {a} (Saw {b} (Saw {c} end)))"
    quiet = [log(a, b, a) for a,b in product(range(2),repeat=2)]
    invasive = [log(a, b, 1-a) for a,b in product(range(2),repeat=2)]
    compare("intervention", [["()"], ["0"], ["0"], ["(Then A (Then B (Then A stop)))"],
                             quiet, invasive, ["0"], ["no"]*4, ["yes"]*4])
    compare("first-signal", [["()"]]*8 + [["pending"], ["(Full (Bits 1 0 1 0))"],
                           ["(Confirmed 2 1 1)"], ["(Used 2 1)"], ["1"],
                           ["(Mismatch 2 1 0)"], ["(Used 2 1)"]])
    compare("feedback", [["()"], ["(Rounds (Pair 0 1) (Pair 1 0) (Pair 0 1))"],
                        ["(Pair 1 1)"], ["(Settled 1)"], ["(Settled 0)"],
                        ["(Pair 0 1)", "(Pair 1 0)"], ["undetermined"],
                        ["(Settled 1)"], ["inconsistent"],
                        ["(Revision (Settled 1) (Settled 0) (Settled 1))"], ["0"], ["1"],
                        ["(Settled 0)"], ["undetermined"], ["(Settled 0)"], ["(Settled 1)"],
                        ["inconsistent"]])


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tmetta", help="CeTTa executable supporting tmetta and its library")
    parser.add_argument("--he", help="CeTTa executable supporting HE DTT")
    parser.add_argument("--petta", help="CeTTa executable with the extended PeTTa work library")
    parser.add_argument("--sweep", action="store_true",
                        help="selector multiplicity, four-bit scans, A/B plans and two-bit public tests")
    args = parser.parse_args()
    if args.sweep and not args.tmetta:
        parser.error("--sweep requires --tmetta")
    check_counts()
    check_worlds()
    check_discovery()
    expect(check_iteration(), 16739)
    expect(check_identification(), 1430)
    expect(check_memory(), True)
    expect(check_menus(), 2500)
    expect(check_paths(), (1669, 74954))
    expect(check_ledger(), 49152)
    expect(check_branches(), (404, 128, 106, 11))
    expect(check_communities(), True)
    expect(check_alignment(), True)
    expect(check_contexts(), True)
    expect(check_catalogues(), 575)
    expect(check_messages(), 2560)
    print("Exact laws, replay, orbit and edit controls passed")
    if args.tmetta:
        for mode in ("native","eager"):
            check_tmetta(args.tmetta,mode)
            print("tMeTTa",mode,"passed")
            if args.sweep:
                print("Selector cases", mode, selector_sweep(args.tmetta, mode))
                print("Scanner cases", mode, signal_sweep(args.tmetta, mode))
                print("Intervention plans", mode, intervention_sweep(args.tmetta, mode))
                print("Publication queries", mode, publication_sweep(args.tmetta, mode))
    if args.petta:
        print("PeTTa live work cases:", check_entered_work(args.petta))
    if args.he:
        expect(runner(args.he,"he","he-dtt","general"),
               [Counter(xs) for xs in (["%Undefined%"],[],["%Undefined%"],["(P B)"])])
        print("HE DTT passed")
