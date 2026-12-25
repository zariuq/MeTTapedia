"""Run every Relay and tcalc client of this folder and check what each must say.

  python3 -I -B test_relay_all.py --cetta CETTA [--receipts DIR]

Static checks of readout.metta: no import, and every defined name starts with readout:. Then the clients,
each in its own process with a timeout: observer, external, observer_ev, the hygiene clients, the tcalc
cover theory, its scope tests and its stale variant. Each expectation is a fragment that must appear in the
line with the given tag. The gate has its own runner, test_gate_relay.py. The adapters are tested with
names that would arrive as other names.
"""
import json, tempfile, argparse, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
from to_metta import Outside, certificate
FAILS = []


def expect(name, ok, detail=""):
    print("ok  " if ok else "FAIL", name, "" if ok else detail[:300])
    if not ok:
        FAILS.append(name)


def run(cetta, args, receipts, name):
    p = subprocess.run([cetta, *args], cwd=HERE, capture_output=True, text=True, timeout=300)
    if name == "hygiene_collision":
        if p.returncode != 1 or p.stdout or "(ModuleOwnsName readout::member)" not in p.stderr:
            raise RuntimeError(f"expected a sealed-head refusal, got {p!r}")
        return p.stderr
    out = p.stdout
    if p.returncode or not out.strip() or "[(Error " in out:
        raise RuntimeError(f"{name}: exit {p.returncode}: {p.stderr[-500:]} {out[-500:]}")
    if receipts:
        (receipts / f"{name}.txt").write_text(out)
    return out


def tool(script, *args):
    return subprocess.run([sys.executable, "-I", "-B", script, *map(str, args)], cwd=HERE, capture_output=True, text=True)


def adapters(cetta, receipts):
    """What the adapters must refuse or keep apart."""
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)

        def problem(*clauses):  # without clauses an empty file
            (d / "p.p").write_text("".join(f"cnf(c{i}, axiom, ( {c} )).\n" for i, c in enumerate(clauses)))
            return d / "p.p"

        def theory(split, atom, *clauses):
            p = problem(*clauses)
            tool("../make_cover.py", p, d / "r.json", "--split", *split)
            return tool("cover_to_tcalc.py", p, d / "r.json", "--atom", atom, "--query", atom)

        def refused(data):
            try:
                certificate(data)
                return False
            except Outside:
                return True
        got = [tool("to_metta.py", problem(c), "--name", "prog").returncode != 0 for c in
               ("p(a) | q(a)", "a = b", "p(a) | ~q(a,p)", "p(quote(a))", "p('A b')", "p(a) | ~q(X)")]
        got.insert(0, tool("to_metta.py", problem(), "--name", "prog").returncode != 0)
        expect("adapter: refused are an empty file, two positive literals, an equation, a name with two uses, a word that "
               "the engine evaluates, a name in quotes", got == [True] * 6 + [False], str(got))
        one = {"states": ["{a_b}"], "delta": [["c", [], "{a_b}"]], "accept": {"p": [["{a_b}"]]}, "reps": {"{a_b}": "c"}}
        got = [refused(one), refused({**one, "delta": [["$c0", [], "{a_b}"]]}), refused({**one, "states": ["{a_b}", "{a,b}"]})]
        expect("adapter: refused are the added constant $c0 and two states with one name", got == [False, True, True], str(got))
        expect("adapter: XA and Xa stay two variables", "(p (Var xA) (Var xa))" in tool("to_metta.py", problem("p(XA,Xa)"), "--name", "prog").stdout)
        (d / "units").write_text("cnf(a, plain, ( f(XA,Xa) = XA )).\n")
        (d / "clash").write_text("cnf(a, plain, ( f(a,a) = a )).\ncnf(b, plain, ( f(a) = a )).\n")
        got = tool("to_observe.py", d / "units", "u").stdout, tool("to_observe.py", d / "clash", "u")
        expect("adapter: the same for unit equations, and a symbol with two arities is refused",
               "(eq (f $xA $xa) $xA)" in got[0] and got[1].returncode != 0 and not got[1].stdout, str(got))
        # fire holds in the branch where a and b are true and not in the branch where a_and_b is
        twins = theory(("a", "b", "a_and_b"), "fire", "a | a_and_b", "b | a_and_b", "~a | ~a_and_b", "~b | ~a_and_b", "fire | ~a", "q(z)")
        rule = theory(("go_by", "go_on"), "cases", "go_by | go_on", "~go_by | ~go_on", "cases | ~go_by", "cases | ~go_on", "q(z)")
        expect("generated theory: refused are two branches with one name and a fact with the name of the rule by-cases",
               [(t.returncode, t.stdout) for t in (twins, rule)] == [(1, "")] * 2, twins.stdout[-200:] + rule.stdout[-200:])
        hole = theory(("left", "right"), "q(b)", "left | right", "~left | ~right", "q(b) | ~left", "q(b) | ~right")
        (d / "hole.tcalc").write_text(hole.stdout)
        out = run(cetta, ["--lang", "tcalc", str(d / "hole.tcalc")], receipts, "hole-tcalc")
        expect("generated theory: the hole b. does not capture a constant b", "(queried entailed answered)" in out, out[-200:])


EXPECT = {
    "observer.metta": [("Closed", "(Closed Closed)"), ("Even2", "(Answer Holds (By r1))"),
                       ("WithdrawR1", "(Answer Holds (By r2))"), ("WithdrawBoth", "(NoClaim (Insufficient NoReport))"),
                       ("PolicyBoth", "(AskForEvidence"), ("Fire", "(Answer Fails (By a1))"),
                       ("FireAll", "(Answer NotEntailed (By a2))"), ("Stale", "(Reopen ((a3 (Invalid (NotClosed odd_zero"),
                       ("Fire2", "(Release Holds (By d1))"), ("Pair11", "(Answer Holds (By d2))"),
                       ("Histories", "Closed (NotClosed odd_zero"), ("Reuse", "(Answer Holds (By r3))"),
                       ("Refined", "(Answer Fails (By a5))"), ("Forged", "(Invalid (Derivation (Head odd_step)))")],
    "external.metta": [("HG", "(Different h g)"), ("Compose", "(Equal (compose a h))"), ("Domains", "(Equal (domain b))"),
                       ("WithPremise", "(NotEntailed (Countermodel Designated) (Because (ModelOf CAT001-2)))"),
                       ("Withdrawn", "(FailsIn Designated)"), ("Fuel", "(NoClaim (Undetermined OutOfFuel))")],
    "observer_ev.metta": [("Support", "(Either (Given r1) (Given r2))"), ("Ways", "(Ways 2)"),
                          ("AfterR1", "(AfterR1 True 1)"), ("AfterBoth", "(AfterBoth False)"), ("SelfTest", "(SelfTest Ok)")],
    "hygiene_blank.metta": [("SelfTest", "(SelfTest Ok)"), ("Adapter", "(Adapter (readout-ev:support q ()))"),
                            ("Evidence", "(Evidence (ev:holds (Given r1) (r1)))"), ("Memory", "(Memory (memory:states m))")],
    "hygiene_order1.metta": [("Order", "(Order Closed Ok)")],
    "hygiene_order2.metta": [("Order", "(Order Closed Ok)")],
}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipts", type=Path)
    a = ap.parse_args()
    if a.receipts:
        a.receipts.mkdir(parents=True, exist_ok=True)
    text = (HERE / "readout.metta").read_text()
    code = "\n".join(l.split(";", 1)[0] for l in text.splitlines())
    expect("readout.metta imports nothing", "import!" not in code)
    names = set(re.findall(r"^\(= \(([^\s()]+)", code, re.M))
    expect("every name of readout.metta starts with readout:", all(n.startswith("readout:") for n in names),
           str(sorted(n for n in names if not n.startswith("readout:"))))
    adapter = set(re.findall(r"^\(= \(([^\s()]+)", (HERE / "readout_ev.metta").read_text(), re.M))
    expect("every name of the adapter starts with readout-ev:", all(n.startswith("readout-ev:") for n in adapter))
    adapters(a.cetta, a.receipts)
    refusal = run(a.cetta, ["--quiet", "--lang", "relay", "hygiene_collision.metta"],
                  None, "hygiene_collision")
    expect("the module refuses a client definition of readout:member", "ModuleOwnsName" in refusal)
    for client, checks in EXPECT.items():
        out = run(a.cetta, ["--quiet", "--lang", "relay", client], a.receipts, client.replace(".metta", ""))
        lines = {}
        for line in out.splitlines():
            m = re.match(r"\[\((\w+)", line)
            if m:
                lines.setdefault(m[1], line)
        for tag, frag in checks:
            expect(f"{client}: {tag}", frag in lines.get(tag, ""), lines.get(tag, "(no line)"))
    cover = run(a.cetta, ["--lang", "tcalc", "cover.tcalc"], a.receipts, "cover-tcalc")
    q = re.findall(r"\(queried (\w+) (\w+)\)", cover)
    expect("tcalc: fire entailed by cases", q[0] == ("entailed", "answered"), str(q))
    expect("tcalc: the renamed observer too", q[1] == ("entailed", "answered"), str(q))
    expect("tcalc: odd(z) refused", q[2] == ("entailed", "refused"), str(q))
    expect("tcalc: the evidence uses both branches", "a-fire" in cover and "b-fire" in cover and "by-cases" in cover)
    scope = run(a.cetta, ["--lang", "tcalc", "scope.tcalc"], a.receipts, "scope-tcalc")
    s = re.findall(r"\(queried (\w+) (\w+)\)", scope)
    want = [("same", "answered"), ("same", "refused"), ("same", "answered"), ("body", "refused"),
            ("body", "answered"), ("once", "answered"), ("once", "refused")]
    expect("tcalc: capture, alpha, escape, one hole", s == want, str(s))
    stale = run(a.cetta, ["--lang", "tcalc", "cover_stale.tcalc"], a.receipts, "cover-stale-tcalc")
    expect("tcalc: a stale report refuses the conclusion", "(queried entailed refused)" in stale, stale)
    obs = run(a.cetta, ["--quiet", "--lang", "relay", "observe_models.metta"], a.receipts, "observe-models")
    want = ["(Checked (InNormal True))", "(Rejected stale)", "(Checked (InNormal True))", "(Cat002 Undetermined 40)",
            "(Checked (InNormal True))", "(Rejected stale)"]
    got = [l.strip()[1:-1] for l in obs.splitlines() if l.strip().startswith("[")]
    expect("observe: CAT001-2 and CAT002-2 read by Relay's observe (h != g), stale evidence rejected, "
           "undetermined at 40 rounds", got == want, str(got))
    gen = tool("cover_to_tcalc.py", "../examples/routes.p", "../examples/routes-cover.json", "--atom", "fire", "--atom", "odd(z)",
               "--atom", "even(s(z))", "--name", "routes", "--query", "fire", "--query", "odd(z)")
    facts = lambda text: sorted(l for l in text.splitlines() if l.startswith("(infer"))
    expect("generated theory: the facts of the checked report are those of cover.tcalc",
           gen.returncode == 0 and facts(gen.stdout) == facts((HERE / "cover.tcalc").read_text()), gen.stderr[-200:])
    with tempfile.TemporaryDirectory() as tmp:
        theory = Path(tmp) / "cover.tcalc"
        theory.write_text(gen.stdout)
        g = re.findall(r"\(queried (\w+) (\w+)\)", run(a.cetta, ["--lang", "tcalc", str(theory)], a.receipts, "cover-generated-tcalc"))
    expect("generated theory: fire entailed, odd(z) refused", g == [("entailed", "answered"), ("entailed", "refused")], str(g))
    broken = json.loads((HERE.parent / "examples/routes-cover.json").read_text())
    broken["eliminated"] = broken["eliminated"][:1]
    with tempfile.NamedTemporaryFile("w", suffix=".json", delete=False) as f:
        json.dump(broken, f)
    rej = tool("cover_to_tcalc.py", "../examples/routes.p", f.name, "--atom", "fire")
    Path(f.name).unlink()
    expect("generated theory: an overlooked branch writes nothing", rej.returncode == 1 and not rej.stdout, rej.stdout[:80])
    for bad in ("pair(z)", "pair(z,z,z)", "pair(X,z)", "unknown"):
        rej = tool("cover_to_tcalc.py", "../examples/routes.p", "../examples/routes-cover.json",
                   "--atom", bad, "--query", bad)
        expect(f"generated theory: no fact for {bad}", rej.returncode == 1 and not rej.stdout, rej.stderr[:80])
    split = tool("cover_to_tcalc.py", "../examples/routes.p", "../examples/routes-cover.json",
                 "--atom", "route_a", "--query", "route_a")
    expect("a true split fact belongs to its own branch", split.returncode == 0 and
           "(holds route_a (at route_a route_a))" in split.stdout and
           "(holds route_b (at route_b route_a))" not in split.stdout, split.stderr[:80])
    print("failures:", len(FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
