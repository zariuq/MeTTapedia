"""The cover judgement as a GSLT module: compile a theory of Cover.module, ask it, and check evidence as a receiver.

  python3 -I -B cover_module.py --cetta CETTA [--receipts DIR] [--write]

Cover.module has the judgement rules once (`Cases`, over any report) and the report of routes.p as a separate
theory. The checkout's compiler turns `Routes` into a tcalc program. A sender derives an answer and hands over
its derivation; a receiver, in a new process, compiles its own theory and checks the derivation against the
question it fixed itself. The tests change the sender, the report or the evidence and say what must happen.
Then the same is done inside Relay: readout_cover.metta runs Relay's own theory reader on the compiled programs of
cover_theory.metta, which must equal what the compiler gives now (--write replaces the file).
"""
import argparse, json, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIRE, ODD, EVEN = '("Fire")', '("Odd" ("Z"))', '("Even" ("S" ("Z")))'
at = lambda fact, x="b": f'({x}. ("At" {x} {fact}))'
either = lambda f, g: f'("Or" {f} {g})'


def limited(cetta, *args):
    p = subprocess.run([cetta, *map(str, args)], capture_output=True, text=True, timeout=120)
    if p.returncode or not p.stdout.strip() or "[(Error " in p.stdout:
        raise RuntimeError(f"{args[-1]}: exit {p.returncode}: {p.stderr[-500:]} {p.stdout[-500:]}")
    return p.stdout


def compile_theory(cetta, text, theory="Routes"):
    """The tcalc program of a theory of the module text, or None with the compiler's message."""
    with tempfile.TemporaryDirectory() as d:
        d = Path(d)
        (d / "cover.module").write_text(text)
        lib = Path(cetta).resolve().parent / "lib/tcalc_gslt_transform.metta"
        (d / "compile.metta").write_text(
            f'!(import! &self {json.dumps(str(lib))})\n'
            f'!(case (gslt:compile-transform {json.dumps(str(d / "cover.module"))} {json.dumps(theory)} LNil)\n'
            f'   (((Compiled $rules $frames $text)\n'
            f'     (let $written (fs:write {json.dumps(str(d / "out.tcalc"))} $text) (compiled $rules)))\n'
            f'    ($refused $refused)))\n')
        said = limited(cetta, d / "compile.metta")
        out = d / "out.tcalc"
        return (out.read_text() if out.exists() else None), said.strip().splitlines()[-1]


def ask(cetta, program, request):
    with tempfile.NamedTemporaryFile("w", suffix=".tcalc") as f:
        f.write(program + "\n" + request + "\n")
        f.flush()
        return limited(cetta, "--lang", "tcalc", f.name)


def derive(cetta, program, claim):
    """(answered or refused, the derivation if there is one, the printed evidence)"""
    out = ask(cetta, program, f"(derive ({claim}))")
    verdict = re.search(r"\(queried \w+ (\w+)\)", out)
    receipt = [l for l in out.splitlines() if l.startswith("(derivation ")]
    return verdict and verdict[1], receipt[0] if receipt else None, out


def accepts(cetta, program, receipt, claim):
    """The receiver's verdict on a derivation, for its own program and its own question."""
    out = ask(cetta, program, f"(read-judgment {receipt} (conclusion ({claim})))")
    m = re.search(r"\(judgment-proof (\w+)", out)
    return m[1] if m else out.strip()[:200]


def edited(text, old, new):
    assert text.count(old) == 1, old
    return text.replace(old, new)


def tree(text):
    """The s-expressions of a compiled program, with `("Label" args)` and `(name args)` alike."""
    stack = [[]]
    for t in re.findall(r'"[^"]*"|[()]|[^\s()"]+', text):
        if t == "(":
            stack.append([])
        elif t == ")":
            x = stack.pop()
            stack[-1].append(tuple(x))
        else:
            stack[-1].append(t)
    return stack[0]


def facts(program, tokens):
    """The premise-free `holds` and `covers` rules, written with the module's notation instead of its labels."""
    def plain(t):
        if isinstance(t, str):
            return t
        head = tokens.get(t[0], t[0]) if isinstance(t[0], str) else plain(t[0])
        return head if len(t) == 1 else (head, *map(plain, t[1:]))
    return sorted(repr(plain(t[3])) for t in tree(program)
                  if len(t) == 4 and t[0] == "infer" and t[2] == "---" and t[3][0] in ("holds", "covers"))


def variants(text):
    """The receiver's theory, a later report without fire on route b, and an over-trusting sender. A derivation names a
    rule by its number, so the changed theories keep the numbers of all common rules; otherwise every refusal would only
    show that the numbers moved."""
    last = "-> Claim |\n        entailed(^b.?obs[b]), implies(^b.?obs[b], ^b.?to[b]) |- transported(^b.?obs[b], ^b.?to[b]);\n"
    return {"current": text,
            "revised": edited(text, 'BFire . |- holds("RouteB", "At"("RouteB", "Fire"));',
                              'BFire . |- holds("RouteB", "At"("RouteB", "Even"("S"("Z"))));'),
            "trusting": edited(text, last, last + '      Trust . b:Branch, a:Atom |- holds(b, "At"(b, a));\n')}


def relay_data(cetta, text):
    head = "; Generated by cover_module.py --write: the theories of Cover.module, compiled by the GSLT compiler.\n"
    theories = variants(text)
    return head + f"(= (readout-cover:reports) ({' '.join(theories)}))\n" + "".join(
        f"(= (readout-cover:rules {name}) {json.dumps(compile_theory(cetta, t)[0])})\n" for name, t in theories.items())


RELAY = {"Fire": "(Checked current)", "Odd": "(NotDerived current)", "Either": "(Checked current)", "Carried": "(Checked current)",
         "Escape": "(NotDerived current)", "Renamed": "(Checked current)", "Another": "(Rejected article)",
         "Sender": "(Checked trusting)", "Receiver": "(NoClaim (NotDerived current) (Rejected article))",
         "AfterFire": "(NoClaim (NotDerived revised) (Rejected article))", "AfterEither": "(Reused revised)",
         "Rebuilt": "(Rebuilt revised (Rejected article))", "NoBudget": "(Pending budget)", "SmallBudget": "(Pending search)",
         "Open": "(Outside open)", "Unknown": "(Outside judgment)", "NoReport": "(Outside report)",
         "NoReportReceive": "(NoClaim (Outside report) (Outside report))", "NotAnArticle": "(Outside article)",
         "BrokenArticle": "(Outside response)"}


def relay_checks(cetta, expect, receipts=None):
    expect("relay: cover_theory.metta is what the compiler gives now",
           (HERE / "cover_theory.metta").read_text() == relay_data(cetta, (HERE / "Cover.module").read_text()))
    code = "\n".join(l.split(";", 1)[0] for l in (HERE / "readout_cover.metta").read_text().splitlines())
    names = set(re.findall(r"^\(= \(([^\s()]+)", code, re.M))
    expect("relay: every name of readout_cover.metta starts with readout-cover:",
           names and all(n.startswith("readout-cover:") for n in names), names)
    out = limited(cetta, "--quiet", "--lang", "relay", HERE / "cover_client.metta")
    if receipts:
        (receipts / "cover-client.txt").write_text(out)
    got = dict(re.findall(r"^\[\((\w+) (.*)\)\]$", out, re.M))
    for tag, want in RELAY.items():
        expect(f"relay: {tag} {want}", got.get(tag) == want, got.get(tag, "no such line"))


def branch_report():
    """The facts of the checked report on examples/routes.p, as cover_to_tcalc.py writes them."""
    ex = HERE.parent / "examples"
    atoms = [x for t in ("fire", "odd(z)", "even(s(z))") for x in ("--atom", t)]
    return subprocess.run([sys.executable, "-I", "-B", str(HERE / "cover_to_tcalc.py"), str(ex / "routes.p"),
                           str(ex / "routes-cover.json"), *atoms, "--name", "routes"],
                          capture_output=True, text=True, check=True).stdout


def checks(cetta, expect, receipts=None):
    text = (HERE / "Cover.module").read_text()
    routes, said = compile_theory(cetta, text)
    expect("module: compiled by the checkout's GSLT compiler", routes is not None and said == "(compiled 12)", said)
    if routes is None:
        return
    if receipts:
        (receipts / "cover-module.tcalc").write_text(routes)
    tokens = {json.dumps(l): t for l, t in re.findall(r'^\s*(\w+) \.[^"\n]*"(\w+)"', text, re.M)}
    expect("module: its facts are those generated from the checked branch report",
           facts(routes, tokens) == facts(branch_report(), {}) != [])
    fire, disjunction = f"entailed {at(FIRE)}", f"entailed {at(either(ODD, EVEN))}"
    said, proof, out = derive(cetta, routes, fire)
    expect("module: fire is entailed by cases", said == "answered" and "ByCases" in out)
    if receipts:
        (receipts / "cover-module-fire.txt").write_text(out)
    expect("receiver: accepts it for its own question, with another bound name",
           accepts(cetta, routes, proof, f"entailed {at(FIRE, 'c')}") == "checked")
    expect("receiver: refuses it for odd(z)", accepts(cetta, routes, proof, f"entailed {at(ODD)}") == "invalid")
    said, either_proof, out = derive(cetta, routes, disjunction)
    expect("module: odd(z) or even(s(z)) is entailed, a different part on each branch",
           said == "answered" and "AOddZ" in out and "BEvenOne" in out)
    expect("receiver: accepts the disjunction", accepts(cetta, routes, either_proof, disjunction) == "checked")
    for name, claim in (("odd(z)", f"entailed {at(ODD)}"), ("odd(z) or odd(z)", f"entailed {at(either(ODD, ODD))}"),
                        ("fire on route a only", f'entailed (b. ("At" ("RouteA") {FIRE}))')):
        expect(f"module: {name} is refused", derive(cetta, routes, claim)[0] == "refused")
    # a premise under a fresh branch name with a local assumption
    carried = f"transported {at(FIRE)} {at(either(ODD, FIRE))}"
    said, proof2, out = derive(cetta, routes, carried)
    expect("module: an entailed observer is carried along an implication for an arbitrary branch",
           said == "answered" and "assumption" in out and out.count("ByCases") == 1)
    expect("receiver: accepts the carried observer", accepts(cetta, routes, proof2, carried) == "checked")
    for name, claim in (("fire does not give odd(z) on an arbitrary branch", f"implies {at(FIRE)} {at(ODD)}"),
                        ("fire on route a does not give fire on an arbitrary branch",
                         f'implies (b. ("At" ("RouteA") {FIRE})) {at(FIRE)}')):
        expect(f"module: {name}", derive(cetta, routes, claim)[0] == "refused")
    # an over-trusting sender: its own theory proves the claim, the receiver's does not
    odd = f"entailed {at(ODD)}"
    names = re.findall(r"^\(infer (\w+) ", routes, re.M)
    senders = {
        "that trusts every report": variants(text)["trusting"],
        "that overlooks a branch": edited(text, '"Cons"("RouteA", "Cons"("RouteB", "Nil"))', '"Cons"("RouteA", "Nil")'),
    }
    for name, sender in senders.items():
        program, _ = compile_theory(cetta, sender)
        said, forged, _ = derive(cetta, program, odd)
        expect(f"sender {name}: proves odd(z) in its own theory",
               said == "answered" and accepts(cetta, program, forged, odd) == "checked")
        expect(f"sender {name}: its theory numbers the common rules like the receiver's",
               re.findall(r"^\(infer (\w+) ", program, re.M)[:len(names)] == names)
        expect(f"receiver: refuses the sender {name}", accepts(cetta, routes, forged, odd) == "invalid")
        if name == "that trusts every report":
            extra = rf"\) {len(names)} \(fresh "
            tries = [re.sub(extra, f") {k} (fresh ", forged) for k in range(len(names))]
            expect("receiver: refuses the trusting step under the number of any of its own rules",
                   re.search(extra, forged) and forged not in tries
                   and all(accepts(cetta, routes, t, odd) == "invalid" for t in tries))
    # a new report in which route b gives no fire; the line is reused for a known fact, so the numbers stay
    revised, _ = compile_theory(cetta, variants(text)["revised"])
    expect("after a withdrawal: the old derivation of fire is refused", accepts(cetta, revised, proof, fire) == "invalid")
    expect("after a withdrawal: fire is no longer entailed", derive(cetta, revised, fire)[0] == "refused")
    expect("after a withdrawal: the old derivation of the disjunction does not use it and is reused",
           accepts(cetta, revised, either_proof, disjunction) == "checked")
    # damaged evidence
    swapped, n = re.subn(r"\(parents (\d+) (\d+)\)", r"(parents \2 \1)", proof)
    expect("receiver: refuses exchanged premises", n > 0 and accepts(cetta, routes, swapped, fire) == "invalid")
    moved = proof.replace('("At" ("RouteB") ("Fire"))', '("At" ("RouteB") ("Odd" ("Z")))')
    expect("receiver: refuses a changed fact", moved != proof and accepts(cetta, routes, moved, fire) == "invalid")
    # a rule whose conclusion lets the fresh name out does not compile
    bad = edited(text, "        |- implies(^b.?obs[b], ^b.?to[b]);", "        |- implies(^c.?obs[b], ^b.?to[b]);")
    program, said = compile_theory(cetta, bad)
    expect("module: a rule that uses the fresh branch in its conclusion is refused by the compiler",
           program is None and "refused" in said, said)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipts", type=Path)
    ap.add_argument("--write", action="store_true", help="write cover_theory.metta and stop")
    a = ap.parse_args()
    if a.write:
        (HERE / "cover_theory.metta").write_text(relay_data(a.cetta, (HERE / "Cover.module").read_text()))
        return
    failed = []

    def expect(name, ok, detail=""):
        print("ok  " if ok else "FAIL", name, "" if ok else str(detail)[:300], flush=True)
        failed.extend([] if ok else [name])

    if a.receipts:
        a.receipts.mkdir(parents=True, exist_ok=True)
    checks(a.cetta, expect, a.receipts)
    relay_checks(a.cetta, expect, a.receipts)
    print("failures:", len(failed))
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
