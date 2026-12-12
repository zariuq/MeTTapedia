#!/usr/bin/env python3
"""Turn a real Megalodon structural firing trace into stock Micromath SAT challenges."""
import argparse
from hashlib import sha256
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory

from check_micromath_x86_decision import CNF, command, prove_or_model, require
from mg_index_meaning import structural_meaning


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
Z = ["Z"]


def encoded(x):
    return json.dumps(x, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def digest(path):
    return sha256(path.read_bytes()).hexdigest()


def numeral(n):
    return Z if n == 0 else [["O", "E"][(n - 1) % 2], numeral((n - 1) // 2)]


def cons(kind, items):
    out = [kind + "Nil"]
    for item in reversed(items):
        out = [kind + "Cons", item, out]
    return out


def rule_families(t):
    """Independent finite schemas for the mathematical clauses and two observation consumers."""
    v = [["V", i] for i in range(5)]
    a, b = v[:2]
    s, q, j = t["space"], t["query"], t["thm"]
    expected = []

    def schema(sorts, takes, keeps, head, *, mask=0, destination=s):
        expected.append([[[kind, 0, 0] for kind in sorts], mask,
                         [[q, x] for x in takes], [[s, x] for x in keeps], [[destination, head]]])

    schema([], [], [], ["Succ", Z, ["O", Z]])
    schema(["Nat"], [], [["Succ", ["O", a], ["E", a]]], ["LT", ["O", a], ["E", a]])
    for tag in ("O", "E"):
        successor = ["E", a] if tag == "O" else ["O", b]
        schema(["Nat", "Nat"], [], [["Succ", a, b]], ["Succ", [tag, a], successor])
        schema(["Nat", "Nat"], [], [["Succ", a, b]], ["LT", Z, [tag, a]])
    for l in ("O", "E"):
        for r in ("O", "E"):
            schema(["Nat", "Nat"], [], [["LT", a, b]], ["LT", [l, a], [r, b]])
    for el, seq, ctor, nth in (("Tp", "Types", "TpCons", "TpsNth"), ("Tm", "Hyps", "HypCons", "TmsNth")):
        cell = [ctor, a, b]
        schema([el, seq], [cell], [], [nth, cell, Z, a])
        schema([el, seq, "Nat", "Nat", el], [cell],
               [[nth, b, v[2], v[4]], ["Succ", v[2], v[3]]], [nth, cell, v[3], v[4]])
    schema(["Nat", "Types", "Hyps", "Nat", "Tm"], [], [["TmsNth", v[2], v[3], v[4]]],
           ["Thm", ["Ctx", v[0], v[1], v[2]], v[4]], mask=3, destination=j)
    schema(["Nat", "Nat"], [], [["LT", b, a]], ["WF", a, ["TV", b]], destination=j)
    return expected


def drive(query):
    empty = query("EMPTY")
    prop = query("PROP")
    terms = empty
    for _ in range(3):
        terms = query(f"BIND {terms} {prop}")
    db = [query(f"DB {i}") for i in range(3)]
    ctx = terms
    for i in (0, 2, 1, 0):
        ctx = query(f"ASSUME {ctx} {db[i]}")
    th = query(f"INFER HYP {ctx} 2")
    require(query(f"CONCL {th}") == db[2], "live HYP returned a different term")
    query(f"INFER HYP {ctx} 4", "REFUSED")
    poly = empty
    for _ in range(6):
        poly = query(f"TYPEBIND {poly}")
    require(query(f"BIND {poly} {query('TVAR 5')}") is not None, "formed variable refused")
    query(f"BIND {poly} {query('TVAR 6')}", "REFUSED")
    query("QUIT")


def answer_value(line, answer, expected):
    parts = answer.split()
    if expected == "REFUSED" or line == "QUIT":
        require(parts == [expected], f"{line} returned {answer}")
        return None
    require(len(parts) == 2 and parts[0] == "OK" and parts[1].isdigit() and int(parts[1]) > 0,
            f"{line} returned {answer}")
    return int(parts[1])


def verify_calls(transcript):
    calls = iter(transcript)

    def query(line, expected="OK"):
        pair = next(calls, None)
        require(pair and len(pair) == 2 and pair[0] == line, "different live input")
        return answer_value(line, pair[1], expected)

    drive(query)
    require(next(calls, None) is None, "additional live input")


def capture(exe, arguments):
    process = subprocess.Popen([exe, *arguments], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    transcript = []

    def query(line, expected="OK"):
        process.stdin.write(line + "\n")
        process.stdin.flush()
        answer = process.stdout.readline().rstrip("\n")
        transcript.append([line, answer])
        return answer_value(line, answer, expected)

    with process:
        require(process.stdout.readline().strip() == "READY 1", "live interface unavailable")
        drive(query)
        process.stdin.close()
        require(process.wait() == 0, "live checker failed")
    return transcript


def match(pattern, value, env):
    if pattern[0] == "V":
        i = pattern[1]
        if i in env:
            require(env[i] == value, "distinct instances of a repeated rule variable")
        else:
            env[i] = value
        return
    require(len(pattern) == len(value) and pattern[0] == value[0], "premise does not match the rule")
    for p, x in zip(pattern[1:], value[1:]):
        match(p, x, env)


def substitute(pattern, env):
    if pattern[0] == "V":
        return env[pattern[1]]
    return [pattern[0], *(substitute(child, env) for child in pattern[1:])]


def table_digest(path):
    records = (json.loads(row) for row in path.read_text().splitlines())
    return sha256(encoded([r for r in records if r["event"] in ("table", "rule")])).hexdigest()


def read_receipt(path):
    table, *rows = [json.loads(line) for line in path.read_text().splitlines()]
    require(table["event"] == "table" and len(set(table["publishers"])) == 14 and
            len({table["space"], table["query"], table["thm"]}) == 3, "publisher set")
    signatures = {"Z": ("Nat", []), "O": ("Nat", ["Nat"]), "E": ("Nat", ["Nat"]),
                  "Succ": ("Index", ["Nat", "Nat"]), "LT": ("Index", ["Nat", "Nat"]),
                  "TpsNth": ("Index", ["Types", "Nat", "Tp"]), "TmsNth": ("Index", ["Hyps", "Nat", "Tm"]),
                  "TpCons": ("Types", ["Tp", "Types"]), "TpNil": ("Types", []),
                  "HypCons": ("Hyps", ["Tm", "Hyps"]), "HypNil": ("Hyps", []),
                  "TV": ("Tp", ["Nat"]), "Prop": ("Tp", []), "DB": ("Tm", ["Nat"]),
                  "Ctx": ("Ctx", ["Nat", "Types", "Hyps"]), "Thm": ("Judgment", ["Ctx", "Tm"]),
                  "WF": ("Judgment", ["Nat", "Tp"])}
    constructors = table["constructors"]
    require(len(constructors) == len(signatures) == len({c[0] for c in constructors}) and
            {name: (sort, kids) for _, name, sort, kids in constructors} == signatures,
            "reflected constructor identity or sort differs")
    specs = {row["id"]: row for row in rows if row["event"] == "rule"}
    require(set(specs) == {*table["publishers"], table["hyp_rule"], table["wf_rule"]}, "reflected rule inventory")
    require(len(specs) == sum(row["event"] == "rule" for row in rows), "duplicate rule record")
    schemas = []
    for rid in [*table["publishers"], table["hyp_rule"], table["wf_rule"]]:
        sp = specs[rid]
        require(sp["fresh"] == -1 and not any(sp[k] for k in
                ("barred", "fn", "absent", "count", "tell", "neq", "birth", "extra", "op", "guard")),
                "unexpected effect in reflected rule")
        schemas.append([sp[k] for k in ("holes", "inputs", "take", "keep", "make")])
    families = rule_families(table)
    require(sorted(map(encoded, schemas[:14])) == sorted(map(encoded, families[:14])) and
            schemas[14:] == families[14:], "operational rule schema differs")
    produced = {}
    consumed = set()
    roots = {}
    for row in (r for r in rows if r["event"] != "rule"):
        rid, oid = row["rule"], row["out"]
        sp = specs[rid]
        expected = "index" if rid in table["publishers"] else "hyp" if rid == table["hyp_rule"] else "wf"
        require(expected == row["event"] and oid > 0 and oid not in produced and oid not in consumed,
                "unexpected or repeated publication")
        env = dict(row["bindings"])
        require(len(env) == len(row["bindings"]) and set(env) ==
                {i for i in range(len(sp["holes"])) if sp["inputs"] & (1 << i)}, "caller input holes")
        require(len(sp["take"]) == len(row["take"]) and len(sp["keep"]) == len(row["keep"]), "premise arity")
        given = []
        for (addr, fact), (space, pattern) in zip(row["take"], sp["take"]):
            require(0 < addr < oid and addr not in consumed and addr not in produced, "invalid consumed occurrence")
            consumed.add(addr)
            match(pattern, fact, env)
            given.append(["taken", addr, space, fact])
        for p, (space, pattern) in zip(row["keep"], sp["keep"]):
            require(p in produced and p < oid and produced[p]["space"] == space, "unlicensed keep")
            match(pattern, produced[p]["fact"], env)
        space, pattern = sp["make"][0]
        fact = substitute(pattern, env)
        require(fact == row["made"], "recorded result differs from the reflected rule's instance")
        produced[oid] = dict(space=space, fact=fact, given=given, parents=row["keep"], rule=rid,
                             bindings=[[i, env[i]] for i in sorted(dict(row["bindings"]))])
        if expected != "index":
            require(expected not in roots, "unexpected second consumer firing")
            roots[expected] = oid
    require(set(roots) == {"hyp", "wf"}, "missing completed guest operation")
    return table, produced, roots


def obligations(kind, changed):
    if kind == "wf":
        typ = ["TV", numeral(6 if changed else 5)]
        return ["WF", numeral(6), typ], ["LT", typ[1], numeral(6)]
    db = lambda i: ["DB", numeral(i)]
    hypotheses = cons("Hyp", [db(i) for i in (0, 1, 2, 0)])
    ctx = ["Ctx", Z, cons("Tp", [["Prop"]] * 3), hypotheses]
    found = db(1 if changed else 2)
    return ["Thm", ctx, found], ["TmsNth", hypotheses, numeral(2), found]


def formula(trace, kind, changed, pins):
    table, steps, roots = trace
    cnf = CNF()
    variables = {}

    def lit(key):
        raw = encoded(key).decode()
        if raw not in variables:
            variables[raw] = cnf.fresh()
        return variables[raw]

    def occurrence(i, fact):
        return ["issued", i, steps[i]["space"], fact]

    root = roots[kind]
    todo = [root]
    cone = set()
    while todo:
        i = todo.pop()
        if i not in cone:
            cone.add(i)
            todo.extend(steps[i]["parents"])
    for i in sorted(cone):
        step = steps[i]
        given = step["given"] + [["input", i, j, term] for j, term in step["bindings"]]
        for x in given:
            cnf.clauses.append([lit(x)])
        prems = [lit(x) for x in given] + [lit(occurrence(j, steps[j]["fact"])) for j in step["parents"]]
        cnf.clauses.append([-p for p in prems] + [lit(occurrence(i, step["fact"]))])
    result, index_fact = obligations(kind, changed)
    parent, = steps[root]["parents"]
    cnf.clauses.append([-lit(occurrence(root, result)), -lit(occurrence(parent, index_fact))])
    claim = shared_claim(trace, kind, changed, pins)
    subject = {"claim_sha256": sha256(encoded(claim)+b"\n").hexdigest(),
               "roots": [occurrence(root, result), occurrence(parent, index_fact)], "pins": pins,
               "clauses": cnf.clauses.copy(), "atoms": variables, "cone": sorted(cone)}
    return bind_subject(cnf, subject)


def bind_subject(cnf, subject):
    stamp = sha256(encoded(subject)+b"\n").digest()
    # Commit the precise term/occurrence dictionary and source pins to the
    # challenge bytes. These 32 independently satisfiable clauses add no
    # consequence on an obligation variable. The Horn clauses above prove it.
    anchor = cnf.fresh()
    position = [cnf.fresh() for _ in range(5)]
    bits = [cnf.fresh() for _ in range(8)]
    for i, byte in enumerate(stamp):
        cnf.clauses.append([anchor, *(v if (i >> j) & 1 else -v for j, v in enumerate(position)),
                            *(v if (byte >> j) & 1 else -v for j, v in enumerate(bits))])
    return cnf, subject, stamp.hex()


def shared_claim(trace, kind, changed, pins):
    _, steps, roots = trace
    root = roots[kind]
    parent, = steps[root]["parents"]
    result, backing = obligations(kind, changed)
    if kind == "hyp":
        call = ["HYP", result[1], backing[2]]
    else:
        call = ["WF_VAR", result[1], result[2]]
    return {"input": call, "result": result, "index_judgment": backing,
            "root_addresses": [root, parent], "native_receipt": pins["native_receipt"]}


def meaning_formula(trace, kind, changed, pins, horn):
    _, steps, _ = trace
    cone = horn["cone"]
    facts = [steps[i]["fact"] for i in cone if steps[i]["space"] == trace[0]["space"]]
    cnf, interpretation = structural_meaning(facts, obligations(kind, changed))
    claim = shared_claim(trace, kind, changed, pins)
    return bind_subject(cnf, {"pins": pins, "claim": claim,
                              "claim_sha256": sha256(encoded(claim)+b"\n").hexdigest(), "cone": cone,
                              "interpretation": "binary naturals and positional list selection",
                              "source_circuit": interpretation, "clauses": cnf.clauses.copy()})


def example(subject, model):
    circuit = subject["source_circuit"]
    values = {encoded(term): sum(int(model[bit]) << i for i, bit in enumerate(bits))
              for bits, term in circuit["numeral_bits"]}
    goal = subject["claim"]["index_judgment"]
    if goal[0] == "LT":
        left, right = (values[encoded(n)] for n in goal[1:])
        require(left >= right, "model does not distinguish the order claim")
        return {"left": left, "right": right, "strict_order": False}
    colors = {encoded(term): model[bit] for bit, term in circuit["color_bits"]}
    cell, index, result = goal[1:]
    i = values[encoded(index)]
    for _ in range(i):
        cell = cell[2]
    selected = cell[1]
    require(colors[encoded(selected)] != colors[encoded(result)], "model does not distinguish the returned term")
    return {"index": i, "selected": selected, "requested": result,
            "selected_color": colors[encoded(selected)], "requested_color": colors[encoded(result)]}


def certify(case, cnf, subject, stamp, negative, out, upstream):
    path = out / case
    path.mkdir(exist_ok=True)
    (path/"subject.json").write_bytes(encoded(subject) + b"\n")
    dimacs = path/"receipt.cnf"
    dimacs.write_text(cnf.dimacs())
    model, rup = prove_or_model(cnf)
    require((model is not None) == negative, "unexpected logical verdict")
    challenge, cert = path/"receipt.umd", path/"receipt.ump"
    command(upstream/"sat/build-challenge", out/"boolean.umd", dimacs, challenge)
    if negative:
        model_file = path/"receipt.model"
        signed = [i if model[i] else -i for i in range(1, cnf.n+1)]
        model_file.write_text("s SATISFIABLE\nv " + " ".join(map(str, signed)) + " 0\n")
        command(upstream/"sat/disprove-model", challenge, model_file, cert)
    else:
        proof = path/"receipt.lrat"
        proof.write_text(rup)
        command(upstream/"sat/prove-lrat", challenge, proof, cert)
    verdict = command(upstream/"check-solution", challenge, cert).strip()
    require(verdict == ("challenge disproven" if negative else "challenge proven"), "stock receipt verdict")
    record = {"case": case, "subject_sha256": stamp, "cnf_sha256": digest(dimacs),
              "challenge_sha256": digest(challenge), "proof_sha256": digest(cert), "verdict": verdict,
              "steps": len(subject["cone"]), "variables": cnf.n, "clauses": len(cnf.clauses)}
    if negative and "source_circuit" in subject:
        record["model_sha256"] = digest(model_file)
        record["counterexample"] = example(subject, model)
    return record


def check_artifacts(out, up, expected_digest=None):
    """Check a saved trace, term dictionary, Boolean base and receipt with stock Micromath."""
    manifest = out/"receipts.json"
    if expected_digest:
        require(digest(manifest) == expected_digest, "result manifest differs from the selected digest")
    results = json.loads(manifest.read_text())
    require([r["case"] for r in results] == ["hyp-issued", "hyp-changed", "wf-issued", "wf-changed"], "case list")
    pins = json.loads((out/"pins.json").read_text())
    calls = json.loads((out/"public_calls.json").read_text())
    verify_calls(calls)
    require(pins["native_receipt"] == digest(out/"native.jsonl") and
            pins["reflected_table"] == table_digest(out/"native.jsonl") and
            pins["public_calls"] == digest(out/"public_calls.json"), "recorded input or observations differ")
    trace = read_receipt(out/"native.jsonl")
    with TemporaryDirectory(dir=out) as tmp:
        base = Path(tmp)/"boolean.umd"
        command(up/"build-axioms", "--boolean", base)
        require(digest(base) == pins["boolean_axioms"] == digest(out/"boolean.umd"), "Boolean theory differs")
        def verify_case(r, formula_result, negative):
            cnf, subject, stamp = formula_result
            case = out/r["case"]
            dimacs = case/"receipt.cnf"
            require(encoded(subject)+b"\n" == (case/"subject.json").read_bytes() and
                    stamp == digest(case/"subject.json") == r["subject_sha256"] and
                    dimacs.read_text() == cnf.dimacs() and digest(dimacs) == r["cnf_sha256"],
                    "saved theorem differs from the reconstructed obligation")
            checked = Path(tmp)/"rebuilt.umd"
            command(up/"sat/build-challenge", base, dimacs, checked)
            certified = case/"receipt.ump"
            require(digest(checked) == digest(case/"receipt.umd") == r["challenge_sha256"] and
                    digest(certified) == r["proof_sha256"], "native challenge or proof differs")
            if negative and "source_circuit" in subject:
                model_file = case/"receipt.model"
                require(digest(model_file) == r["model_sha256"], "countermodel bytes differ")
                signed = [int(x) for x in model_file.read_text().splitlines()[1].split()[1:-1]]
                model = {abs(v): v > 0 for v in signed}
                require(set(model) == set(range(1, cnf.n+1)) and all(any(model[abs(lit)] == (lit > 0)
                        for lit in clause) for clause in cnf.clauses) and
                        encoded(example(subject, model)) == encoded(r["counterexample"]), "countermodel differs")
            expected = "challenge disproven" if negative else "challenge proven"
            require(command(up/"check-solution", checked, certified).strip() == expected == r["verdict"],
                    "stock receiver refused the selected certificate")

        for r in results:
            kind, variation = r["case"].split("-")
            changed = variation == "changed"
            horn = formula(trace, kind, changed, pins)
            claim = shared_claim(trace, kind, changed, pins)
            require(r["claim_sha256"] == digest(out/r["case"]/"claim.json") ==
                    sha256(encoded(claim)+b"\n").hexdigest() and
                    r["input_sha256"] == sha256(encoded(claim["input"])).hexdigest() and
                    r["result_sha256"] == sha256(encoded(claim["result"])).hexdigest() and
                    r["meaning"]["case"] == r["case"]+"/meaning", "different public source claim")
            verify_case(r, horn, changed)
            verify_case(r["meaning"], meaning_formula(trace, kind, changed, pins, horn[1]), changed)


def table_controls(raw, folder):
    original = [json.loads(row) for row in raw.read_text().splitlines()]
    for mutation in ("caller-input", "reordered-parents"):
        rows = json.loads(json.dumps(original))
        if mutation == "caller-input":
            candidate = next(row for row in rows if row["event"] == "rule")
            candidate["inputs"] = 1
        else:
            candidate = next(row for row in rows if row["event"] == "index" and len(row["keep"]) == 2)
            candidate["keep"].reverse()
        path = folder/(mutation+".jsonl")
        path.write_text("".join(json.dumps(r)+"\n" for r in rows))
        try:
            read_receipt(path)
        except ValueError:
            continue
        raise ValueError(f"{mutation} receipt accepted")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--tcalc", type=Path, default=PROJECT.parent/"tcalc")
    parser.add_argument("--upstream", type=Path, default=PROJECT.parent/"repos/Micromath")
    parser.add_argument("--verify", action="store_true", help="check the saved receipt and certificates without running Megalodon")
    parser.add_argument("--pin", help="expected SHA-256 of receipts.json when verifying")
    args = parser.parse_args()
    guest, up, out = args.tcalc.resolve(), args.upstream.resolve(), args.out.resolve()
    out.mkdir(parents=True, exist_ok=True)
    if args.verify:
        check_artifacts(out, up, args.pin)
        print(f"verified {digest(out/'receipts.json')}")
        return
    require(not args.pin, "--pin applies to --verify")
    command("make", "-C", guest, "mg_tcalc", "compiled/ordinary_flat_cesta_runtime.o")
    command("make", "-C", up, "build-axioms", "check-solution", "sat/build-challenge", "sat/prove-lrat", "sat/disprove-model")
    command(up/"build-axioms", "--boolean", out/"boolean.umd")
    with TemporaryDirectory(dir=out) as tmp:
        recorder = Path(tmp)/"recorder"
        command("cc", "-std=c11", "-O2", "-Wall", "-Wextra", "-Werror", "-pthread", "-I"+str(guest),
                HERE/"mg_index_recorder.c", guest/"tcalc.c", guest/"compiled/ordinary_flat_cesta_runtime.o",
                "-o", recorder)
        raw = out/"native.jsonl"
        answer = capture(recorder, [raw])
        plain = capture(guest/"mg_tcalc", ["--live"])
        require(answer == plain, "instrumentation changed the guest's observations")
        again = Path(tmp)/"repeated.jsonl"
        require(capture(recorder, [again]) == plain and again.read_bytes() == raw.read_bytes(),
                "repeated publication receipt differs")
        table_controls(raw, Path(tmp))
        pins = {"native_receipt":digest(raw), "public_calls":sha256(encoded(answer)+b"\n").hexdigest(),
                "recorder":digest(recorder), "ordinary_binary":digest(guest/"mg_tcalc"),
                "reflected_table":table_digest(raw),
                "boolean_axioms":digest(out/"boolean.umd")}
    (out/"pins.json").write_bytes(encoded(pins)+b"\n")
    (out/"public_calls.json").write_bytes(encoded(answer)+b"\n")
    trace = read_receipt(raw)
    results = []
    for kind in ("hyp", "wf"):
        for changed in (False, True):
            cnf, subject, stamp = formula(trace, kind, changed, pins)
            case = kind + ("-changed" if changed else "-issued")
            r = certify(case, cnf, subject, stamp, changed, out, up)
            claim = shared_claim(trace, kind, changed, pins)
            common = out/case/"claim.json"
            common.write_bytes(encoded(claim)+b"\n")
            r["claim_sha256"] = digest(common)
            r["input_sha256"] = sha256(encoded(claim["input"])).hexdigest()
            r["result_sha256"] = sha256(encoded(claim["result"])).hexdigest()
            meaning = meaning_formula(trace, kind, changed, pins, subject)
            r["meaning"] = certify(case+"/meaning", *meaning, changed, out, up)
            results.append(r)
        for sub in ("", "meaning"):
            wrong = subprocess.run([up/"check-solution", out/(kind+"-changed")/sub/"receipt.umd",
                                    out/(kind+"-issued")/sub/"receipt.ump"], capture_output=True)
            require(wrong.returncode != 0, "positive certificate accepted against the changed challenge")
    (out/"receipts.json").write_bytes(encoded(results)+b"\n")
    check_artifacts(out, up)
    print(f"manifest {digest(out/'receipts.json')}")
    for r in results:
        print(f'{r["case"]}: {r["verdict"]} at both checks ({r["steps"]} firings); claim {r["claim_sha256"]}')


if __name__ == "__main__":
    main()
