#!/usr/bin/env python3
"""Replay certificates from LeanLogicFixtures in the Logical Framework kernel."""

import argparse
import json
from pathlib import Path
import re
import subprocess


def run(command, cwd=None, *, expected_ok=True):
    process = subprocess.run(command, cwd=cwd, text=True, capture_output=True)
    if expected_ok:
        assert process.returncode == 0, (command, process.stdout, process.stderr)
    return process


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--lean-command", nargs="+", default=["lake", "env", "lean"])
    args = parser.parse_args()
    cetta = args.cetta.resolve(strict=True)
    work = args.work.resolve()
    work.mkdir(parents=True, exist_ok=True)
    kernel = Path(__file__).resolve().parents[1]
    mettapedia = kernel.parents[1]
    lean = mettapedia / "lean/mettapedia"
    module = mettapedia / "metta/gslt/module/LeanLogicFixtures.module"
    adversarial = module.with_name("LeanLogicFormationBlindWitness.module")
    compiler = cetta.parent / "lib/tcalc_gslt_transform.metta"

    def write(name, text):
        output = work / name
        output.write_text(text + "\n")
        return output

    def quote(path):
        return json.dumps(str(path))

    def compile_theory(source, theory, label, inputs):
        destination = work / f"{label}.tcalc"
        return f"""!(case (gslt:compile-transform-observing {quote(source)} "{theory}" LNil
                   (("eq" ({inputs})) ("lookup" (0))))
            (((Compiled $rules $frames $text)
              (let $_ (fs:write {quote(destination)} $text) (compiled {label} $rules $frames)))
             ($other $other)))\n"""

    driver = f'!(import! &self {quote(compiler)})\n'
    for label, inputs in (("ordered", "0 1"), ("reversed", "1 0"), ("unsplit", "0 1 2")):
        driver += compile_theory(module, "Fixtures", label, inputs)
    driver += compile_theory(adversarial, "Witness", "beta-equation", "0 1")
    driver += compile_theory(adversarial, "Irrelevance", "irrelevance", "0 1")
    driver += f"""!(gslt:compile-transform-observing {quote(module)} "Fixtures" LNil (("eq" (0 0))))
!(gslt:compile-transform-observing {quote(module)} "Fixtures" LNil (("eq" (3))))
!(gslt:compile-transform-observing {quote(module)} "Fixtures" LNil (("unknown" (0))))"""
    built = run([cetta, write("observe.metta", driver)]).stdout.splitlines()
    assert built[1:4] == [f"(compiled {label} 17 0)" for label in ("ordered", "reversed", "unsplit")], built
    assert built[4:6] == ["(compiled beta-equation 18 0)", "(compiled irrelevance 19 0)"], built
    assert all(line.startswith("(gslt:refused ") for line in built[6:]) and len(built) == 9, built
    ordered = work / "ordered.tcalc"
    reversed_ = work / "reversed.tcalc"
    unsplit = work / "unsplit.tcalc"
    assert "(mode eq (in $p1 $p0) (out $p2)" in reversed_.read_text()

    levels = '((Vec "Level"))'
    nat_name = '("lean:str" ("lean:anonymous") ("Nat"))'
    nat = f'("lean:const" {nat_name} {levels})'
    zero = f'("lean:const" ("lean:str" {nat_name} ("zero")) {levels})'
    identity = f'("lean:lam" {nat} (x. x))'
    outer = f'("lean:lam" {nat} (x. ("lean:lam" {nat} (y. x))))'
    function = f'("lean:pi" {nat} (x. {nat}))'
    nested_function = f'("lean:pi" {nat} (x. {function}))'
    redex = f'("lean:app" {identity} {zero})'
    proofs = [(identity, identity, function), (outer, outer, nested_function), (redex, zero, nat)]

    def derive(program, label, order, projection):
        requests = []
        for claim in proofs:
            ports = [claim[i] for i in order]
            if projection:
                ports.append(f"(out {ports.pop()})")
            requests.append(f'(derive eq {" ".join(ports)})')
        source = write(f"{label}-queries.tcalc", program.read_text() + "\n".join(requests))
        lines = run([cetta, "--lang", "tcalc", source]).stdout.splitlines()
        verdicts = [line for line in lines if line.startswith("(queried ")]
        receipts = [line for line in lines if line.startswith("(derivation ")]
        return verdicts, receipts

    assert derive(unsplit, "unsplit", (0, 1, 2), False) == (["(queried eq undecided)"] * 3, [])
    for program, label, order in ((ordered, "ordered", (0, 1, 2)), (reversed_, "reversed", (1, 0, 2))):
        verdicts, receipts = derive(program, label, order, True)
        assert verdicts == ["(queried eq answered)"] * 3, verdicts
        assert len(receipts) == 3, receipts
        assert all("(assumption " in proof for proof in receipts), receipts
        write(f"{label}-trace.txt", "\n".join(receipts))

    check_formation(cetta, work, write)

    lean_command = [*args.lean_command, "--run"]
    receiver = run([*lean_command, kernel / "tests/lean/RenderReceiver.lean"], lean).stdout
    receiver_path = write("receiver.metta", receiver)
    exporter = [*lean_command, kernel / "lean/RenderTransformLean.lean", "--readback"]
    claims = {}
    for program, label in ((ordered, "ordered"), (reversed_, "reversed")):
        trace = work / f"{label}-trace.txt"
        claims[label] = run([*exporter, program, trace], lean).stdout
        assert "(node 4 lean:lookup.there" in claims[label], claims[label]

    def check(label, rendered, receiver_file=receiver_path):
        requests = write(f"{label}-claims.metta", rendered)
        board = write("board.metta", "!(t0:accepted)")
        result = run([cetta, "--lang", "petta", kernel / "operations.metta", kernel / "kernel.metta",
                      receiver_file, requests, board]).stdout.splitlines()
        readback = [line for line in result if line.startswith("(readback ")]
        return result[-1], readback

    for label, rendered in claims.items():
        accepted, readback = check(label, rendered)
        assert accepted == "(transform-proof-1 transform-proof-2 transform-proof-3)", accepted
        assert all(line.endswith(" true)") for line in readback) and len(readback) == 14, readback

    # The receiver knows the theorem only through the cited derivation and the installed theory.
    actual = claims["ordered"]
    wrong_binding = actual.replace("(bv 1)", "(bv 0)")
    assert wrong_binding != actual
    assert check("wrong-binding", wrong_binding)[0] == "(transform-proof-1 transform-proof-3)"
    swapped = actual.replace("lean:beta (2 3)", "lean:beta (3 2)")
    assert swapped != actual
    assert check("swapped-beta", swapped)[0] == "(transform-proof-1 transform-proof-2)"
    smaller = "\n".join(line for line in receiver.splitlines() if "admit-rule lean:const.Nat.zero " not in line)
    assert check("missing-declaration", actual, write("receiver-smaller.metta", smaller))[0] == (
        "(transform-proof-1 transform-proof-2)")

    source = (work / "ordered-trace.txt").read_text().splitlines()[1]
    edited, count = re.subn(r"(\(assumption .*?\)\)\)\)) 1\)", r"\1 2)", source, count=1)
    assert count == 1
    refused = run([*exporter, ordered, write("wrong-citation.txt", edited)], lean, expected_ok=False)
    assert refused.returncode != 0 and "transported local citation" in refused.stderr, refused
    print("Lean derivations checked under two observer projections, with every emitted node read back.")


def check_formation(cetta, work, write):
    beta = (work / "beta-equation.tcalc").read_text()
    irrel = (work / "irrelevance.tcalc").read_text()
    assert '(infer "BetaEq"' in beta and '(equation "BetaEq"' not in beta
    assert '(congruence "lean:app"' not in irrel
    prop = '("lean:sort" ("lean:zero"))'
    type_one = '("lean:sort" ("lean:succ" ("lean:zero")))'
    type_two = '("lean:sort" ("lean:succ" ("lean:succ" ("lean:zero"))))'

    def app(f, a):
        return f'("lean:app" {f} {a})'

    def choose(body):
        return f'("lean:lam" {prop} (p. ("lean:lam" p (x. ("lean:lam" p (y. {body}))))))'

    def misuse(body):
        return app(app(app(choose(body), prop), prop), type_one)

    def query(label, theory, claim):
        program = write(f"{label}.tcalc", theory + "\n" + claim)
        return run([cetta, "--lang", "tcalc", program]).stdout.splitlines()

    good = app(f'("lean:lam" {type_one} (x. x))', prop)
    typed = query("formed-beta", beta, f'(derive eq {good} {prop} (out {type_one}))')
    assert typed[-1] == "(queried eq answered)" and any('"BetaEq" (parents ' in line for line in typed), typed
    choose_type = f'("lean:pi" {prop} (p. ("lean:pi" p (x. ("lean:pi" p (y. p))))))'
    typed = query("formed-irrelevance", irrel, f'(derive eq {choose("x")} {choose("y")} (out {choose_type}))')
    assert typed[-1] == "(queried eq answered)" and any('"ChooseIrrel" (parents ' in line for line in typed), typed
    bad = app(f'("lean:lam" {prop} (x. x))', type_one)
    for label, theory, left, right, index in (
        ("bad-beta", beta, bad, type_one, prop),
        ("misuse-left", beta, misuse("x"), prop, type_one),
        ("misuse-right", beta, misuse("y"), type_one, type_two),
        ("irrel-under-misuse", irrel, misuse("x"), misuse("y"), type_one),
        ("misuse-conversion", irrel, misuse("x"), type_one, type_two),
    ):
        syntax = query(f"{label}-syntax", theory, f'(prove "Expr" {left} = {right})')
        assert syntax[-1].startswith("(proof refused "), syntax
        typed = query(f"{label}-typed", theory, f'(derive eq {left} {right} (out {index}))')
        assert typed[-1] in ("(queried eq refused)", "(queried eq undecided)"), typed


if __name__ == "__main__":
    main()
