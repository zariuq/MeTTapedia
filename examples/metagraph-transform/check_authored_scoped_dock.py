#!/usr/bin/env python3
"""Compare an authored binder move and ground guard controls on real CeTTa spaces."""

import argparse
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import parse, require, variables


ROOT = Path(__file__).resolve().parent
NEED = "dock-probe-need-apart"
APART = "dock-probe-apart"
WIRE = "dock-wire-"


def show(a):
    return "(" + " ".join(map(show, a)) + ")" if isinstance(a, tuple) else a


def encode(a):
    if isinstance(a, tuple):
        return tuple(map(encode, a))
    if a.startswith('"'):
        require(re.fullmatch(r'"[\w/.-]*"', a), ("expected a literal label", a))
        return a
    if a.startswith("$"):
        return a
    # Keep compiler tuple and other data heads inert, including the comma.
    return WIRE + a.encode().hex()


def decode(a):
    if isinstance(a, tuple):
        return tuple(map(decode, a))
    if a.startswith('"'):
        return a
    require(a.startswith(WIRE), ("unexpected hosted wire symbol", a))
    return bytes.fromhex(a[len(WIRE):]).decode()


def encode_rule(rule):
    _, name, *clauses = rule
    return "rule", encode(name), *((mode, *map(encode, atoms)) for mode, *atoms in clauses)


def invoke(cmd, source=None, env=None, *, timeout=30):
    result = subprocess.run(cmd, input=source, text=True, capture_output=True, timeout=timeout, env=env)
    if result.returncode or result.stderr:
        raise ValueError((cmd[1:4], result.returncode, result.stderr[:400], result.stdout[:500]))
    return result.stdout.splitlines()


def split(text):
    forms = [parse(x) for x in text.splitlines() if x.strip() and not x.lstrip().startswith(";")]
    require(forms[:2] == [("store", "set"), ("step", "every")], "expected synchronous set execution")
    rules, facts = [], []
    for form in forms[2:]:
        if form[0] != "rule":
            require(form[0] not in {NEED, APART} and not variables(form), ("unexpected fact", form))
            facts.append(form)
            continue
        _, name, *clauses = form
        reads, makes, checks = [], [], []
        for kind, *args in clauses:
            if kind == "read":
                reads.extend(args)
            elif kind == "make":
                makes.extend(args)
            elif kind == "check":
                for check in args:
                    op, a, b = check
                    require(op == "/=", ("unsupported ground guard", check))
                    checks.append((a, b))
            else:
                raise ValueError(("not a fixed positive guard", kind, name))
        require(variables(tuple(makes + checks)) <= variables(tuple(reads)), ("open conclusion", name))
        require(all(atom[0] not in {NEED, APART} for atom in reads + makes), ("reserved predicate", name))
        if checks:
            rules.append(("rule", f"dock-probe-ask-{name}", ("read", *reads),
                          ("make", *((NEED, a, b) for a, b in checks))))
        rules.append(("rule", name, ("read", *reads, *((APART, a, b) for a, b in checks)), ("make", *makes)))
    names = [name for _, name, *_ in rules]
    require(len(names) == len(set(names)), "generated rule name collision")
    return rules, facts


def hosted(binary, rules, facts, lang, backend, mode, fuel=256):
    # Only actual requests from the hosted store are supplied with ground
    # comparisons. Nothing here consults the reference result.
    prefix = ["!(import! &self (library lib_transform))", "!(bind! &dock (new-space set))"]
    query = ("!(let $status (saturate &dock " + show(tuple(map(encode_rule, rules))) +
             f" {fuel}) (checked $status (collapse (get-atoms &dock))))")
    cmd = [binary, "--lang", lang, "--profile", "extended", "--space-engine", backend, "/dev/stdin"]
    env = dict(os.environ, CETTA_EXEC_SATURATION_REFERENCE=mode)
    settled, proved = set(), set()
    for stage in range(10):
        body = [*(f"!(add-atom &dock {show(encode(fact))})" for fact in (*facts, *sorted(proved, key=show))), query]
        last = invoke(cmd, "\n".join(prefix + body) + "\n", env)[-1]
        obs = parse(last[1:-1] if lang == "he" else last)
        require(len(obs) == 3 and obs[:2] == ("checked", "complete"), (lang, backend, last[:120]))
        atoms = decode(obs[2])
        require(len(atoms) == len(set(atoms)) and not any(variables(f) for f in atoms),
                ("not a ground set", lang, backend))
        asks = {f[1:] for f in atoms if f[0] == NEED}
        new = asks - settled
        new_proofs = {(APART, a, b) for a, b in new if a != b}
        settled |= new
        if not new_proofs:
            return {f for f in atoms if f[0] not in {NEED, APART}}, stage + 1, len(settled), len(proved)
        proved |= new_proofs
    raise ValueError("ground requests did not finish")


def compare(binary, program, demanded=None, *, reached=("1",), fuel=256):
    ref = invoke([binary, "--lang", "tcalc", program])
    require("(finished true)" in ref[-1], ("incomplete", ref[-1]))
    outcome, = [parse(ln)[1:] for ln in ref if ln.startswith("(outcome ")]
    expected = set(outcome)
    require(len(outcome) == len(expected), "reference published duplicate facts")
    markers = {fact[1] for fact in expected if fact[0] == "reached"}
    require(markers == set(reached), ("wrong scope or guard result", program.name, markers, reached))
    rules, facts = split(program.read_text(encoding="utf-8"))
    for lang in ("he", "petta"):
        for backend in ("native", "native-candidate-exact"):
            for mode in ("0", "1"):
                projected, stages, asked, passed = hosted(binary, rules, facts, lang, backend, mode, fuel)
                missing, extra = expected-projected, projected-expected
                require(not missing and not extra,
                        (lang, backend, mode, len(missing), len(extra), next(iter(missing or extra), None)))
                if demanded is not None:
                    require((asked, passed) == demanded, ("wrong guard requests", asked, passed))
                print(f"{program.stem}/{lang}/{backend}/{mode}: {len(projected)} facts; "
                      f"{stages} stages; {asked} guard pairs, {passed} apart")
    return expected


def compile_module(binary, library, output):
    start = '"Start"(^."Board"({"Parcel"(^.#1), "Dock"(^.[]), "Parcel"(^.#1), "Dock"(^.[])}))'
    good = '"Arrived"(^."Board"({"Dock"(^.["Parcel"(^.#2)]), "Parcel"(^.#1), "Dock"(^.[])}))'
    captured = good.replace("#2", "#1")
    q = json.dumps
    source = (f'!(import! &self {q(str(library))})\n'
              f'!(collapse (tcalc:gslt-reach-write {q(str(ROOT / "ScopedDock.module"))} "" LNil '
              f'"World" {q(start)} 1 (LCons {q(good)} (LCons {q(captured)} LNil)) LNil {q(str(output))}))\n')
    got = invoke([binary, "--lang", "petta", "--profile", "extended", "/dev/stdin"], source)
    require(got[-1] == f'((tcalc:gslt-written {q(str(output))}))' and output.is_file(),
            ("authored compiler did not emit a program", got[-1]))


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("binary", type=Path)
    p.add_argument("--library", type=Path, help="compiler entry point, default: lib/tcalc_gslt.metta beside the binary")
    p.add_argument("--work-dir", type=Path, required=True, help="existing directory for transient emitted programs")
    opts = p.parse_args()
    binary = opts.binary.resolve(strict=True)
    library = (opts.library or binary.parent / "lib/tcalc_gslt.metta").resolve(strict=True)
    with TemporaryDirectory(prefix="scoped-dock-", dir=opts.work_dir.resolve(strict=True)) as scratch:
        program = Path(scratch) / "ScopedDock.tcalc"
        compile_module(binary, library, program)
        compare(binary, program, None)
    compare(binary, ROOT / "scoped-guard-witness.tcalc", (2, 1))


if __name__ == "__main__":
    main()
