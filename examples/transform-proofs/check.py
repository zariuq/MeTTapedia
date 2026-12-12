"""Check an authored .tcalc file with CeTTa, Agda, Lean, Rocq and stock Micromath."""

import argparse
from contextlib import redirect_stdout
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from proof_source import HERE, PROJECT, read_source, frozen, read_sexpr, render
from micromath import Receiver
from dependent import Families


def choose(tool, fallback):
    return os.environ.get(tool.upper()) or shutil.which(tool) or str(fallback)


def execute(cmd, directory):
    p = subprocess.run(cmd, cwd=directory, text=True, capture_output=True)
    if p.returncode:
        raise ValueError(f"{Path(cmd[0]).name} refused\n{p.stdout}{p.stderr}")
    return p.stdout


def native_run(source, cetta, directory, *, prepared=False, measure=False):
    def sexpr(x):
        return "(" + " ".join(map(sexpr, x)) + ")" if isinstance(x, tuple) else x

    forms = source.forms
    if prepared:
        forms = [("binary", n) for n in source.opaque]
        forms.extend(("body", n, expr) for n, expr in source.definitions.items())
        forms.extend(("goal", n, *goal) for n, goal in source.claims.items())
    prelude = "dependent-proofs.tcalc" if isinstance(source, Families) else "binary-proofs.tcalc"
    program = directory / "program.tcalc"
    program.write_text((HERE / prelude).read_text() + "\n" + "\n".join(map(sexpr, forms)) + "\n")
    profile = "step=one;observe=run" if measure else "step=every;observe=outcomes"
    lines = execute(
        [cetta, "--lang", "tcalc", "--profile", profile, program], directory
    ).splitlines()
    if not lines or "(finished true)" not in lines[-1]:
        raise ValueError("Transform exploration incomplete")
    if measure:
        states = [line for line in lines if line.startswith("(state ")]
        if not states:
            raise ValueError("missing Transform run")
        final = states[-1]
        transitions = len(states) - 1
    else:
        (final,) = [line for line in lines if line.startswith("(outcome ")]
        transitions = None
    facts = frozen(read_sexpr(final))[1:]
    return facts, transitions, len(facts) - len(forms)


def transform(source, cetta, directory):
    return native_run(source, cetta, directory)[0]


def show_ledger(source, cetta, directory, reference):
    def observed(facts):
        return {f for f in facts if f[0] in ("typed", "returns", "aligned", "proved")}

    for label, prepared in [("authored", False), ("pre-elaborated", True)]:
        if prepared and isinstance(source, Families):
            continue
        facts, steps, made = native_run(source, cetta, directory, prepared=prepared, measure=True)
        if observed(facts) != observed(reference):
            raise ValueError(f"{label} route changed the observed proofs")
        print(
            f"{label}: {steps} single firings, {made} additional distinct atoms, "
            f"{len(observed(facts))} typing, conversion or proof facts"
        )

    # Re-run each prefix to attribute costs without changing the execution rules.
    for i, form in enumerate(source.forms):
        if form[0] != "prove":
            continue
        before = type(source).read(source.forms[:i])
        after = type(source).read(source.forms[: i + 1])
        _, old_steps, old_atoms = native_run(before, cetta, directory, measure=True)
        _, new_steps, new_atoms = native_run(after, cetta, directory, measure=True)
        print(
            f"  {form[1]}: +{new_steps - old_steps} firings, +{new_atoms - old_atoms} derived atoms "
            "on extending the authored prefix"
        )


def rich_check(contents, directory, workspace, language):
    if language == "lean":
        p = directory / "Proofs.lean"
        cmd = [choose("lean", "lean"), p]
        cwd = PROJECT / "lean/mettapedia"
    elif language == "rocq":
        p = directory / "Proofs.v"
        cmd = [choose("rocq", "rocq"), "c", p]
        cwd = directory
    else:
        p = directory / "Proofs.agda"
        cmd = [
            choose("agda", workspace / "repos/agda-2.8.0.2/bin/agda"),
            "--no-libraries",
            "-i",
            directory,
            p,
        ]
        cwd = directory
    p.write_text(contents)
    execute(cmd, cwd)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", type=Path, nargs="?", default=HERE / "exchange.tcalc")
    parser.add_argument("--emit", choices=("lean", "rocq", "agda", "micromath"))
    parser.add_argument("--ledger", action="store_true", help="compare measured single-step runs")
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--stock", type=Path)
    args = parser.parse_args()
    source = read_source(args.file.read_text())
    if not source.claims:
        raise ValueError("the file has no theorems")
    workspace = PROJECT.parent
    cetta = args.cetta or choose(
        "cetta", workspace / "hyperon/cetta-megalodon-source-20261104/cetta"
    )
    stock = args.stock or Path(os.environ.get("MICROMATH_ROOT", workspace / "repos/Micromath"))
    with tempfile.TemporaryDirectory() as d:
        directory = Path(d)
        facts = transform(source, Path(cetta).resolve(), directory)
        if args.ledger:
            with redirect_stdout(sys.stderr if args.emit else sys.stdout):
                show_ledger(source, Path(cetta).resolve(), directory, facts)
        if isinstance(source, Families):
            if args.emit == "micromath":
                raise ValueError(
                    "dependent transport requires a type family; no Micromath interpretation is supplied"
                )
            outputs = {lang: source.render(lang, facts) for lang in ("agda", "lean", "rocq")}
        else:
            if args.emit in ("agda", "lean", "rocq"):
                for n, (left, r, witness) in source.claims.items():
                    if ("proved", n, left, r, witness) not in facts:
                        raise ValueError(f"Transform produced no proof of {n}")
                print(render(source, args.emit), end="")
                return
            outputs = {lang: render(source, lang) for lang in ("agda", "lean", "rocq")}
            receiver = Receiver(source, facts, stock.resolve(), directory)
            for n in source.claims:
                if n not in receiver.goals:
                    raise ValueError(f"Transform produced no proof of {n}")
                initial_slots = len(receiver.instructions)
                slot = receiver.proof(n)
                if args.ledger:
                    print(
                        f"  {n}: +{len(receiver.instructions) - initial_slots} Micromath definition/inference slots",
                        file=sys.stderr if args.emit else sys.stdout,
                    )
                if not args.emit:
                    print(f"{n}: stock Micromath checked {receiver.read(slot)} at slot {slot}")
            if args.emit == "micromath":
                for n in source.opaque:
                    print(f"# {n} is symbol {receiver.symbols[n]}")
                    print("OPAQUE")
                ops = {
                    "define": "DEF",
                    "refl": "REFL",
                    "substitute1": "SUB1",
                    "substitute2": "SUB2",
                    "proj1": "PROJ1",
                    "proj2": "PROJ2",
                }
                for rule, operands, dest in receiver.instructions:
                    print(ops[rule], *operands, dest)
                for n in source.claims:
                    print(f"# {n} is slot {receiver.proof(n)}")
                return
        if args.emit:
            print(outputs[args.emit], end="")
            return
        for lang, text in outputs.items():
            rich_check(text, directory, workspace, lang)
            print(f"{lang}: checked {len(source.claims)} theorems")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as exc:
        sys.exit(str(exc))
