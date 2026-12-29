#!/usr/bin/env python3
"""Exercise the selector in records produced by build_source_candidate.py."""

import argparse
from pathlib import Path
import subprocess
import tempfile


PAIR = ('(DEF "Pair" "348095b1e02d2b6e8fc10d72de7df6ecae913c6edf36d6783fa46805040164ee" '
        '0 (AR (SET) (AR (SET) (AR (AR (SET) (AR (SET) (SET))) (SET)))) '
        '(LAM (SET) (LAM (SET) (AP (AP (LAM (SET) (LAM (SET) '
        '(LAM (AR (SET) (AR (SET) (SET))) (AP (AP (DB 0) (DB 2)) (DB 1))))) '
        '(DB 1)) (DB 0)))) 1)\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--compiler", required=True, type=Path)
    args = parser.parse_args()
    compiler = args.compiler.resolve(strict=True)
    with tempfile.TemporaryDirectory() as work:
        source = Path(work) / "Tuple.mg"

        def export(text, status=0):
            source.write_text(text + "\n")
            run = subprocess.run([compiler, "-sexprinfo", source], cwd=work,
                                 capture_output=True, text=True)
            if run.returncode != status or run.stderr:
                raise AssertionError((text, run.returncode, run.stdout, run.stderr))
            return run.stdout

        pair = export("Definition Pair := fun x y : set => [x,y].")
        if pair != PAIR:
            raise AssertionError(pair)
        # A direct selector application gives an independent spelling.
        expanded = export("Definition Pair := fun x y : set => "
                          "fun k : set -> set -> set => k x y.")
        if expanded.split('"')[3] != pair.split('"')[3]:
            raise AssertionError(expanded)
        theorem = export(
            "Theorem all_pairs : forall P:((set->set->set)->set)->prop,\n"
            "  (forall p:(set->set->set)->set, P p) -> forall x y:set, P [x,y].\n"
            "let P. assume H. let x y. exact H [x,y].\nQed.")
        if not (theorem.startswith('(THM "all_pairs" ') and
                '\n(PROOF "all_pairs" ' in theorem and theorem.endswith("\n(QED)\n")):
            raise AssertionError(theorem)
        triple = export("Definition Triple := fun x y z : prop => [x,y,z].")
        if ('(LAM (AR (PROP) (AR (PROP) (AR (PROP) (PROP)))) '
            '(AP (AP (AP (DB 0) (DB 3)) (DB 2)) (DB 1)))') not in triple:
            raise AssertionError(triple)
        mixed = export("Definition Mixed := fun x : set => fun p : prop => [x,p].", 1)
        if "Type Error found prop expected set" not in mixed or "(DEF " in mixed:
            raise AssertionError(mixed)
    print("PASS: tuple export, explicit selector, checked application, ternary selector and mixed-type refusal")


if __name__ == "__main__":
    main()
