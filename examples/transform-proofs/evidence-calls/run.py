#!/usr/bin/env python3
"""Reproduce the native call, its authority controls and independent readbacks."""

import argparse
import copy
import csv
import json
import os
import random
import statistics
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
LEAN = WORKSPACE / "Mettapedia/lean/mettapedia"
GUARD = WORKSPACE / "tools/lean_within_memory.sh"
TCALC = WORKSPACE / "tcalc"
MEGALODON = WORKSPACE / "repos/megalodon-1.13/bin/megalodon"
HOLDIR = Path(os.environ.get("HOLDIR", WORKSPACE / "CakeML/HOL4")).resolve()
POLY = WORKSPACE / "CakeML/polyml-local/lib"


def run(command, cwd, env=None):
    p = subprocess.run(
        list(map(str, command)),
        cwd=cwd,
        env=env,
        text=True,
        capture_output=True,
        check=False,
    )
    if p.returncode:
        raise RuntimeError(
            f"{command[0]} returned {p.returncode}\n{p.stdout}{p.stderr}"
        )
    return p.stdout


def term(expr, identity, wrapping):
    if expr == "x":
        return "x"
    count = 0
    while isinstance(expr, list) and expr[0] == "wrap":
        _, expr = expr
        count += 1
    if count:
        body = term(expr, identity, wrapping)
        # A run of identical contexts composes by its binary decomposition.
        # The receipt checker has already compared the expanded syntax.
        for i in range(count.bit_length()):
            if count & (1 << i):
                body = f"(pow{i} {wrapping} {body})"
        return body
    if expr[0] == "pow":
        _, exponent, child = expr
        if type(exponent) is not int or exponent < 0:
            raise ValueError("invalid prepared context")
        return f"(pow{exponent} {wrapping} {term(child, identity, wrapping)})"
    head, child = expr
    if head != "id":
        raise ValueError(f"unknown source operand {head}")
    return f"({identity} {term(child, identity, wrapping)})"


def endpoints(receipt, identity, wrapping):
    ports = [entry[1] for entry in receipt["ports"]]
    return [
        tuple(term(t, identity, wrapping) for t in (port[2], port[3])) for port in ports
    ] + [tuple(term(t, identity, wrapping) for t in receipt["answer"][4:6])]


def lean_source(receipt):
    (a, b), (_, c), (left, right) = endpoints(receipt, "ident", "w")
    result = [
        "namespace CheckedCall",
        "universe u",
        "def ident {A : Type u} (x : A) := x",
        "def pow0 {A : Type u} (w : A → A) (x : A) := w x",
        "theorem lift0 {A : Type u} (w : A → A) {x y : A} (p : x = y) :",
        "    pow0 w x = pow0 w y := congrArg w p",
    ]
    power = receipt["exponent"]
    for level in range(1, power + 1):
        prev = level - 1
        result += [
            f"def pow{level} {{A : Type u}} (w : A → A) (x : A) := pow{prev} w (pow{prev} w x)",
            f"theorem lift{level} {{A : Type u}} (w : A → A) {{x y : A}} (p : x = y) :",
            f"    pow{level} w x = pow{level} w y := lift{prev} w (lift{prev} w p)",
        ]
    return (
        "\n".join(
            result
            + [
                "theorem result {A : Type u} (w : A → A) (x : A) :",
                f"    {left} = {right} :=",
                f"  lift{power} w (Eq.trans (show {a} = {b} from rfl) (show {b} = {c} from rfl))",
                "#print axioms result",
                "end CheckedCall",
            ]
        )
        + "\n"
    )


def hotg_source(receipt):
    (a, b), (_, c), (left, right) = endpoints(receipt, "ident", "w")
    result = [
        "Definition equal : set -> set -> prop := fun x y:set => forall P:set->prop, P x -> P y.",
        "Definition ident : set -> set := fun x:set => x.",
        "Theorem identical : forall x:set, equal x x.",
        "exact (fun x P h => h).",
        "Qed.",
        "Theorem compose : forall x y z:set, equal x y -> equal y z -> equal x z.",
        "exact (fun x y z p q P h => q P (p P h)).",
        "Qed.",
        "Definition pow0 : (set->set) -> set -> set := fun w:set->set => w.",
        "Theorem lift0 : forall w:set->set, forall x y:set, equal x y -> equal (pow0 w x) (pow0 w y).",
        "exact (fun w x y p P h => p (fun z:set => P (w z)) h).",
        "Qed.",
    ]
    power = receipt["exponent"]
    for level in range(1, power + 1):
        prev = level - 1
        result += [
            f"Definition pow{level} : (set->set) -> set -> set := "
            f"fun w:set->set => fun x:set => pow{prev} w (pow{prev} w x).",
            f"Theorem lift{level} : forall w:set->set, forall x y:set, "
            f"equal x y -> equal (pow{level} w x) (pow{level} w y).",
            f"exact (fun w x y p => lift{prev} w (pow{prev} w x) (pow{prev} w y) (lift{prev} w x y p)).",
            "Qed.",
        ]
    return (
        "\n".join(
            result
            + [
                f"Theorem result : forall w:set->set, forall x:set, equal {left} {right}.",
                f"exact (fun w x => lift{power} w {a} {c} "
                f"(compose {a} {b} {c} (identical x) (identical x))).",
                "Qed.",
            ]
        )
        + "\n"
    )


def hol_source(receipt):
    def hol_term(expr):
        if expr == "x":
            return "x"
        if expr[0] == "pow":
            _, exponent, child = expr
            return f"(apply_power {exponent} {hol_term(child)})"
        head, child = expr
        if head == "id":
            return f"(combinSyntax.mk_I {hol_term(child)})"
        if head == "wrap":
            return f"(mk_comb(w,{hol_term(child)}))"
        raise ValueError(f"unknown HOL operand {head}")

    p, q = (entry[1] for entry in receipt["ports"])
    ans = receipt["answer"]
    exponent = receipt["exponent"]
    return f"""open HolKernel Parse boolLib bossLib;
val _ = load "combinSyntax";
val x = mk_var("x", alpha);
val w = mk_var("w", alpha --> alpha);
val v = mk_var("v", alpha);
fun power n = if n = 0 then w
              else let val f = power (n-1)
                   in mk_abs(v, mk_comb(f, mk_comb(f,v))) end;
fun apply_power n t = rhs(concl(DEPTH_CONV BETA_CONV (mk_comb(power n,t))));
fun unfold t = ISPEC t combinTheory.I_THM;
val p = unfold x;
val q = SYM (TRANS (unfold (combinSyntax.mk_I x)) (unfold x));
val _ = if aconv (concl p) (mk_eq({hol_term(p[2])},{hol_term(p[3])}))
       andalso aconv (concl q) (mk_eq({hol_term(q[2])},{hol_term(q[3])}))
       then () else raise Fail "wrong input proof";
val result = CONV_RULE (DEPTH_CONV BETA_CONV) (AP_TERM (power {exponent}) (TRANS p q));
val expected = mk_eq({hol_term(ans[4])},{hol_term(ans[5])});
val _ = if aconv (concl result) expected andalso null(hyp result)
        then print "HOL checked the call\\n" else raise Fail "wrong returned proof";
"""


def verify_receipt(receipt, view, exponent, negatives=()):
    print(
        run(
            [GUARD, "file", "-DwarningAsError=true", "--run", HERE / "Replay.lean",
             view, receipt, 18, 51, 1, exponent, *negatives],
            WORKSPACE,
        ),
        end="",
    )


def verify(receipt, view, out, exponent):
    original = json.loads(receipt.read_text())
    changes = {}
    for label in (
        "ports",
        "scope",
        "grant",
        "invocation",
        "endpoint",
        "support",
        "occurrence",
        "program",
    ):
        changes[label] = copy.deepcopy(original)
    changes["ports"]["ports"].reverse()
    changes["scope"]["answer"][1] += 1
    changes["grant"]["answer"][2] += 1
    changes["invocation"]["answer"][3] += 1
    changes["endpoint"]["answer"][4] = "x"
    changes["support"]["answer"][6][1] = changes["support"]["answer"][6][2]
    changes["occurrence"]["ports"][1][0] += 100
    changes["program"]["exponent"] += 1
    randomizer = random.Random(420)
    for i in range(32):
        trial = copy.deepcopy(original)
        position = randomizer.randrange(2)
        # Preserve the mathematics. Alter a port identity in the authority claim.
        trial["ports"][position][0] += randomizer.randrange(1, 1000)
        changes[f"identity-{i}"] = trial
    negatives = []
    for label, bad in changes.items():
        path = out / (label + "-refused.json")
        path.write_text(json.dumps(bad) + "\n")
        negatives.append(path)
    verify_receipt(receipt, view, exponent, negatives)

    lean = out / "Returned.lean"
    lean.write_text(lean_source(original))
    result = run([GUARD, "file", lean], WORKSPACE)
    if "does not depend on any axioms" not in result:
        raise ValueError("the Lean proof introduced assumptions")
    mega = out / "returned.mg"
    mega.write_text(hotg_source(original))
    stock = run([MEGALODON, "-sexprinfo", mega], out)
    if "(QED" not in stock or stock.count("(QED") != exponent + 4:
        raise ValueError("the stock HOTG checker did not finish the proof library")
    hol = out / "Returned.sml"
    hol.write_text(hol_source(original))
    env = {
        **os.environ,
        "LD_LIBRARY_PATH": str(POLY)
        + os.pathsep
        + os.environ.get("LD_LIBRARY_PATH", ""),
    }
    out_hol = run(
        [HOLDIR / "bin/hol", "run", "--holstate=" + str(HOLDIR / "bin/hol.state"), hol],
        out,
        env,
    )
    if "HOL checked the call" not in out_hol:
        raise ValueError("HOL did not certify the exported judgment")
    print("Lean, Megalodon and HOL4 checked the returned proof.")
    return original


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--exponent", type=int, default=8)
    parser.add_argument("--calls", type=int, default=32)
    parser.add_argument("--repeats", type=int, default=5)
    args = parser.parse_args()
    if args.repeats < 1:
        parser.error("--repeats must be positive")
    directory = args.out.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    run([GUARD, "build", "Mettapedia.Logic.TierZero.EvidenceCalls"], WORKSPACE)
    exe = directory / "checked_call"
    run(
        [
            os.environ.get("CC", "cc"),
            "-std=gnu11",
            "-O3",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            TCALC,
            TCALC / "tcalc.c",
            TCALC / "compiled/ordinary_flat_cesta_runtime.S",
            HERE / "checked_call.c",
            "-o",
            exe,
        ],
        TCALC / "compiled",
    )
    receipt = directory / "receipt.json"
    view = directory / "view.json"
    measurements = {}
    for trial in range(args.repeats):
        output = run(
            [exe, args.exponent, args.calls, receipt, view, trial % 4], directory
        )
        for r in csv.DictReader(output.splitlines(), delimiter="\t"):
            key = (r["route"], r["install_checks"], r["call_firings"])
            measurements.setdefault(key, []).append(r)
    print(
        "route\tinstall_checks\tcall_firings\tsetup_ms\tinstall_ms\tmedian_ms\tmin_ms\tmax_ms\twith_setup_ms"
    )
    for key, rows in measurements.items():
        times = [float(r["total_ms"]) for r in rows]
        setup = [float(r["setup_ms"]) for r in rows]
        install = [float(r["install_ms"]) for r in rows]
        inclusive = [a + b for a, b in zip(setup, times, strict=True)]
        print(
            *key,
            *(
                f"{value:.3f}"
                for value in (
                    statistics.median(setup),
                    statistics.median(install),
                    statistics.median(times),
                    min(times),
                    max(times),
                    statistics.median(inclusive),
                )
            ),
            sep="\t",
        )
    packed = verify(receipt, view, directory, args.exponent)
    inline_receipt = directory / "inline-receipt.json"
    inline_view = directory / "inline-view.json"
    run([exe, args.exponent, 1, inline_receipt, inline_view, 0, 0], directory)
    verify_receipt(inline_receipt, inline_view, args.exponent)
    inline = json.loads(inline_receipt.read_text())
    if endpoints(packed, "ident", "w") != endpoints(inline, "ident", "w"):
        raise ValueError("expanding the context changed the observed judgment")
    print(f"Compact receipt {receipt.stat().st_size} bytes, inline {inline_receipt.stat().st_size} bytes.")


if __name__ == "__main__":
    main()
