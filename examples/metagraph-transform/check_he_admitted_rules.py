"""Verify the reached HE = and =% lease without evaluating a body twice."""

import argparse
import json
from pathlib import Path
import re
import tempfile

from build_checked_equation_application import manifest, match
from check_he_checked_visit import check_run, environment, run
from check_he_equation_check_pair import require

HERE = Path(__file__).resolve().parent
PLAIN = """(=% (gate a) fixed)
(= (gate a) ordinary)
(=% (gate $x) (value $x))
!(collapse (gate $q))
!(collapse (gate a))
!(collapse (gate b))
"""
PLAIN_EXPECTED = "[(ordinary (value $q))]\n[(fixed ordinary (value a))]\n[((value b))]\n"
EFFECTS_EXPECTED = """ordinary-effect
directional-effect
ordinary-effect
later-effect
[(ordinary-body (kept $open $private))]
[(ordinary-body)]
[(first later)]
[(first)]
[(kept-operator $argument)]
"""


def admitted_only(verdicts):
    return {key: count for key, count in verdicts.items() if key[0].startswith("admitted-")}


def native(build, reports):
    exe, faulty = build / "admitted-visit", build / "admitted-fault"
    original, verdicts = check_run([exe], reports / "inactive")
    require(len(original.splitlines()) == 4 and not verdicts, (original, verdicts))
    for mode, complete, stopped, offered, unsupported in (
        ("checked", 20, 8, 28, 4), ("sampled:2", 12, 4, 20, 0)
    ):
        output, verdicts = check_run([exe], reports / mode, mode)
        expected = {("admitted-complete", "agree"): complete, ("admitted-stopped", "agree"): stopped,
                    ("admitted-rigid-offer", "agree"): offered}
        if unsupported:
            expected["admitted-complete", "not-covered unsupported-shape"] = unsupported
        require(output == original and verdicts == expected, (mode, verdicts))
    faults = ("admitted-wrong-slot", "admitted-wrong-policy", "omit-offer", "wrong-frame")
    for fault in faults:
        output, verdicts = check_run([faulty], reports / fault, "checked", fault=fault)
        require(output == original and verdicts == {
            ("admitted-complete", "agree"): 4,  # the genuinely empty visits
            ("admitted-complete", "disagree"): 16,
            ("admitted-stopped", "disagree"): 8,
            ("admitted-complete", "not-covered unsupported-shape"): 4,
        }, (fault, verdicts))


def guest(build, reports):
    binary = build / "image/candidate/cetta"
    control = build / "image/reference/cetta"
    opts = ["--lang", "he", "--profile", "extended"]
    direct = {"CETTA_HE_SHARED_EXECUTION": "0"}
    for title, program in (("plain", ["-e", PLAIN]),
                           ("effectful", [HERE / "he-admitted-equation-check.metta"])):
        stock = run([control, *opts, *program], dict(environment(), **direct))
        require(not stock.stderr, stock.stderr)
        actual, verdicts = check_run([binary, *opts, *program], reports / title, "checked",
                                     cli=True, extra_env=direct)
        require(actual == stock.stdout and not any(
            verdict == "disagree" for _, verdict in verdicts), (title, actual, verdicts))
        observed = admitted_only(verdicts)
        if title == "plain":
            require(actual == PLAIN_EXPECTED and observed == {
                ("admitted-complete", "agree"): 3, ("admitted-rigid-offer", "agree"): 4,
            }, (actual, observed))
        else:
            # The allocator's printed private epoch is irrelevant here;
            # the native gate checks actual caller and fresh identities.
            require(re.sub(r"\$private#[0-9]+", "$private", actual) == EFFECTS_EXPECTED and observed == {
                ("admitted-complete", "agree"): 2, ("admitted-rigid-offer", "agree"): 1,
                ("admitted-complete", "not-covered unsupported-shape"): 5,
            }, (actual, observed))
    plain_profile = ["--lang", "he", "--profile", "he", "-e", "(=% (g a) inapplicable)\n!(g a)"]
    output, verdicts = check_run([binary, *plain_profile], reports / "inactive-profile", "checked",
                                 extra_env=direct)
    require(output == "[(g a)]\n" and not admitted_only(verdicts), (output, verdicts))

    over = reports / "budget.metta"
    over.write_text("(=% (wide $t) (kept $t))\n" +
                    "".join(f"(unrelated p{i})\n" for i in range(4100)) +
                    "!(collapse (wide $caller))\n")
    stock = run([control, *opts, over], dict(environment(), **direct))
    output, verdicts = check_run([binary, *opts, over], reports / "budget", "checked",
                                 extra_env=direct)
    require(not stock.stderr and output == stock.stdout == "[((kept $caller))]\n" and
            admitted_only(verdicts) == {("admitted-complete", "not-covered resource"): 1},
            (output, verdicts))


def oracle(build, reports, vectors):
    rows = json.loads(vectors.read_text())["cases"]
    offers = sum(r["matches"] for r in rows)
    require(len(rows) == 144 and 0 < offers < len(rows), ("insensitive oracle", len(rows), offers))
    guest = reports / "oracle.metta"
    guest.write_text("\n".join([*(r["rule"] for r in rows), *(r["call"] for r in rows)]) + "\n")
    expected = "\n".join(r["expected"] for r in rows) + "\n"
    args = ["--lang", "he", "--profile", "extended", guest]
    direct = {"CETTA_HE_SHARED_EXECUTION": "0"}
    stock = run([build / "image/reference/cetta", *args], dict(environment(), **direct))
    observed, report = check_run([build / "image/candidate/cetta", *args], reports / "oracle",
                                 "checked", extra_env=direct)
    require(not stock.stderr and len(observed.splitlines()) == len(rows), "oracle output length")
    for i, (found, previous, want) in enumerate(zip(
        observed.splitlines(), stock.stdout.splitlines(), expected.splitlines(), strict=True)):
        require(found == previous == want, ("oracle result", i, found, previous, want))
    require(admitted_only(report) == {
        ("admitted-complete", "agree"): len(rows),
        ("admitted-rigid-offer", "agree"): offers,
    }, report)
    print(f"Portable oracle: {len(rows)} host calls, {offers} rigid offers, same caller images.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    p.add_argument("--vectors", type=Path, default=HERE / "he-admitted-vectors.json",
                   help="portable data from HEAdmittedOracle.lean")
    a = p.parse_args()
    build = a.build.resolve(strict=True)
    pins = manifest(build)
    for file in ("admitted-visit", "admitted-fault"):
        match(build / file, pins[file])
    match(build / "image/candidate/cetta", pins["checked"])
    match(build / "image/reference/cetta", pins["stock-control"])
    with tempfile.TemporaryDirectory(prefix="admitted-rule-check-", dir=build) as temp:
        reports = Path(temp)
        native(build, reports)
        guest(build, reports)
        oracle(build, reports, a.vectors)
    print("HE mixed visitor: 20 complete, 8 stops, 28 rigid offers, 4 explicit shape declines.")
    print("Four mutations refused; stock guest answers, effects and directional admission preserved.")
    print("Beyond the reference budget, the answer is served without a coverage claim.")


if __name__ == "__main__":
    main()
