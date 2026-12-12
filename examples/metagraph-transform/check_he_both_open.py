"""Compare whole open binding images at the original HE offer."""

import argparse
import json
from pathlib import Path
import tempfile

from build_checked_equation_application import manifest, match
from check_equation_emission_vectors import parse
from check_he_checked_visit import check_run, environment, run
from check_he_equation_check_pair import require
from check_petta_ordinary_checked import alpha_term

HERE = Path(__file__).resolve().parent
DIRECT = {"CETTA_HE_SHARED_EXECUTION": "0"}
PLAIN = "(= (join-open (box $x) $x) (out $x $private $private))\n"
CALL = "!(collapse (let $body (join-open $left $right) (quote (seen $left $right $body))))\n"
CYCLE = "(= (cycle (f $x) $x) cycle-body)\n!(collapse (cycle $q $q))\n"


def oracle(reference, candidate, directory, source):
    rows = json.loads(source.read_text())["cases"]
    wanted = [r["expected"] for r in rows]
    offers = sum(r["matches"] for r in rows)
    require(len(rows) == 144 and 0 < offers < len(rows), ("insensitive portable data", offers))
    guest = directory / "open-vectors.metta"
    guest.write_text("\n".join([*(r["rule"] for r in rows), *(r["call"] for r in rows)]) + "\n")
    for profile, planner in (("he", "off"), ("extended", "off"), ("extended", None)):
        args = ["--lang", "he", "--profile", profile, guest]
        opts = dict(environment(), **DIRECT)
        if planner is not None:
            opts["CETTA_HE_MATCH_DECISION"] = planner
        stock = run([reference, *args], opts)
        observed, verdicts = check_run([candidate, *args], directory / f"{profile}-{planner}", "checked",
                                       planner=planner, extra_env=DIRECT)
        require(not stock.stderr and stock.stdout == observed, ("stock guest changed", profile, planner))
        for i, (actual, expected) in enumerate(zip(observed.splitlines(), wanted, strict=True)):
            require(actual.startswith("[") and actual.endswith("]") and
                    alpha_term(parse(actual[1:-1])) == alpha_term(parse(expected)),
                    ("joint body/caller word", profile, planner, i, actual, expected))
        require(verdicts.get(("both-open-offer", "agree"), 0) == offers and
                not any(grade != "agree" for _, grade in verdicts) and
                (planner is not None or verdicts.get(("planned-offer", "agree"), 0) >= offers),
                ("portable oracle missing original offers", profile, planner, verdicts))
    print(f"Portable oracle: {len(rows)} HE calls, {offers} original projected words, fallback and planned.")


def controls(reference, candidate, fault, directory):
    opts = ["--lang", "he", "--profile", "extended", "-e"]
    env = dict(environment(), **DIRECT)
    mixed = "(=% (join-open $x impossible) never)\n"
    for marker, program, count in (("plain", PLAIN + CALL, "complete"),
                                   ("mixed", mixed + PLAIN + CALL, "admitted-complete")):
        original = run([reference, *opts, program], env)
        visible, receipts = check_run([candidate, *opts, program], directory / marker, "checked",
                                      extra_env=DIRECT)
        require(not original.stderr and visible == original.stdout and
                receipts.get((count, "agree"), 0) > 0 and
                receipts.get(("both-open-offer", "agree"), 0) == 1 and
                not any(grade == "disagree" for _, grade in receipts),
                (marker, visible, receipts))
        bad, caught = check_run([fault, *opts, program], directory / f"{marker}-mutated", "checked",
                               fault="open-shift-caller", extra_env=DIRECT)
        require(bad == visible and caught.get((count, "disagree"), 0) == 1 and
                ("both-open-offer", "agree") not in caught, ("lost caller anchor", marker, caught))
    original = run([reference, *opts, CYCLE], env)
    visible, receipt = check_run([candidate, *opts, CYCLE], directory / "cycle", "checked",
                                 extra_env=DIRECT)
    require(not original.stderr and visible == original.stdout == "[((cycle $q $q))]\n" and
            receipt == {("complete", "not-covered unsupported-shape"): 1},
            ("an occurs loop was claimed verified", visible, receipt))
    schema = " ".join(f"$schema{i}" for i in range(26))
    caller = " ".join(f"$caller{i}" for i in range(26))
    wide = f"(= (wide-open {schema}) (published $schema0))\n!(wide-open {caller})\n"
    original = run([reference, *opts, wide], env)
    visible, receipt = check_run([candidate, *opts, wide], directory / "wide", "checked",
                                 extra_env=DIRECT)
    require(not original.stderr and visible == original.stdout == "[(published $caller0)]\n" and
            receipt == {("complete", "not-covered resource"): 1,
                        ("complete", "agree"): 1},  # the later, empty published lookup
            ("reference graph bound changed or certified native work", visible, receipt))
    print("Both native routes reject a shifted caller receipt. The occurs case remains explicitly uncovered.")
    print("The finite reference graph's capacity refusal leaves the native answer intact.")


def stopped(exe, directory):
    baseline, dormant = check_run([exe], directory / "native-dormant")
    observed, counts = check_run([exe], directory / "native-checked", "checked")
    require(len(baseline.splitlines()) == 4 and observed == baseline and not dormant and counts == {
        ("complete", "agree"): 4, ("stopped", "agree"): 8, ("both-open-offer", "agree"): 20,
    }, (observed, counts))
    print("Both store widths and both backends: four complete reads, eight native stops.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    p.add_argument("--vectors", type=Path, default=HERE / "he-both-open-vectors.json")
    a = p.parse_args()
    build = a.build.resolve(strict=True)
    pins = manifest(build)
    files = ("image/reference/cetta", "image/candidate/cetta", "fault")
    for file, pin in zip(files, ("stock-control", "checked", "fault"), strict=True):
        match(build / file, pins[pin])
    native = build / "both-open-native"
    match(native, pins[native.name])
    with tempfile.TemporaryDirectory(prefix="he-both-open-", dir=build) as temp:
        directory = Path(temp)
        reference, candidate, fault = (build / f for f in files)
        stopped(native, directory)
        controls(reference, candidate, fault, directory)
        oracle(reference, candidate, directory, a.vectors)


if __name__ == "__main__":
    main()
