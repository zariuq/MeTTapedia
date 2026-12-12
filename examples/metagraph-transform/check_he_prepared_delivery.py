"""Verify an original prepared HE loan at installation and consumer acceptance."""
import argparse
from collections import Counter
import json
from pathlib import Path
import re
import tempfile

from build_checked_equation_application import manifest, match
from check_he_both_open import PLAIN as OPEN_RULE, CALL as OPEN_CALL
from check_he_checked_visit import environment, run
from check_he_equation_check_pair import require

HERE = Path(__file__).parent
ROUTE = "evaluator.he-prepared-delivery"
POINTS = ("install", "retained", "accept", "closure", "stop")
FIXTURE = HERE / "he-prepared-attempts.metta"


def delivery_environment():
    env = environment()
    for key in ("CETTA_PREPARED_DELIVERY_FAULT", "CETTA_PREPARED_ATTEMPT_FAULT",
                "CETTA_PRIVATE_PREPARED_TRAIL", "CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE"):
        env.pop(key, None)
    return env


def inspect(report):
    head, *body = report.read_text().splitlines()
    require(head == f"(check-run ({ROUTE} checked))", head)
    counts, seen = Counter(), set()
    for line in body:
        found = re.fullmatch(rf"\(check {re.escape(ROUTE)} (\S+) (.+) ([0-9]+)\)", line)
        require(found is not None, line)
        point, status, count = found.groups()
        require(point in POINTS and (point, status) not in seen, line)
        seen.add((point, status))
        if int(count):
            counts[point, status] = int(count)
    return counts


def checked(exe, args, report, *, fault=None, mode="checked"):
    env = dict(delivery_environment(), CETTA_CHECK=f"{ROUTE}={mode}", CETTA_CHECK_REPORT=str(report))
    if fault:
        env["CETTA_PREPARED_DELIVERY_FAULT"] = fault
    result = run([exe, *args], env)
    require(not result.stderr, result.stderr)
    if mode == "checked":
        return result.stdout, inspect(report)
    require(not report.exists(), "fast delivery route emitted a verdict")
    return result.stdout, Counter()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--vectors", type=Path, default=HERE / "he-prepared-delivery-vectors.json")
    args = parser.parse_args()
    build = args.build.resolve(strict=True)
    pins = manifest(build)
    reference, observed = (build/f"image/{role}/cetta" for role in ("reference", "candidate"))
    match(reference, pins["stock-control"])
    match(observed, pins["checked"])
    for part in ("delivery-control", "delivery-observed", "delivery-fault",
                 "owned-base.i", "owned-out.i", "eval-plain.i", "eval-out.i",
                 "prepared-base.i", "prepared-out.i"):
        match(build/part, pins[part])
    for a, b in (("owned-base.i", "owned-out.i"), ("eval-plain.i", "eval-out.i"),
                 ("prepared-base.i", "prepared-out.i")):
        require(pins[a] == pins[b], f"{a} changed with the observer compiled out")

    with tempfile.TemporaryDirectory(prefix="he-delivery-", dir=build) as temp:
        records = Path(temp)
        control = run([build/"delivery-control"], delivery_environment())
        require(not control.stderr, control.stderr)
        active, counts = checked(build/"delivery-observed", [], records/"original")
        expected = {(point, "agree"): n for point, n in zip(POINTS, (6, 1, 6, 6, 2))}
        require(active == control.stdout and counts == expected, (active, counts))
        for fault, point in (("role", "accept"), ("occurrence", "accept"), ("closure", "closure")):
            preserved, corrupted = checked(build/"delivery-fault", [], records/fault, fault=fault)
            want = expected.copy()
            want.pop((point, "agree"))
            want[point, "disagree"] = 6
            require(preserved == active and corrupted == want, (fault, corrupted))
        print("Original native custody: six installs/accepts, one retained loan, two distinct stops.")
        print("Equal-result slots, error roles and a vetoed final claim preserve execution. Three false records refused.")

        rows = json.loads(args.vectors.read_text())
        require([row["mask"] for row in rows] == list(range(64)) and
                any(row["pending"] for row in rows) and any(row["closed"] for row in rows),
                "incomplete demand-history oracle")
        oracle = "".join("\t".join(map(str, (row["mask"], row["issued"], row["accepted"],
            int(row["pending"]), int(row["closed"]), "".join(row["answers"])))) + "\n" for row in rows)
        alone = run([build/"delivery-control", "demand-history"], delivery_environment())
        active, counts = checked(build/"delivery-observed", ["demand-history"], records/"histories")
        accepted = sum(row["accepted"] for row in rows)
        require(not alone.stderr and alone.stdout == active == oracle and
                counts["install", "agree"] == sum(row["issued"] for row in rows) and
                counts["accept", "agree"] == counts["closure", "agree"] == accepted and
                counts["retained", "agree"] > 0 and
                all(status == "agree" for _, status in counts), ("demand schedule drift", counts))
        print(f"64 ordered demand schedules: {accepted} acceptances, every pending suffix agrees with Lean.")

        for profile in ("he", "extended"):
            flags = ["--lang", "he", "--profile", profile, FIXTURE]
            plain = run([reference, *flags], delivery_environment())
            active, counts = checked(observed, flags, records/profile)
            dormant, _ = checked(observed, flags, records/f"{profile}-fast", mode="fast")
            require(not plain.stderr and active == plain.stdout == dormant, (profile, active, plain))
            require(counts["accept", "agree"] > 0 and
                    counts["install", "agree"] == counts["accept", "agree"] == counts["closure", "agree"] and
                    all(status == "agree" for _, status in counts), (profile, counts))
            print(f"{profile}: {counts['accept', 'agree']} real accepted prepared returns.")

        mixed = records/"mixed.metta"
        mixed.write_text(FIXTURE.read_text() + "\n" + OPEN_RULE + OPEN_CALL)
        flags = ["--lang", "he", "--profile", "extended", mixed]
        run_env = dict(delivery_environment(), CETTA_HE_SHARED_EXECUTION="0")
        plain = run([reference, *flags], run_env)
        report = records/"mixed-report"
        first = "evaluator.he-equation-visit"
        last = "evaluator.he-prepared-attempts"
        result = run([observed, *flags], dict(run_env, CETTA_CHECK=f"{first}=checked,{last}=checked,{ROUTE}=checked",
                                            CETTA_CHECK_REPORT=str(report)))
        require(not (plain.stderr or result.stderr) and plain.stdout == result.stdout,
                "the original callers changed answers when observed together")
        observations = report.read_text().splitlines()
        require(f"(check {first} both-open-offer agree 1)" in observations and
                any(re.fullmatch(rf"\(check {re.escape(ROUTE)} accept agree [1-9][0-9]*\)", l)
                    for l in observations) and
                any(re.fullmatch(rf"\(check {re.escape(last)} head-image agree [1-9][0-9]*\)", l)
                    for l in observations) and
                not any(re.search(r" disagree [1-9][0-9]*\)$", l) for l in observations),
                ("some check did not reach its original caller", observations))
        print("An extended guest reaches original both-open, prepared decision and delivery checks together.")


if __name__ == "__main__":
    main()
