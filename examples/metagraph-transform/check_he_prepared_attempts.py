"""Verify head, pruning, and scalar-guard receipts at the original HE cursor."""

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
ROUTE = "evaluator.he-prepared-attempts"
FIXTURE = HERE / "he-prepared-attempts.metta"
POINTS = ("head-image", "head-miss", "head-prune", "head-defer",
          "guard-keep", "guard-refuse", "guard-defer")
UNKNOWN = "not-covered unsupported-prepared-source"


def check(executable, args, report, *, fault=None, guard_reference=False):
    env = environment()
    for key in ("CETTA_PRIVATE_PREPARED_TRAIL", "CETTA_PREPARED_ATTEMPT_FAULT",
                "CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE"):
        env.pop(key, None)
    env.update(CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(report))
    if fault:
        env["CETTA_PREPARED_ATTEMPT_FAULT"] = fault
    if guard_reference:
        env["CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE"] = "1"
    result = run([executable, *args], env)
    require(not result.stderr, result.stderr)
    header,*body = report.read_text().splitlines()
    require(header == f"(check-run ({ROUTE} checked))", header)
    counts,seen = Counter(),set()
    for line in body:
        found = re.fullmatch(rf"\(check {re.escape(ROUTE)} (\S+) (.+) ([0-9]+)\)",line)
        require(found is not None, line)
        point,status,n = found.groups()
        require(point in POINTS and (point,status) not in seen, line)
        seen.add((point,status))
        if int(n):
            counts[point,status] = int(n)
    return result.stdout,counts


def matrix_input(path, cases):
    fields = [(row["name"],row["call"],*row["answers"]) for row in cases]
    require(all("\t" not in v and "\n" not in v for row in fields for v in row),
            "malformed fixture scalar")
    path.write_text("".join("\t".join(row)+"\n" for row in fields))
    return "".join(f'{r["name"]}: complete after {len(r["answers"])} loans and '
                   f'{len(r["answers"])} constructions\n' for r in cases)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--vectors", type=Path, default=HERE / "he-prepared-guard-vectors.json")
    args = parser.parse_args()
    build = args.build.resolve(strict=True)
    pins = manifest(build)
    baseline, observed = (build/f"image/{role}/cetta" for role in ("reference","candidate"))
    match(baseline,pins["stock-control"])
    match(observed,pins["checked"])
    for binary in ("attempt-control","attempt-observed","attempt-fault"):
        match(build/binary,pins[binary])

    with tempfile.TemporaryDirectory(prefix="prepared-attempts-",dir=build) as temp:
        d = Path(temp)
        for profile in ("he","extended"):
            guest = ["--lang","he","--profile",profile,FIXTURE]
            plain = run([baseline,*guest])
            active,count = check(observed,guest,d/profile)
            require(not plain.stderr and active == plain.stdout and count == {
                ("head-image","agree"):10, ("head-miss","agree"):6, ("head-prune","agree"):4,
            }, ("authored HE body was mistakenly certified as a lifted guard",profile,count))
        print("Both HE profiles: 10 live binding images, six reached misses and four checked skips.")

        mixed = d/"mixed.metta"
        mixed.write_text(FIXTURE.read_text()+"\n"+OPEN_RULE+OPEN_CALL)
        guest = ["--lang","he","--profile","extended",mixed]
        unprepared = "evaluator.he-equation-visit"
        prepared = "evaluator.he-prepared-source"
        report = d/"mixed"
        direct = dict(environment(),CETTA_HE_SHARED_EXECUTION="0")
        plain = run([baseline,*guest],direct)
        active = run([observed,*guest],dict(direct,
            CETTA_CHECK=f"{unprepared}=checked,{prepared}=checked,{ROUTE}=checked",
            CETTA_CHECK_REPORT=str(report)))
        checks = report.read_text().splitlines()
        require(not (plain.stderr or active.stderr) and plain.stdout==active.stdout and
                f"(check {unprepared} both-open-offer agree 1)" in checks and
                f"(check {prepared} selected-source agree 8)" in checks and
                f"(check {ROUTE} head-image agree 8)" in checks and
                not any(" disagree " in line and not line.endswith(" 0)") for line in checks),
                ("mixing source, binding, and ordinary open checks changed execution",checks))
        print("The original open visitor and both prepared observers coexist in one guest.")

        control = run([build/"attempt-control"])
        native,count = check(build/"attempt-observed",[],d/"native")
        require(not control.stderr and native == control.stdout and native.splitlines() == [
            "kept: complete after 2 loans and 2 constructions",
            "refuted: complete after 0 loans and 0 constructions",
            "int64: complete after 2 loans and 2 constructions",
            "non-integer: complete after 2 loans and 2 constructions",
            "undecided: defer after 0 loans and 0 constructions",
        ], ("original producer or owned return changed",native))
        require(count == {
            ("head-image","agree"):7, ("head-miss","agree"):4, ("head-prune","agree"):4,
            ("guard-keep","agree"):4, ("guard-refuse","agree"):2,
            ("head-image",UNKNOWN):2, ("head-miss",UNKNOWN):1, ("head-prune",UNKNOWN):1,
            ("guard-keep",UNKNOWN):2, ("guard-defer",UNKNOWN):1,
        }, ("wrong guard or unsupported-shape observations",count))
        print("Primitive guard scope: both polarities checked, non-integer cases and a real deferral uncovered.")

        cases = json.loads(args.vectors.read_text())["cases"]
        require(len(cases)==128 and any(not row["answers"] for row in cases) and
                any(len(row["answers"])==2 for row in cases), "weak guard data")
        path = d/"vectors.tsv"
        want = matrix_input(path,cases)
        control = run([build/"attempt-control",path])
        active,count = check(build/"attempt-observed",[path],d/"matrix")
        kept = sum(len(row["answers"]) for row in cases)
        require(not control.stderr and active == control.stdout == want and count == {
            ("head-image","agree"):2*len(cases), ("head-miss","agree"):len(cases),
            ("head-prune","agree"):len(cases), ("guard-keep","agree"):kept,
            ("guard-refuse","agree"):2*len(cases)-kept,
        }, ("signed guarded matrix did not match the independent oracle",count))
        print(f"{len(cases)} signed cases: {kept} kept and {2*len(cases)-kept} refuted guards.")
        untouched,lowering_off = check(build/"attempt-observed",[path],d/"unlifted",guard_reference=True)
        require(untouched==want and lowering_off == {
            ("head-image","agree"):2*len(cases), ("head-miss","agree"):len(cases),
            ("head-prune","agree"):len(cases),
        }, ("one of the unlifted bodies was missed or certified as a lifted guard",lowering_off))

        expected = {
            "captured-slot":{"head-image"},
            "guard-operand":{"guard-keep","guard-refuse"},
            "guard-decision":{"guard-keep","guard-refuse"},
        }
        for fault,points in expected.items():
            unchanged,bad = check(build/"attempt-fault",[],d/fault,fault=fault)
            require(unchanged == native and {p for p,label in bad if label=="disagree"} == points,
                    ("native observer did not reject forged evidence",fault,bad))
        equal = [row for row in cases if row["call"] == "(attempt-host 0 0)"]
        require(len(equal)==1, "missing equal-valued binding case")
        equal_path = d/"equal.tsv"
        equal_want = matrix_input(equal_path,equal)
        unchanged,bad = check(build/"attempt-fault",[equal_path],d/"alias",fault="slot-alias")
        require(unchanged==equal_want and bad["head-image","disagree"]==2,
                ("equal values concealed fused source variables",bad))
        print("Four observer corruptions refused without replaying or changing the guest.")


if __name__ == "__main__":
    main()
