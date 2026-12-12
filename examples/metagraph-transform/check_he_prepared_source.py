"""Check the registered prepared-source route without observing body effects twice."""

import argparse
from collections import Counter
import re
from pathlib import Path
import tempfile

from build_checked_equation_application import manifest, match
from check_he_both_open import PLAIN as OPEN_RULE, CALL as OPEN_CALL
from check_he_checked_visit import environment, run
from check_he_equation_check_pair import require
from check_he_prepared_trails import FIXTURE, direct_import_trace, source_agrees
from check_he_prepared_origin_observer import assess, fixtures


ROUTE = "evaluator.he-prepared-source"


def checked(exe, args, report, *, prefix=None, mode="checked"):
    env = environment()
    env.pop("CETTA_PRIVATE_PREPARED_TRAIL", None)
    env.update(CETTA_CHECK=f"{ROUTE}={mode}", CETTA_CHECK_REPORT=str(report))
    if prefix:
        env["CETTA_PRIVATE_PREPARED_TRAIL"] = prefix
    result = run([exe,*args],env)
    if mode == "fast":
        require(not report.exists(), ("dormant observer reported data", report.name))
        return result,Counter()
    header,*body = report.read_text().splitlines()
    require(header == f"(check-run ({ROUTE} checked))", (header, report.name))
    data,seen = Counter(),set()
    for line in body:
        verdict = re.fullmatch(rf"\(check {re.escape(ROUTE)} (\S+) (.+) ([0-9]+)\)", line)
        require(verdict, ("wrong registry observation",line))
        point,status,count = verdict.groups()
        require(point in ("source-word","selected-source") and (point,status) not in seen, line)
        seen.add((point,status))
        if int(count):
            data[point,status] = int(count)
    return result,data


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    a = p.parse_args()
    build = a.build.resolve(strict=True)
    pins = manifest(build)
    reference,observed = (build/f"image/{role}/cetta" for role in ("reference","candidate"))
    match(reference,pins["stock-control"])
    match(observed,pins["checked"])
    for f in ("prepared-base.i","prepared-out.i"):
        match(build/f,pins[f])
    require(pins["prepared-base.i"] == pins["prepared-out.i"], "the observer did not compile out")
    env = environment()
    env.pop("CETTA_PRIVATE_PREPARED_TRAIL", None)
    source,old,updated = fixtures(FIXTURE.with_name("he-prepared-origin-imports"))
    with tempfile.TemporaryDirectory(prefix="he-source-",dir=build) as temp:
        d = Path(temp)
        for profile in ("he","extended"):
            flags = ["--lang","he","--profile",profile]
            for label,file,head,sources,selections in (
                ("trail",FIXTURE,"trail-",6,13),
                ("import",source,"pure-origin",3,7),
            ):
                args = [*flags,file]
                plain = run([reference,*args],env)
                off,_ = checked(observed,args,d/f"{profile}-{label}-off",mode="fast")
                active,counts = checked(observed,args,d/f"{profile}-{label}-source")
                traced,trace_counts = checked(observed,args,d/f"{profile}-{label}-traced",prefix=head)
                require(not (plain.stderr or off.stderr or active.stderr) and
                        plain.stdout == off.stdout == active.stdout == traced.stdout,
                        ("checking changed the guest",profile,label))
                require(counts == trace_counts == {
                    ("source-word","agree"): sources, ("selected-source","agree"): selections,
                },
                    ("no comparable original sources",profile,label,counts))
                if label == "import":
                    assess(direct_import_trace(traced.stderr),old,updated)
                else:
                    source_agrees(traced.stderr, ("trail-root","trail-join","trail-leaf"))
                print(profile,label,":", counts["source-word","agree"],"source words,",
                      counts["selected-source","agree"],"reached selections")

        wide = d/"wide.metta"
        wide.write_text("".join(f"(irrelevant {i})\n" for i in range(4100)) +
            "(= (trail-wide $x) (seen $x))\n!(collapse (trail-wide tag))\n")
        args = ["--lang","he","--profile","extended",wide]
        plain = run([reference,*args],env)
        active,counts = checked(observed,args,d/"wide-report")
        require(not (plain.stderr or active.stderr) and plain.stdout == active.stdout and
                counts == {("source-word","not-covered resource"):1,
                           ("selected-source","not-covered resource"):1},
                ("a bounded reference was mistaken for a verdict",active.stdout,counts))
        print("The original prepared loan is unchanged when its independent source scan exceeds budget.")

        mixed = d/"mixed.metta"
        mixed.write_text(FIXTURE.read_text()+"\n"+OPEN_RULE+OPEN_CALL)
        args = ["--lang","he","--profile","extended",mixed]
        unprepared = "evaluator.he-equation-visit"
        report = d/"mixed-report"
        direct = dict(env,CETTA_HE_SHARED_EXECUTION="0")
        plain = run([reference,*args],direct)
        active = run([observed,*args],dict(direct,CETTA_CHECK=f"{unprepared}=checked,{ROUTE}=checked",
                                         CETTA_CHECK_REPORT=str(report)))
        require(not (plain.stderr or active.stderr) and plain.stdout == active.stdout,
                "combining the two observers changed a body or result")
        checks = report.read_text().splitlines()
        require(f"(check {unprepared} both-open-offer agree 1)" in checks and
                f"(check {ROUTE} selected-source agree 13)" in checks and
                not any(" disagree " in line and not line.endswith(" 0)") for line in checks),
                ("both original routes were not checked in one guest",checks))
        print("One guest reaches both checked routes with unchanged answers.")


if __name__ == "__main__":
    main()
