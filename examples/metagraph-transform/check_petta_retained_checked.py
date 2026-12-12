"""Verify original-slot receipts at actual retired PeTTa retries."""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import tempfile

from build_petta_application_observer import digest
from build_petta_ordinary_checked import ROUTE
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import EXPECTED_STOP, OPEN, cases, require, run


def report(path, mode):
    head, *entries = path.read_text().splitlines()
    require(head == f"(check-run ({ROUTE} {mode}))", ("wrong checked mode", head))
    result = Counter()
    for line in entries:
        tag, route, point, grade, *tail = line.removeprefix("(").removesuffix(")").split()
        require(tag == "check" and route == ROUTE and grade in ("agree", "disagree", "not-covered"), line)
        key = (point, grade, *tail[:-1])
        require(key not in result, ("duplicate verdict", line))
        result[key] = int(tail[-1])
    require(("retained", "agree") in result and ("retained", "disagree") in result, "no retained gate")
    return result


def checked_run(binary, profile, guest, env, file, fault=None, mode="checked"):
    opts = dict(env, CETTA_CHECK=f"{ROUTE}={mode}", CETTA_CHECK_REPORT=str(file),
                CETTA_PETTA_RETAINED_CHECK_EVENTS="1")
    if fault:
        opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = fault
    result, trace = run(binary, profile, guest, opts)
    events = []
    for line in trace.splitlines():
        require(line.startswith("[retained-evidence] "), ("unexpected diagnostic", line))
        events.append(line.removeprefix("[retained-evidence] "))
    return result, events, report(file, mode)


def repaid_sites(events):
    return [event.split() for event in events if event.startswith("check ")]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    a = parser.parse_args()
    frozen, native = a.frozen.resolve(strict=True), a.native.resolve(strict=True)
    pins = read_manifest(native / "inputs.sha256")
    control, checked, fault = frozen / "control", native / "checked", native / "fault"

    def unchanged():
        require(pins["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                pins["stock-control"] == digest(control) and
                all(pins[b.name] == digest(b) for b in (checked, fault)),
                "changed comparison inputs")
        for observed, stock in (("out-ordinary.text", "out-plain.text"),
                                ("out-program.text", "out-plain-program.text")):
            require(digest(native / observed) == digest(native / stock) == pins[observed] == pins[stock],
                    ("compiled-out text changed", observed))

    unchanged()
    require(pins["retained-book-control"] == digest(native / "retained-book-control"),
            "ownership control changed")
    subprocess.run([native / "retained-book-control"], check=True, timeout=30)
    base = {k: v for k, v in os.environ.items()
            if not k.startswith("CETTA_CHECK") and not k.startswith("CETTA_PETTA_ORDINARY_CHECK") and
            k not in ("CETTA_PETTA_RETAINED_CHECK_EVENTS", "CETTA_OPEN_EQUATIONS_REFERENCE",
                      "CETTA_PETTA_MATCH_DECISION", "CETTA_PETTA_EQUATION_SLOT_FRAME_REFERENCE",
                      "CETTA_PETTA_COLLECT_STRESS", "CETTA_PETTA_MACHINE_STATS")}
    ordinary = dict(base, CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    count = Counter()
    seen = Counter()
    with tempfile.TemporaryDirectory(prefix="petta-retained-checked-", dir=a.work_dir) as work:
        work = Path(work)
        for profile in ("default", "extended"):
            for kind in ("projection", "lease"):
                for padding in (0, 1, 4):
                    for cut in (False, True):
                        guest, _, _, _ = cases(work, padding, cut, 4)
                        if kind == "lease":
                            original = guest.read_text()
                            clash = "(= (open-resume wrong-head $payload $out) impossible)\n"
                            require(original.count(clash) == 1, "the identity view needs a fully selected catalogue")
                            guest.write_text(original.replace(clash, ""))
                        tag = f"{profile}-{kind}-{padding}-{cut}"
                        base_output, err = run(control, profile, guest, ordinary)
                        out, events, checks = checked_run(
                            checked, profile, guest, ordinary, work / f"{tag}.sexp")
                        expected = EXPECTED_STOP if cut else OPEN
                        n = 0 if cut else 2
                        require(out == base_output == expected and not err,
                                ("the checked path changed the continuation", tag, out, base_output))
                        require(not any(total for key, total in checks.items() if key[1] == "disagree") and
                                checks["retained", "agree"] == n and
                                checks["source", "not-covered", "retired-source"] == n,
                                ("not a qualified historical read", tag, checks, events))
                        sites = repaid_sites(events)
                        require(len(sites) == n and all(site[1] == kind and site[-1] == "1" for site in sites),
                                ("wrong native owner kind or missing lifetime", tag, events))
                        if kind == "projection" and not cut:
                            require(any(e.startswith("promoted ") and e.split()[1].endswith("/3") for e in events),
                                    ("native compaction not reached", tag, events))
                        count["retained programs"] += 1
                        seen.update(checks)
                        if padding != 1 or cut:
                            continue
                        for mutation in ("wrong-revision", "wrong-syntax", "different-copy",
                                         "no-witness", "unwitnessed-revision"):
                            out, events, corrupt = checked_run(
                                fault, profile, guest, ordinary, work / f"{tag}-{mutation}.sexp", mutation)
                            require(out == expected and len(repaid_sites(events)) == 2,
                                    ("observer replaced the actual retained branch", tag, mutation, out))
                            if mutation in ("no-witness", "unwitnessed-revision"):
                                require(corrupt["retained", "not-covered", "retired-source"] == 2 and
                                        not corrupt["retained", "agree"] and not corrupt["retained", "disagree"],
                                        ("missing evidence earned a verdict", tag, corrupt))
                                count["not-covered controls"] += 1
                            else:
                                require(corrupt["retained", "disagree"] == 2 and not corrupt["retained", "agree"] and
                                        not any(v for k, v in corrupt.items() if k[0] != "retained" and k[1] == "disagree"),
                                        ("a different source was admitted in the old slot", tag, mutation, corrupt))
                                count["source mutations"] += 1
            guest, _, _, _ = cases(work, 1, False, 4)
            program = guest.read_text()
            late = '($_ (add-atom &self (= (late-bound (box settled)) (quote done))))'
            reinsert = '($_ (add-atom &self (= (open-resume $fn $payload right) ($fn $payload))))'
            require(program.count(late) == 1, "the later live edit must be reached only once")
            guest.write_text(program.replace(late, f'{reinsert}\n          {reinsert}\n          {late}'))
            expected = [*OPEN[:2], "(right-now (done done))"]
            original, diagnostic = run(control, profile, guest, ordinary)
            out, events, checks = checked_run(
                checked, profile, guest, ordinary, work / f"{profile}-reinstallation.sexp")
            require(out == original == expected and not diagnostic and
                    checks["retained", "agree"] == 2 and
                    checks["source", "not-covered", "retired-source"] == 2 and
                    len(repaid_sites(events)) == 2 and not any(
                        value for key, value in checks.items() if key[1] == "disagree"),
                    ("same syntax installation lost the old/fresh boundary", profile, original, out, checks, events))
            count["same-syntax reinstallations"] += 1
            seen.update(checks)
            guest, _, _, _ = cases(work, 1, False, 4)
            program = guest.read_text()
            repeated = "(= (open-resume $fn $payload right) ($fn $payload))\n"
            require(program.count(repeated) == 2, "need a known word of duplicate clauses")
            guest.write_text(program.replace(repeated + repeated, repeated * 132))
            original, diagnostic = run(control, profile, guest, ordinary)
            out, events, checks = checked_run(
                checked, profile, guest, ordinary, work / f"{profile}-over-budget.sexp")
            require(out == original and len(out) == 3 and out[0].count("(matched right settled done)") == 132 and
                    not diagnostic and checks["word", "not-covered", "resource"] and
                    checks["retained", "not-covered", "retired-source"] == 132 and
                    not checks["retained", "agree"] and
                    not any(v for k, v in checks.items() if k[1] == "disagree"),
                    ("witness cap changed or falsely certified the word", profile, checks, events[:3]))
            count["oversize programs"] += 1
            guest.write_text(program.replace(repeated + repeated, repeated * 96))
            stressed = dict(ordinary, CETTA_PETTA_COLLECT_STRESS="1")
            original, diagnostic = run(control, profile, guest, stressed)
            path = work / f"{profile}-collection.sexp"
            out, info = run(checked, profile, guest,
                            dict(stressed, CETTA_PETTA_MACHINE_STATS="1",
                                 CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(path)))
            checks = report(path, "checked")
            collections = sum(int(s) for s in re.findall(r" heap_collections=(\d+)", info))
            require(out == original and len(out) == 3 and out[0].count("(matched right settled done)") == 96 and
                    not diagnostic and collections > 0 and
                    all(line.startswith("PETTA_MACHINE_STATS") for line in info.splitlines()) and
                    checks["retained", "agree"] > 0 and
                    checks["retained", "agree"] + checks["retained", "not-covered", "retired-source"] == 96 and
                    not any(v for k, v in checks.items() if k[1] == "disagree"),
                    ("collector lost a retained owner or global work did not run", profile, checks, collections))
            count["collection controls"] += 1
            count["collections"] += collections
            seen.update(checks)
    unchanged()
    print("qualified retained checks:", dict(count), "; retained agreements:", seen["retained", "agree"])


if __name__ == "__main__":
    main()
