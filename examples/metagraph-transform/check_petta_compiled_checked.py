"""Verify native verdicts separately from unchanged guest observations."""
import argparse
from collections import Counter
import os
from pathlib import Path
import subprocess
import tempfile

from build_petta_application_observer import digest
from build_petta_compiled_checked import ROUTE
from check_petta_compiled_origin_observer import Evidence, read_manifest, selected, validate
from check_petta_open_origin_observer import EXPECTED_STOP, OPEN, cases, require, run


POINTS = ("sources", "activation", "loan")
FAULTS = {
    "equal-occurrence": ("sources", "activation"),
    "owner": ("sources", "activation"),
    "future-read": ("sources", "activation"),
    "wrong-loan": ("loan",),
    "wrong-branch": ("loan",),
    "wrong-kind": ("loan",),
    "repeated-loan": ("loan",),
}


def report(path, mode):
    head, *entries = path.read_text().splitlines()
    require(head == f"(check-run ({ROUTE} {mode}))", ("wrong checked mode", head))
    result = Counter()
    for line in entries:
        tag, route, point, grade, *tail = line.removeprefix("(").removesuffix(")").split()
        require(tag == "check" and route == ROUTE and point in POINTS, line)
        require(grade in ("agree", "disagree", "not-covered"), line)
        key = (point, grade, *tail[:-1])
        require(key not in result, ("duplicate verdict", line))
        result[key] = int(tail[-1])
    require(all((p, k) in result for p in POINTS for k in ("agree", "disagree")),
            ("missing native verdicts", result))
    return result


def check_one(binary, profile, guest, env, file, mode="checked", fault=None):
    opts = dict(env, CETTA_CHECK=f"{ROUTE}={mode}", CETTA_CHECK_REPORT=str(file),
                CETTA_PETTA_COMPILED_ORIGIN_TRACE="1")
    if fault:
        opts["CETTA_PETTA_COMPILED_CHECK_FAULT"] = fault
    result, trace = run(binary, profile, guest, opts)
    return result, Evidence().parse(trace), report(file, mode)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frozen", type=Path)
    p.add_argument("native", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    a = p.parse_args()
    frozen, native = a.frozen.resolve(strict=True), a.native.resolve(strict=True)
    expected_hash = read_manifest(native / "inputs.sha256")
    control, checked, fault = frozen / "control", native / "checked", native / "fault"

    def inputs_unchanged():
        require(expected_hash["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                expected_hash["stock-control"] == digest(control) and
                all(expected_hash[b.name] == digest(b) for b in (checked, fault)),
                "checked executable or control changed")

    inputs_unchanged()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith("CETTA_CHECK") and
           k not in ("CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PETTA_MATCH_DECISION",
                     "CETTA_PETTA_COMPILED_CHECK_FAULT") and
           not (k.startswith("CETTA_PETTA_") and k.endswith("_TRACE"))}
    healthy, modified = Counter(), Counter()
    suites, mutants, samples, declined, cli_checks, bypassed = 0, 0, 0, 0, 0, 0
    with tempfile.TemporaryDirectory(prefix="petta-compiled-checked-", dir=a.work_dir) as work:
        work = Path(work)
        for profile in ("default", "extended"):
            for moved in (0, 1, 4):
                for limited in (False, True):
                    guest, initial, reached, _ = cases(work, moved, limited, 4)
                    before, diag = run(control, profile, initial, env)
                    after, later_diag = run(control, profile, reached, env)
                    expected = EXPECTED_STOP if limited else OPEN
                    require(not diag and not later_diag and after[:len(expected)] == expected,
                            ("stock observations", profile, moved, limited, before, after))
                    got, evidence, counts = check_one(
                        checked, profile, guest, env, work / f"checked-{suites}")
                    require(got == expected, ("guest changed under check", profile, moved, limited, got))
                    validate(evidence, before, after[len(expected):], moved, limited)
                    require(all(counts[p, "disagree"] == 0 and counts[p, "agree"] > 0 for p in POINTS),
                            ("a reached observation did not check", counts))
                    require(counts["loan", "agree"] == len(evidence.accepts) and
                            any(mode == "transfer" for _, mode in selected(evidence)),
                            ("accepted native loans not covered", counts, evidence.accepts))
                    healthy.update(counts)
                    suites += 1
                    if moved != 1 or limited:
                        continue
                    got, _, via_sample = check_one(checked, profile, guest, env,
                                                    work / f"sampled-{profile}", "sampled:2")
                    require(got == expected and not any(via_sample[q, "disagree"] for q in POINTS) and
                            0 < sum(via_sample[q, "agree"] for q in POINTS) <
                            sum(counts[q, "agree"] for q in POINTS),
                            ("sampling changed execution or did not reduce observations", via_sample, counts))
                    samples += 1
                    quiet = work / f"quiet-{profile}"
                    got, diag = run(checked, profile, guest, dict(env, CETTA_CHECK_REPORT=str(quiet)))
                    require(got == expected and not diag and not quiet.exists(),
                            ("disabled diagnostic changed observations", profile, diag))
                    got, diag = run(checked, profile, guest,
                                    dict(env, CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(quiet)))
                    require(got == expected and not diag and report(quiet, "checked") == counts,
                            ("checking depends on printing", profile, diag))
                    cli_report = work / f"cli-{profile}"
                    flags = [] if profile == "default" else ["--profile", profile]
                    cli_env = dict(env, CETTA_CHECK=f"{ROUTE}=fast", CETTA_CHECK_REPORT=str(cli_report))
                    cli = subprocess.run(
                        [checked, "--check", f"{ROUTE}=checked", "--lang", "petta", *flags, guest],
                        capture_output=True, text=True, env=cli_env, timeout=30)
                    require(cli.returncode == 0 and cli.stdout.splitlines() == expected and
                            not cli.stderr and report(cli_report, "checked") == counts,
                            ("CLI did not select the same checked route", profile, cli))
                    refused = subprocess.run(
                        [checked, "--check", f"{ROUTE}=reference", "--lang", "petta", *flags, guest],
                        capture_output=True, text=True, env=env, timeout=30)
                    require(refused.returncode == 2 and not refused.stdout and ROUTE in refused.stderr,
                            ("a diagnostic was admitted as a replacement evaluator", profile, refused))
                    cli_checks += 2
                    got, ordinary, empty = check_one(
                        checked, profile, guest, dict(env, CETTA_OPEN_EQUATIONS_REFERENCE="1"),
                        work / f"ordinary-{profile}")
                    require(got == expected and ordinary.ordinary and not ordinary.loans and
                            not any(empty.values()),
                            ("an ordinary-path bypass was counted as a compiled observation", empty))
                    bypassed += 1
                    for name, caught in FAULTS.items():
                        got, actual, verdicts = check_one(
                            fault, profile, guest, env, work / f"{profile}-{name}", fault=name)
                        require(got == expected and actual.accepts == evidence.accepts and
                                actual.activations == evidence.activations,
                                ("the fault altered original execution", name))
                        require(tuple(q for q in POINTS if verdicts[q, "disagree"]) == caught,
                                ("wrong native disagreement points", name, caught, verdicts))
                        modified.update({name: sum(verdicts[q, "disagree"] for q in caught)})
                        mutants += 1
                    got, _, evicted = check_one(
                        fault, profile, guest, env, work / f"evicted-{profile}", fault="evicted-loan")
                    require(got == expected and not any(evicted[q, "disagree"] for q in POINTS) and
                            evicted["loan", "agree"] == 0 and
                            evicted["loan", "not-covered", "resource"] == counts["loan", "agree"],
                            ("eviction counted as agreement or disagreement", evicted))
                    declined += 1
            for cause, pad_count in (("resource", 1100), ("unsupported-shape", 4)):
                guest, _, _, _ = cases(work, 1, False, pad_count)
                if cause == "unsupported-shape":
                    text = guest.read_text()
                    require(text.count(") impossible)") == 1, "control needs unreachable clause")
                    guest.write_text(text.replace(") impossible)", ") 42)"))
                expected, diag = run(control, profile, guest, env)
                got, _, verdicts = check_one(checked, profile, guest, env, work / f"{profile}-{cause}")
                require(not diag and got == expected == OPEN and
                        not any(verdicts[q, "disagree"] for q in POINTS) and
                        verdicts["sources", "not-covered", cause] and
                        verdicts["activation", "not-covered", cause],
                        ("unsupported source not declined honestly", cause, verdicts))
                declined += 1
    inputs_unchanged()
    print(f"{suites} checked runs, {samples} sampled runs, {mutants} native mutations, "
          f"{declined} refusals, {cli_checks} CLI checks, {bypassed} ordinary-path controls")
    print("healthy verdicts:", sorted(healthy.items()))
    print("mutation disagreements:", sorted(modified.items()))


if __name__ == "__main__":
    main()
