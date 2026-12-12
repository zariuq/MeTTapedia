"""Verify that the HE, ordinary PeTTa and compiled PeTTa observers compose."""

import argparse
from collections import Counter
import itertools
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from build_checked_equation_application import manifest, match
from build_he_checked_visit import ROUTE as HE
from build_petta_compiled_checked import ROUTE as COMPILED
from build_petta_ordinary_checked import ROUTE as ORDINARY
from check_he_equation_check_pair import guest_inventory
from check_petta_alias_origins import REPAIRED_FRESH
from check_petta_open_origin_observer import EXPECTED_STOP, OPEN, cases, require

HERE = Path(__file__).resolve().parent
ROUTES = (ORDINARY, COMPILED, HE)  # order in the appended Cesta registry
MATRIX = tuple(tuple(itertools.compress(ROUTES, flags))
               for flags in itertools.product((False, True), repeat=len(ROUTES)))
FRESH = "\n".join(REPAIRED_FRESH) + "\n"


def report(path, enabled, mode):
    if not enabled:
        require(not path.exists(), "an inactive observer emitted a report")
        return Counter()
    head, *lines = path.read_text().splitlines()
    require(head == "(check-run " + " ".join(f"({r} {mode})" for r in enabled) + ")", head)
    receipts = Counter()
    for line in lines:
        record = re.fullmatch(r"\(check (\S+) (\S+) (.+) ([0-9]+)\)", line)
        require(record is not None, line)
        route, point, verdict, n = record.groups()
        require(route in enabled, line)
        require(verdict in ("agree", "disagree") or verdict.startswith("not-covered "), line)
        require(verdict != "disagree" or int(n) == 0, line)
        key = route, point, verdict
        require(key not in receipts, ("duplicated report entry", line))
        receipts[key] = int(n)
    return +receipts


def run(binary, lang, profile, source, backend, path, enabled=(), mode="checked"):
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_HE_", "CETTA_PETTA_", "CETTA_TCALC_",
                                "CETTA_OPEN_EQUATIONS", "CETTA_PREPARED_PURE"))}
    if backend is not None:
        env["CETTA_OPEN_EQUATIONS_REFERENCE"] = "1" if backend == ORDINARY else "0"
    if enabled:
        env["CETTA_CHECK"] = ",".join(f"{r}={mode}" for r in enabled)
    env["CETTA_CHECK_REPORT"] = str(path)
    flags = [] if profile == "default" else ["--profile", profile]
    proc = subprocess.run([binary, "--lang", lang, *flags, source], env=env,
                          capture_output=True, text=True, timeout=60)
    require(proc.returncode == 0 and not proc.stderr,
            (lang, profile, source.name, enabled, proc.returncode, proc.stderr))
    return proc.stdout, report(path, enabled, mode)


def matrix(binary, control, work, lang, profile, source, backend, expected=None):
    wanted, _ = run(control, lang, profile, source, backend, work / "control.sexp")
    if expected is not None:
        require(wanted == expected, ("independent output", source.name, wanted))
    if lang == "he":
        guest_inventory(wanted)
    aggregate = {}
    for mode in ("checked", "sampled:2"):
        observed = {}
        for i, enabled in enumerate(MATRIX):
            output, counts = run(binary, lang, profile, source, backend,
                                 work / f"{mode}-{i}.sexp", enabled, mode)
            require(output == wanted, ("changed guest output", lang, profile, mode, enabled))
            observed[enabled] = counts
        for enabled, counts in observed.items():
            separate = sum((observed[(r,)] for r in enabled), Counter())
            require(counts == separate,
                    ("non-compositional observation", lang, profile, mode, enabled, counts, separate))
        aggregate[mode] = observed[ROUTES]
    return aggregate


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frozen", type=Path)
    p.add_argument("build", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    p.add_argument("--packaged", action="store_true", help="use the paired runtime images")
    a = p.parse_args()
    frozen, build = (x.resolve(strict=True) for x in (a.frozen, a.build))
    pins = manifest(build)
    if a.packaged:
        binary, control = (build / f"image/{role}/cetta" for role in ("candidate", "reference"))
    else:
        binary, control = build / "checked", frozen / "control"
    match(binary, pins["checked"])
    match(control, pins["stock-control"])
    sidecar = binary.with_name("alias-origin.so")
    match(sidecar, pins["alias-origin.so"])
    match(frozen / "inputs.sha256", pins["frozen-manifest"])

    total = 0
    with tempfile.TemporaryDirectory(prefix="equation-isolation-", dir=a.work_dir) as tmp:
        work = Path(tmp)
        for profile in ("default", "extended"):
            he_work = work / f"{profile}-he"
            he_work.mkdir()
            counts = matrix(binary, control, he_work, "he", profile,
                            HERE / "he-native-equation-check.metta", None)
            require(counts["checked"][HE, "complete", "agree"] > 0, ("no real HE lookup", counts))
            total += 16
            for cut in (False, True):
                for backend in (ORDINARY, COMPILED):
                    pe_work = work / f"{profile}-{cut}-{backend}"
                    pe_work.mkdir()
                    guest, *_ = cases(pe_work, 1, cut, 4)
                    independent = "\n".join(EXPECTED_STOP if cut else OPEN) + "\n"
                    counts = matrix(binary, control, pe_work, "petta", profile, guest, backend, independent)
                    point = "head" if backend == ORDINARY else "loan"
                    require(counts["checked"][backend, point, "agree"] > 0,
                            ("case did not use this engine", backend, counts))
                    total += 16
        guest = HERE / "petta-alias-cache-fresh-equation.metta"
        alias_work = work / "alias"
        alias_work.mkdir()
        # Compare with the fixed expectation, not the known-stale stock answer.
        counts = matrix(binary, binary, alias_work, "petta", "extended", guest, ORDINARY, FRESH)
        require(counts["checked"][ORDINARY, "alias-word", "agree"] > 0, ("no loaded scan", counts))
        total += 16
        bare = work / "without-sidecar"
        bare.mkdir()
        entry = bare / "checked"
        shutil.copy2(binary, entry)
        match(entry, pins["checked"])
        if a.packaged:
            for name in ("lib", "langdef"):
                (bare / name).symlink_to((binary.parent / name).resolve(strict=True),
                                         target_is_directory=True)
        output, unavailable = run(entry, "petta", "extended", guest, ORDINARY,
                                  bare / "report.sexp", ROUTES)
        available = counts["checked"]
        def alias(key):
            return key[0] == ORDINARY and key[1].startswith("alias-")

        require(output == FRESH and
                any(n > 0 and alias(k) and k[2].startswith("not-covered ")
                    for k, n in unavailable.items()) and
                not any(n > 0 and alias(k) and k[2] == "agree" for k, n in unavailable.items()),
                ("an absent provider answered or attested", output, unavailable))
        # Without the alias attestation, those same reached occurrences
        # fall through to the ordinary uncovered-source point.
        fallthrough = (ORDINARY, "source", "not-covered unsupported-shape")
        expected = Counter({k: n for k, n in available.items() if not alias(k)})
        expected[fallthrough] += available[ORDINARY, "alias-origin", "agree"]
        require(Counter({k: n for k, n in unavailable.items() if not alias(k)}) == expected,
                ("unrelated observation lost without sidecar", available, unavailable))
        for lang, source, backend in (
            ("he", HERE / "he-native-equation-check.metta", None),
            ("petta", work / f"extended-False-{ORDINARY}/guest.metta", ORDINARY),
            ("petta", work / f"extended-False-{COMPILED}/guest.metta", COMPILED),
        ):
            expected_output, expected_counts = run(binary, lang, "extended", source, backend,
                                                  bare / f"{lang}-{backend}-yes.sexp", ROUTES)
            seen, observed = run(entry, lang, "extended", source, backend,
                                 bare / f"{lang}-{backend}-no.sexp", ROUTES)
            # Even an alias-free call can consult the provider to attest
            # negative admission. The opening itself doesn't depend on it.
            def unrelated(counts):
                return Counter({k: n for k, n in counts.items() if not alias(k)})

            require(seen == expected_output and unrelated(observed) == unrelated(expected_counts) and
                    not any(alias(k) and k[2] == "agree" and n for k, n in observed.items()),
                    ("unrelated path needs alias sidecar", lang, backend, observed, expected_counts))
    match(binary, pins["checked"])
    match(sidecar, pins["alias-origin.so"])
    print(f"{total} route/mode checks plus missing sidecar: same guest observations, additive verdicts.")


if __name__ == "__main__":
    main()
