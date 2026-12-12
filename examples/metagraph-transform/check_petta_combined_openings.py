"""Verify that the two opening diagnostics agree without claiming each other's work."""
import argparse
from collections import Counter
import os
from pathlib import Path
import tempfile

from build_petta_application_observer import digest
from build_petta_compiled_checked import ROUTE as COMPILED
from build_petta_ordinary_checked import ROUTE as ORDINARY
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import EXPECTED_STOP, OPEN, cases, require, run


def report(path):
    head, *entries = path.read_text().splitlines()
    result = Counter()
    for line in entries:
        tag, route, point, grade, *tail = line.removeprefix("(").removesuffix(")").split()
        require(tag == "check" and route in (ORDINARY, COMPILED), ("unexpected route", line))
        require(grade in ("agree", "disagree", "not-covered"), line)
        key = (route, point, grade, *tail[:-1])
        require(key not in result, ("duplicate count", line))
        result[key] = int(tail[-1])
    require(not any(v for k, v in result.items() if k[2] == "disagree"), ("disagreement", result))
    return head, result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("frozen", type=Path)
    p.add_argument("native", type=Path)
    p.add_argument("--work-dir", type=Path, required=True)
    p.add_argument("--cursor-refusal", action="store_true", help="test a refused initial recorder allocation")
    p.add_argument("--rigid", action="store_true", help="expect the reached directional check")
    a = p.parse_args()
    frozen, native = a.frozen.resolve(strict=True), a.native.resolve(strict=True)
    control, checked = frozen / "control", native / "checked"
    pins = read_manifest(native / "inputs.sha256")
    require(pins["checked"] == digest(checked) and pins["stock-control"] == digest(control) and
            pins["frozen-manifest"] == digest(frozen / "inputs.sha256"),
            "changed link inputs")
    base = {k: v for k, v in os.environ.items()
            if not k.startswith("CETTA_CHECK") and not k.endswith("_TRACE") and
            k not in ("CETTA_OPEN_EQUATIONS_REFERENCE", "CETTA_PETTA_RETAINED_CHECK_EVENTS",
                      "CETTA_PETTA_ORDINARY_CHECK_EVENTS")}
    count = 0
    with tempfile.TemporaryDirectory(prefix="petta-combined-check-", dir=a.work_dir) as work:
        work = Path(work)
        for profile in ("default", "extended"):
            for cut in (False, True):
                guest, _, _, _ = cases(work, 1, cut, 4)
                expected = EXPECTED_STOP if cut else OPEN
                for lane in (ORDINARY, COMPILED):
                    route_env = dict(base, CETTA_OPEN_EQUATIONS_REFERENCE="1" if lane == ORDINARY else "0")
                    wanted, diagnostic = run(control, profile, guest, route_env)
                    require(wanted == expected and not diagnostic, ("stock lane failed", profile, lane, wanted))
                    for modes in ((), (ORDINARY,), (COMPILED,), (ORDINARY, COMPILED)):
                        current = work / f"report-{count}.sexp"
                        opts = dict(route_env, CETTA_CHECK_REPORT=str(current))
                        if modes:
                            opts["CETTA_CHECK"] = ",".join(f"{r}=checked" for r in modes)
                        out, err = run(checked, profile, guest, opts)
                        require(out == expected and not err,
                                ("enabling diagnostics changed a lane", profile, lane, modes, out, err))
                        if modes:
                            line, counts = report(current)
                            require(line == "(check-run " + " ".join(f"({r} checked)" for r in modes) + ")",
                                    ("unrequested route enabled", line, modes))
                            # Admission checks a shared candidate-lease port;
                            # a compiled opening may follow an agreeing negative
                            # alias decision. It is not an ordinary opening.
                            seen = {key[0] for key, n in counts.items() if n and
                                    key != (ORDINARY, "alias-admission", "agree")}
                            require(seen == ({lane} if lane in modes else set()),
                                    ("one route counted the other route's work", profile, lane, modes, counts))
                            if lane == ORDINARY and lane in modes:
                                require(counts[ORDINARY, "retained", "agree"] == (0 if cut else 2),
                                        ("opening path lost its historical source", counts))
                            if lane == COMPILED and lane in modes:
                                require(counts[COMPILED, "loan", "agree"] > 0,
                                        ("compiled path lost its original loans", counts))
                        else:
                            require(not current.exists(), "disabled route emitted a verdict")
                        count += 1
        guest, _, _, _ = cases(work, 1, False, 4)
        guest.write_text(guest.read_text() + "\n" +
                         "(=% (directional-only (box $x) $y) (quote (directional-output $x)))\n" +
                         "!(directional-observed (collapse (directional-only (box bright) $unused)))\n")
        # A directional head has its own ordinary matcher. A finite rigid
        # observer may check it, but the unifier may not certify this arm.
        current = work / "mixed.sexp"
        out, err = run(checked, "extended", guest, dict(base,
            CETTA_CHECK=f"{ORDINARY}=checked,{COMPILED}=checked", CETTA_CHECK_REPORT=str(current)))
        expected, err2 = run(control, "extended", guest, base)
        _, counts = report(current)
        directional_checked = (
            counts[ORDINARY, "rigid-head", "agree"] > 0 and
            counts[ORDINARY, "rigid-image", "agree"] > 0
        ) if a.rigid else counts[ORDINARY, "head", "not-covered", "unsupported-shape"] > 0
        require(out == expected == [*OPEN, "(directional-observed ((directional-output bright)))"] and
                not err and not err2 and counts[COMPILED, "loan", "agree"] > 0 and directional_checked,
                ("both routes did not run in one process or a directional head was miscertified", out, counts))
        count += 1
        if a.cursor_refusal:
            fault = native / "fault"
            require(pins["fault"] == digest(fault), "changed fault executable")
            for profile in ("default", "extended"):
                guest, _, _, _ = cases(work, 1, False, 4)
                current = work / f"{profile}-resource.sexp"
                output, err = run(fault, profile, guest, dict(base,
                    CETTA_CHECK=f"{COMPILED}=checked", CETTA_CHECK_REPORT=str(current),
                    CETTA_PETTA_COMPILED_CHECK_FAULT="no-cursor-witness"))
                _, receipt = report(current)
                require(output == OPEN and not err and receipt[COMPILED, "loan", "agree"] == 0 and
                        receipt[COMPILED, "loan", "not-covered", "resource"] > 0,
                        ("a later push revived an unwitnessed cursor", profile, output, receipt))
                count += 1
    require(pins["checked"] == digest(checked), "candidate changed while being checked")
    print(f"{count} combined opening-route checks, including independent opt-in and full/cut demand")


if __name__ == "__main__":
    main()
