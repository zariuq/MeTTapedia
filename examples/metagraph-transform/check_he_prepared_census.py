"""Check original HE preparations against a fresh or independently repaired raw census."""
import argparse
from collections import Counter
from pathlib import Path
import re
import tempfile

from build_checked_equation_application import manifest, match
from check_he_both_open import PLAIN as OPEN_RULE, CALL as OPEN_CALL
from check_he_checked_visit import environment, run
from check_he_equation_check_pair import require
from check_he_prepared_rank_edit import FIXTURE as RANK_FIXTURE

HERE = Path(__file__).parent
ROUTE = "evaluator.he-prepared-census"
DIRECT = "evaluator.he-prepared-source"
ATTEMPTS = "evaluator.he-prepared-attempts"
DELIVERY = "evaluator.he-prepared-delivery"
OPEN = "evaluator.he-equation-visit"
POINTS = ("word", "hit", "built", "repaired", "fallback", "decoded", "compared",
          "appended", "suffix")


def before():
    env = environment()
    for key in ("CETTA_PREPARED_CENSUS_FAULT", "CETTA_PREPARED_DELIVERY_FAULT",
                "CETTA_PREPARED_ATTEMPT_FAULT", "CETTA_PRIVATE_PREPARED_TRAIL",
                "CETTA_PREPARED_PURE_SCALAR_GUARD_REFERENCE"):
        env.pop(key, None)
    return env


def observations(report):
    head, *body = report.read_text().splitlines()
    require(head.startswith("(check-run "), head)
    found, seen = Counter(), set()
    for line in body:
        reading = re.fullmatch(r"\(check (\S+) (\S+) (.+) ([0-9]+)\)", line)
        require(reading is not None, line)
        route, at, status, count = reading.groups()
        key = (route, at, status)
        require(key not in seen and (route != ROUTE or at in POINTS), line)
        seen.add(key)
        if int(count):
            found[key] = int(count)
    return found


def observe(exe, args, report, *, routes=(ROUTE,), fault=None, shared=None):
    env = dict(before(), CETTA_CHECK=",".join(f"{route}=checked" for route in routes),
               CETTA_CHECK_REPORT=str(report))
    if fault:
        env["CETTA_PREPARED_CENSUS_FAULT"] = fault
    if shared is not None:
        env["CETTA_HE_SHARED_EXECUTION"] = shared
    result = run([exe, *args], env)
    require(not result.stderr, result.stderr)
    return result.stdout, observations(report)


def agreement(found, at):
    return found[ROUTE, at, "agree"]


def exact_word(found, count):
    require(agreement(found, "word") == count and
            all(status == "agree" for _, _, status in found), found)


def receipt_controls(probe, records):
    # Same original preparations and native write receipts in both runs.
    # This is not a cache of the compiler's answer or its previous verdict.
    direct, scan = observe(probe, ["receipt-scan", "3072", "64"], records/"receipt-direct",
                           routes=(DIRECT,))
    slow, rescanned = observe(probe, ["receipt-scan", "3072", "64"], records/"receipt-rescan")
    raw, unrecorded = observe(probe, ["receipt-none", "3072", "64"], records/"receipt-none")
    fast, witnessed = observe(probe, ["receipt-witness", "3072", "64"], records/"receipt-witness")
    require(direct == raw == slow == fast and scan[DIRECT, "source-word", "agree"] == 65,
            (direct, raw, slow, fast, scan))
    exact_word(rescanned, 65)
    exact_word(unrecorded, 65)
    exact_word(witnessed, 65)
    require(unrecorded == rescanned, (unrecorded, rescanned))
    for stats in (rescanned, witnessed):
        require(tuple(agreement(stats, key) for key in ("built", "repaired", "decoded")) == (1, 64, 3076), stats)
    require(agreement(rescanned, "compared") == sum(range(3012, 3076)) and
            agreement(witnessed, "compared") == 0, (rescanned, witnessed))

    a, plain = observe(probe, ["receipt-mixed-scan", "96", "4"], records/"receipt-mixed-scan")
    b, edited = observe(probe, ["receipt-mixed", "96", "4"], records/"receipt-mixed")
    require(a == b, (a, b))
    exact_word(plain, 10)
    exact_word(edited, 10)
    require(tuple(agreement(edited, key) for key in ("built", "repaired", "appended", "compared")) ==
            (3, 5, 1, 0), edited)
    for mode, words, built, repaired in (("receipt-import", 2, 1, 1), ("receipt-linked", 3, 2, 0)):
        _, stats = observe(probe, [mode, "96", "4"], records/mode)
        exact_word(stats, words)
        require((agreement(stats, "built"), agreement(stats, "repaired")) == (built, repaired), stats)
    print("Receipt gate: 65 words without a raw comparison; selected and linked edits, append and gaps distinguished.")


def swap_program(padding, removals):
    assert 0 < removals <= padding
    return ("".join(f"(swap-pad {i})\n" for i in range(padding)) +
            "(= (swap-read sample) left)\n(= (swap-read sample) right)\n" +
            "!(collapse (swap-read sample))\n" +
            "".join(f"!(remove-atom &self (swap-pad {i}))\n!(collapse (swap-read sample))\n"
                    for i in range(removals)))


def swap_controls(exe, records):
    known = HERE/"he-prepared-census-native-swap.metta"
    gap = HERE/"he-prepared-census-native-swap-gap.metta"
    duplicates = HERE/"he-prepared-census-native-swap-duplicate.metta"
    words = ["[(left middle right)]", "[(right left middle)]", "[(right middle)]", "[(right)]", "[(right)]"]
    equal = ["[(same middle same)]", "[(same middle)]", "[(middle)]"]
    for profile in ("he", "extended"):
        for backend in ("native", "native-candidate-exact"):
            flags = ["--lang", "he", "--profile", profile, "--space-engine", backend]
            for path, want, repaired in ((known, words, 3), (duplicates, equal, 2),
                                         (gap, ["[(left right)]"]*2, 0)):
                stem = f"{profile}-{backend}-{path.stem}"
                direct, scan = observe(exe, [*flags, path], records/f"{stem}-scan", routes=(DIRECT,))
                repaired_out, checked = observe(exe, [*flags, path], records/f"{stem}-repair")
                require(direct == repaired_out and [line for line in direct.splitlines() if line != "[()]"] == want,
                        (path, want, direct, repaired_out))
                require(scan[DIRECT, "source-word", "agree"] == len(want), scan)
                exact_word(checked, len(want))
                require(tuple(agreement(checked, key) for key in ("built", "repaired", "compared")) ==
                        (1 if repaired else 2, repaired, 0), checked)
    wide = records/"wide-swap.metta"
    wide.write_text(swap_program(3072, 64))
    flags = ["--lang", "he", "--profile", "extended", wide]
    direct, scan = observe(exe, flags, records/"wide-swap-scan", routes=(DIRECT,))
    fast, checked = observe(exe, flags, records/"wide-swap-repair")
    require(direct == fast and [line for line in fast.splitlines() if line != "[()]"] ==
            ["[(left right)]", *(["[(right left)]"]*64)], (direct, fast))
    exact_word(checked, 65)
    require(scan[DIRECT, "source-word", "agree"] == 65 and
            tuple(agreement(checked, key) for key in ("built", "repaired", "compared")) == (1, 64, 0), checked)
    print("HE writer gate: 65 fresh words after real swaps; equal copies, retirement and gaps checked separately.")


def write_linked_swap_fixture(directory, padding, removals):
    assert 0 <= removals <= padding
    directory.mkdir()
    (directory/"leaf.metta").write_text(
        "".join(f"(linked-pad {i})\n" for i in range(padding)) +
        "(= (linked-swap sample) leaf-a)\n(= (linked-swap sample) leaf-b)\n")
    (directory/"middle.metta").write_text("!(import! &self leaf)\n(= (linked-swap sample) middle)\n")
    main = directory/"main.metta"
    main.write_text("!(import! &self middle)\n!(import! &edit leaf)\n(= (linked-swap sample) root)\n" +
                    "!(collapse (linked-swap sample))\n" +
                    "".join(f"!(remove-atom &edit (linked-pad {i}))\n!(collapse (linked-swap sample))\n"
                            for i in range(removals)))
    return main


def linked_swap_controls(exe, faulted, records):
    fixture = HERE/"he-prepared-census-linked-swap/main.metta"
    expected = ["[(root middle leaf-a leaf-b)]", "[(root middle leaf-b leaf-a)]",
                "[(root middle leaf-b)]", "[(root middle leaf-b)]"]
    for profile in ("he", "extended"):
        for backend in ("native", "native-candidate-exact"):
            flags = ["--lang", "he", "--profile", profile, "--space-engine", backend, fixture]
            stem = f"{profile}-{backend}"
            direct, scan = observe(exe, flags, records/f"{stem}-scan", routes=(DIRECT,))
            live, checked = observe(exe, flags, records/f"{stem}-linked")
            require(direct == live and [ln for ln in live.splitlines() if ln != "[()]"] == expected,
                    (profile, backend, direct, live))
            require(scan[DIRECT, "source-word", "agree"] == 4, scan)
            exact_word(checked, 4)
            require(tuple(agreement(checked, key) for key in ("built", "repaired", "compared")) ==
                    (2, 2, 0), checked)
            for gap in ("drop-root-notice", "drop-peer-notice"):
                unchanged, uncovered = observe(faulted, flags, records/f"{stem}-{gap}", fault=gap)
                require(unchanged == live, (gap, unchanged, live))
                exact_word(uncovered, 4)
                require(tuple(agreement(uncovered, key) for key in ("built", "repaired")) ==
                        (4, 0), (gap, uncovered))
    opaque = fixture.with_name("opaque.metta")
    for backend in ("native", "native-candidate-exact"):
        flags = ["--lang", "he", "--profile", "extended", "--space-engine", backend, opaque]
        direct, scan = observe(exe, flags, records/f"{backend}-opaque-scan", routes=(DIRECT,))
        live, checked = observe(exe, flags, records/f"{backend}-opaque")
        require(direct == live and [ln for ln in live.splitlines() if ln != "[()]"] ==
                [expected[0], expected[2], "[(leaf-b)]"], (direct, live))
        require(scan[DIRECT, "source-word", "agree"] == 2, scan)
        exact_word(checked, 2)
        require(tuple(agreement(checked, key) for key in ("built", "repaired")) == (2, 0), checked)
    wide = write_linked_swap_fixture(records/"wide", 3072, 64)
    flags = ["--lang", "he", "--profile", "extended", wide]
    direct, scan = observe(exe, flags, records/"linked-wide-scan", routes=(DIRECT,))
    linked, checked = observe(exe, flags, records/"linked-wide")
    require(direct == linked and [ln for ln in linked.splitlines() if ln != "[()]"] ==
            [expected[0], *([expected[1]]*64)], (direct, linked))
    exact_word(checked, 65)
    require(scan[DIRECT, "source-word", "agree"] == 65 and
            tuple(agreement(checked, key) for key in ("built", "repaired", "compared")) == (1, 64, 0), checked)
    print("Linked HE writer gate: the actual notifications cover two repairs; a missing root or peer notice rebuilds.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    p.add_argument("--receipt-only", action="store_true", help="use a separately relinked census probe")
    p.add_argument("--swap-only", action="store_true", help="use a privately linked evaluator with the bag write observer")
    p.add_argument("--linked-swap-only", action="store_true", help="compare linked writes and dropped notifications in a relink")
    args = p.parse_args()
    build = args.build.resolve(strict=True)
    if args.linked_swap_only:
        with tempfile.TemporaryDirectory(prefix="he-census-linked-swap-", dir=build) as temp:
            linked_swap_controls(build/"cetta", build/"cetta-with-notice-gaps", Path(temp))
        return
    if args.swap_only:
        exe = build/"cetta"
        if not exe.exists():
            exe = build/"image/candidate/cetta"
            match(exe, manifest(build)["checked"])
        with tempfile.TemporaryDirectory(prefix="he-census-swap-", dir=build) as temp:
            swap_controls(exe, Path(temp))
        return
    if args.receipt_only:
        with tempfile.TemporaryDirectory(prefix="he-census-receipts-", dir=build) as temp:
            receipt_controls(build/"census-observed", Path(temp))
        return
    pins = manifest(build)
    reference, observed = (build/f"image/{role}/cetta" for role in ("reference", "candidate"))
    match(reference, pins["stock-control"])
    match(observed, pins["checked"])
    for part in ("census-control", "census-observed", "census-fault",
                 "owned-base.i", "owned-out.i", "eval-plain.i", "eval-out.i",
                 "prepared-base.i", "prepared-out.i"):
        match(build/part, pins[part])
    for a, b in (("owned-base.i", "owned-out.i"), ("eval-plain.i", "eval-out.i"),
                 ("prepared-base.i", "prepared-out.i")):
        require(pins[a] == pins[b], f"{a} changed with the observer compiled out")

    with tempfile.TemporaryDirectory(prefix="he-census-", dir=build) as temp:
        records = Path(temp)
        plain, active, faulted = (build/f"census-{role}" for role in ("control", "observed", "fault"))
        raw = run([plain, "controls"], before())
        direct, old = observe(active, ["controls"], records/"direct", routes=(DIRECT,))
        memo, counts = observe(active, ["controls"], records/"memo", routes=(DIRECT, ROUTE))
        require(not raw.stderr and raw.stdout == direct == memo, (raw, direct, memo))
        exact_word(counts, 13)
        require(counts[DIRECT, "source-word", "agree"] == old[DIRECT, "source-word", "agree"] == 13,
                (counts, old))
        require((agreement(counts, "built"), agreement(counts, "hit"),
                 agreement(counts, "repaired")) == (6, 5, 2), counts)
        require(agreement(counts, "decoded") == 406 and agreement(counts, "compared") > 64, counts)
        print("Original native preparations: six new censuses, five exact hits, two witnessed deletions.")
        print("Selected edits, same-address member replacement and term collection force a fresh census.")

        for fault, point, n in (("hit-rank", "disagree", 5),
                                ("repair-revision", "not-covered changed-read", 2)):
            unchanged, negative = observe(faulted, ["controls"], records/fault, fault=fault)
            require(unchanged == memo and negative[ROUTE, "word", point] == n and
                    agreement(negative, "word") == 13 - n, (fault, negative))
        print("Wrong warm ranks and old edit stamps are rejected without changing execution.")

        complex_edit = ["not-a-splice", "16"]
        unchanged, no_witness = observe(active, complex_edit, records/"different")
        expected = run([plain, *complex_edit], before())
        require(not expected.stderr and unchanged == expected.stdout and
                "newly selected equation" in unchanged, unchanged)
        exact_word(no_witness, 2)
        require(agreement(no_witness, "built") == 2 and
                agreement(no_witness, "compared") > 0 and
                agreement(no_witness, "repaired") == 0, no_witness)

        for args, words, built, appended, suffix, decoded in (
            (["append", "64", "9"], 10, 1, 9, 9, 68),
            (["append-linked", "64"], 5, 2, 1, 3, 147),
            (["prefix-rewritten", "64"], 2, 2, 0, 0, 137),
        ):
            expected = run([plain, *args], before())
            actual, changed = observe(active, args, records/args[0], routes=(DIRECT, ROUTE))
            require(not expected.stderr and actual == expected.stdout, (args, actual, expected))
            exact_word(changed, words)
            require(changed[DIRECT, "source-word", "agree"] == words and
                    tuple(agreement(changed, point)
                          for point in ("built", "appended", "suffix", "decoded")) ==
                    (built, appended, suffix, decoded), (args, changed))
        stale, negative = observe(faulted, ["append", "8", "2"], records/"stale-append",
                                  fault="append-revision")
        require(stale == run([plain, "append", "8", "2"], before()).stdout and
                negative[ROUTE, "word", "not-covered changed-read"] == 2 and
                agreement(negative, "word") == 1, negative)
        print("Intact root and linked prefixes classify only new atoms; an equation or rewritten prefix rebuilds.")

        oversized, declined = observe(active, ["cold", "4100"], records/"bounded")
        require(oversized == run([plain, "cold", "4100"], before()).stdout and
                declined == {(ROUTE, "fallback", "agree"): 1,
                             (ROUTE, "word", "not-covered unsupported-prepared-source"): 1}, declined)
        wide = records/"wide.metta"
        wide.write_text("".join(f"(irrelevant {i})\n" for i in range(4100)) +
                        "(= (census-wide $x) (seen $x))\n!(collapse (census-wide tag))\n")
        flags = ["--lang", "he", "--profile", "extended", wide]
        baseline = run([reference, *flags], before())
        result, capped = observe(observed, flags, records/"capped")
        require(not baseline.stderr and baseline.stdout == result and
                capped == {(ROUTE, "fallback", "agree"): 1,
                           (ROUTE, "word", "not-covered resource"): 1}, capped)
        print("Neither a mere size difference, an unsupported store, nor a scan cut certifies reuse.")

        for profile in ("he", "extended"):
            flags = ["--lang", "he", "--profile", profile, HERE/"he-prepared-census-append.metta"]
            baseline = run([reference, *flags], before())
            actual, added = observe(observed, flags, records/f"{profile}-append",
                                    routes=(DIRECT, ROUTE))
            require(not baseline.stderr and baseline.stdout == actual, (profile, actual))
            exact_word(added, 3)
            require(added[DIRECT, "source-word", "agree"] == 3 and
                    tuple(agreement(added, point) for point in ("built", "appended", "suffix")) ==
                    (2, 1, 2), (profile, added))
            for kind, file, builds, repairs in (
                ("same-value", RANK_FIXTURE, 2, 0),
                ("same-atom-id", HERE/"he-prepared-census-rank-ground.metta", 1, 1),
            ):
                flags = ["--lang", "he", "--profile", profile, file]
                baseline = run([reference, *flags], before())
                actual, edits = observe(observed, flags, records/f"{profile}-{kind}",
                                        routes=(DIRECT, ROUTE))
                require(not baseline.stderr and baseline.stdout == actual, (profile, kind, actual))
                exact_word(edits, 2)
                require(agreement(edits, "built") == builds and
                        agreement(edits, "repaired") == repairs and
                        edits[DIRECT, "selected-source", "agree"] == 4, (profile, kind, edits))
        print("Both HE profiles keep the answers and repair only the witnessed raw deletion.")

        # A family-level dispatch flag must follow CLI configuration even
        # when the constructor did not see a CETTA_CHECK setting.
        flag_report = records/"cli"
        flags = ["--lang", "he", "--profile", "extended", RANK_FIXTURE]
        baseline = run([reference, *flags], before())
        cli = run([observed, "--check", f"{ROUTE}=checked", *flags],
                  dict(before(), CETTA_CHECK_REPORT=str(flag_report)))
        require(not (baseline.stderr or cli.stderr) and cli.stdout == baseline.stdout, cli)
        alone = observations(flag_report)
        exact_word(alone, 2)
        require(all(route == ROUTE for route, _, _ in alone), alone)
        traced = run([observed, *flags], dict(before(), CETTA_PRIVATE_PREPARED_TRAIL="rank-witness"))
        require(traced.stdout == baseline.stdout and "[pure-trail]\tcompile" in traced.stderr,
                "trace-only preparation must still select the observed cursor")
        print("CLI-only census and trace-only activation both reach the prepared family.")

        mixed = records/"mixed.metta"
        mixed.write_text((HERE/"he-prepared-attempts.metta").read_text() + "\n" + OPEN_RULE + OPEN_CALL)
        flags = ["--lang", "he", "--profile", "extended", mixed]
        baseline = run([reference, *flags], dict(before(), CETTA_HE_SHARED_EXECUTION="0"))
        actual, joint = observe(observed, flags, records/"joint",
                                routes=(OPEN, DIRECT, ATTEMPTS, DELIVERY, ROUTE), shared="0")
        require(not baseline.stderr and baseline.stdout == actual and
                joint[OPEN, "both-open-offer", "agree"] == 1 and
                joint[ATTEMPTS, "head-image", "agree"] > 0 and
                joint[DELIVERY, "accept", "agree"] > 0 and agreement(joint, "word") > 0 and
                all(status == "agree" for _, _, status in joint), joint)
        print("A composed guest reaches original both-open, decision, delivery and cached source checks.")
        receipt_controls(active, records)


if __name__ == "__main__":
    main()
