"""Verify linked occurrence attribution without substituting a guest evaluator."""
import argparse
from collections import Counter
from itertools import count
import os
from pathlib import Path
import subprocess
import tempfile

from build_petta_application_observer import digest
from build_petta_ordinary_checked import ROUTE
from check_petta_compiled_origin_observer import read_manifest
from check_petta_open_origin_observer import require
from check_petta_ordinary_checked import report


LEFT = """(left-pad marker)
(= (member-pick $x) (quote (same $x)))
(= (member-pick $x) (quote (left $x)))
(: member-hold (-> Atom Atom))
"""
RIGHT = """(right-pad marker)
(= (member-pick $x) (quote (same $x)))
(= (member-pick $x) (quote (right $x)))
"""
BODY = """(= (member-pick $x) (quote (local $x)))
(= (member-hold $x) (quote (held $x)))
(= (member-payload $x) (quote (evaluated $x)))
!(observed (collapse (member-pick token)))
!(typed (collapse (member-hold (member-payload token))))
!(eager (collapse (member-pick (member-payload token))))
!(import! &written-left member-left)
!(remove-atom &written-left (: member-hold (-> Atom Atom)))
!(typed-after-edit (collapse (member-hold (member-payload token))))
!(add-atom &written-left (= (member-pick $x) (quote (added $x))))
!(observed-after-edit (collapse (member-pick token)))
"""


def expected(members, linked):
    def values(order, value):
        return " ".join(f"({item} {value})" for item in order)

    def word(add=False):
        result = ["local"] if linked else []
        for side in members:
            result += ["same", side]
            if linked and add and side == "left":
                result.append("added")
        return result if linked else result + ["local"]

    held = "((quote (held (member-payload token))))"
    return [
        "true", "true",
        f"(observed ({values(word(), 'token')}))",
        f"(typed {held})",
        f"(eager ({values(word(), '(evaluated token)')}))",
        "true", "true",
        "(typed-after-edit ((held (evaluated token))))" if linked
        else f"(typed-after-edit {held})",
        "true",
        f"(observed-after-edit ({values(word(add=True), 'token')}))",
    ]


def run(binary, profile, source, linked, env):
    flags = ([] if profile == "default" else ["--profile", profile])
    if linked:
        flags.append("--petta-linked-import")
    finished = subprocess.run([binary, "--lang", "petta", *flags, source],
                              text=True, capture_output=True, env=env, timeout=30)
    require(finished.returncode == 0 and not finished.stderr,
            ("unexpected process result", profile, linked, finished))
    return finished.stdout.splitlines()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("frozen", type=Path)
    parser.add_argument("native", type=Path)
    parser.add_argument("--work-dir", type=Path, required=True)
    parser.add_argument("--rigid", action="store_true", help="use the mixed named-rule observation")
    args = parser.parse_args()
    native, frozen = args.native.resolve(strict=True), args.frozen.resolve(strict=True)
    stock, checked, fault = frozen / "control", native / "checked", native / "fault"
    manifest = read_manifest(native / "inputs.sha256")

    def pinned():
        require(manifest["frozen-manifest"] == digest(frozen / "inputs.sha256") and
                manifest["stock-control"] == digest(stock) and
                all(manifest[b.name] == digest(b) for b in (checked, fault)), "inputs changed")

    pinned()
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_PETTA_"))}
    env.update(CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
    runs, verdicts = Counter(), Counter()
    with tempfile.TemporaryDirectory(prefix="petta-linked-inventory-", dir=args.work_dir) as d:
        d = Path(d)
        (d / "member-left.metta").write_text(LEFT)
        (d / "member-right.metta").write_text(RIGHT)
        guest = d / "guest.metta"
        serial = count()

        def verify(binary, profile, linked, fault_name=None):
            output = d / f"report-{next(serial)}.data"
            opts = dict(env, CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(output))
            if fault_name:
                opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = fault_name
            observed = run(binary, profile, guest, linked, opts)
            return observed, report(output, "checked")

        for profile in ("default", "extended"):
            for members in (("left", "right"), ("right", "left")):
                plain = "".join(f"!(import! &self member-{side})\n" for side in members) + BODY
                guest.write_text(plain)
                for linked in (False, True):
                    want = expected(members, linked)
                    baseline = run(stock, profile, guest, linked, env)
                    got, evidence = verify(checked, profile, linked)
                    require(got == baseline == want, ("changed program", profile, members, linked, got))
                    require(not any(n for k, n in evidence.items() if k[1] == "disagree") and
                            evidence["source", "agree"] > 12 and
                            (evidence["linked", "agree"] > 0) == linked and
                            not any(n for k, n in evidence.items()
                                    if k[:2] == ("linked", "not-covered")),
                            ("native member read was not established", profile, members, evidence))
                    runs["linked" if linked else "copied"] += 1
                    verdicts.update(evidence)
                    if linked:
                        mutated, bad = verify(fault, profile, linked, "equal-member-inventory")
                        require(mutated == want and bad["linked", "disagree"] > 0 and
                                all(n == evidence[k] for k, n in bad.items() if k[0] != "linked"),
                                ("equal member substitution accepted or changed evaluation", bad))
                        runs["wrong equal member"] += 1
                for cause, prefix in (
                    ("unsupported-shape", "(= ((structured head) $y) untouched)\n"),
                    ("resource", "(unused padding)\n" * 1100),
                ):
                    guest.write_text(prefix + plain)
                    got, declined = verify(checked, profile, True)
                    if args.rigid and cause == "unsupported-shape":
                        # The named-head policy does not admit a compound
                        # operator. This stored atom is not an unknown
                        # candidate and cannot hide a literal named rule.
                        require(got == expected(members, True) and
                                declined["linked", "agree"] > 0 and
                                declined["linked", "disagree"] == 0 and
                                declined["linked", "not-covered", cause] == 0,
                                ("non-rule changed the named read", declined))
                        runs["ignored non-rule"] += 1
                    else:
                        require(got == expected(members, True) and
                                declined["linked", "not-covered", cause] and
                                declined["linked", "agree"] == declined["linked", "disagree"] == 0,
                                ("out of scope did not decline", cause, declined))
                        runs[cause] += 1
    pinned()
    print("linked inventory:", dict(runs))
    print("positive observations:", {k: n for k, n in verdicts.items() if k[1] == "agree"})


if __name__ == "__main__":
    main()
