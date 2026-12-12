#!/usr/bin/env python3
"""Price delivering open matches and backing out of an unsupported prefix."""

import argparse
import csv
from pathlib import Path
from tempfile import TemporaryDirectory

from bench_he_first_equation_demand import run
from check_he_native_first_scan import IMPORT, clean_environment


def specimen(size, requests, rejected, callable_answer, selector_kind="literal-key", earlier=False):
    checks = {"literal-key": "", "matched-prefix": "", "nested": "(port left) (port right) ",
              "query-correlation": "$shared $shared "}[selector_kind]
    same = {"literal-key": "", "matched-prefix": "", "nested": "(port left) (port right) ",
            "query-correlation": "same same "}[selector_kind]
    failing = {"literal-key": "$same $same ", "matched-prefix": "$key tag ",
               "nested": "$key tag (port $same) (port $same) ",
               "query-correlation": "$key tag left right "}[selector_kind]
    template = "(let wanted $out accepted)" if earlier else "$out"
    delivered = "wanted" if earlier else "returned"
    source = [
        IMPORT,
        f"(= (lookup-open $k) (match &self (candidate $k tag {checks}$out) {template}))",
        "(= (lookup-open $k) absent)",
        f"(= (delayed) (let $side (println! marked) {delivered}))",
        f"(candidate anchor tag {same}warm)",
    ]
    source += [f"(candidate other-{i} tag {same}filler-{i})" for i in range(size)]
    source += ["!(collapse (tcalc:space-eval &self (quote (lookup-open anchor))))"]
    if earlier:
        source.append(f"!(add-atom &self (candidate $key tag {same}wrong))")
    source += [f"!(add-atom &self (candidate {failing}refutation-{i}))"
               for i in range(rejected)]
    value = "(delayed)" if callable_answer else "$same"
    source += [f"!(add-atom &self (candidate $same tag {same}{value}))"]
    source += [f"!(collapse (once (lookup-open key-{i})))" for i in range(requests)]
    result = "accepted" if earlier else "returned"
    expected = [f"[({result})]"] * requests if callable_answer else [
        f"[(key-{i})]" for i in range(requests)
    ]
    return "\n".join(source) + "\n", ("\n".join(expected) + "\n").encode()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cpu", type=int, required=True)
    parser.add_argument("--trials", type=int, default=5)
    parser.add_argument("--include-handoff", action="store_true")
    parser.add_argument("--include-owner-frame", action="store_true")
    args = parser.parse_args()
    if args.trials < 1:
        parser.error("--trials must be positive")
    env = dict(clean_environment(), LC_ALL="C", CETTA_PLACEMENT_KEY="1",
               CETTA_HE_FIRST_DEMAND_PROBE="1", CETTA_HE_FIRST_DEMAND_PREPARED="1",
               CETTA_TCALC_EVAL="0")
    modes = ("owner", "scan", "hybrid-open")
    if args.include_handoff:
        modes += ("scan-open", "hybrid-handoff")
    if args.include_owner_frame:
        modes += ("owner-prefix", "hybrid-frame")
    cases = (
        ("one-open", 8192, 1, 0, False, "literal-key", False),
        ("open-delivery", 8192, 128, 0, False, "literal-key", False),
        ("refutations", 512, 128, 48, False, "literal-key", False),
        ("refuse-after-prefix", 512, 128, 48, True, "literal-key", False),
    )
    if args.include_handoff:
        cases += (("refuse-after-nested", 512, 128, 48, True, "nested", False),
                  ("refuse-after-other-constraint", 512, 128, 48, True, "query-correlation", False),
                  ("refuse-after-delivery", 512, 128, 48, True, "literal-key", True))
    if args.include_owner_frame:
        cases += (("query-correlation-after-delivery", 512, 128, 48, True, "query-correlation", True),
                  ("nested-stress-after-delivery", 512, 128, 1024, True, "nested", True),
                  ("nonrefutable-matches", 512, 128, 48, True, "matched-prefix", True))
    with TemporaryDirectory(prefix="open-first-price-", dir=args.scratch) as root, \
            args.output.open("x", encoding="utf-8", newline="") as out:
        table = csv.writer(out, delimiter="\t", lineterminator="\n")
        table.writerow(("case", "other_atoms", "requests", "refutations", "layout", "trial", *modes))
        guest, counts = (Path(root) / name for name in ("price.metta", "perf.txt"))
        for name, size, requests, rejected, raises_effect, selector_kind, earlier in cases:
            program, suffix = specimen(size, requests, rejected, raises_effect, selector_kind, earlier)
            guest.write_text(program)
            for layout in ("fixed", "random"):
                for trial in range(1, args.trials + 1):
                    observed = {
                        mode: run(args.binary.absolute(), guest, counts, dict(
                            env, CETTA_TCALC_FIRST_DEMAND="0" if mode == "owner" else "resident",
                            CETTA_TCALC_FIRST_FACTS=mode), args.cpu, layout)
                        for mode in (modes if trial % 2 else modes[::-1])
                    }
                    expected = observed["owner"][0]
                    if not expected.endswith(suffix) or expected.count(b"marked\n") != requests * raises_effect:
                        raise RuntimeError(f"unmatched source observation in {name}: {expected[-350:]!r}")
                    if not all(observed[mode][0] == expected for mode in modes):
                        raise RuntimeError(f"different full observation in {name}")
                    table.writerow((name, size, requests, rejected, layout, trial,
                                    *(observed[mode][1] for mode in modes)))
                    out.flush()


if __name__ == "__main__":
    main()
