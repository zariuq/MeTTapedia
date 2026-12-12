#!/usr/bin/env python3
"""Verify that refutations share the HE owner's scan across actual bodies."""

import argparse
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_he_open_first_scan import BACKENDS, IMPORT, PADDING, observe


OWNER_REFUTER, OWNER_REFUTED, AFTER_MATCH = 56, 57, 58


def named():
    yield "prior-delivery-then-refutations", """
(= (later) (let $ignored (println! late-body) wanted))
(= (find $k) (match &self (candidate $k tag $out) (let wanted $out accepted)))
(= (find $k) exhausted)
(candidate anchor tag wanted)
!(collapse (tcalc:space-eval &self (quote (find anchor))))
!(add-atom &self (candidate $k tag wrong))
!(add-atom &self (candidate $same $same refutation-1))
!(add-atom &self (candidate $same $same refutation-2))
!(add-atom &self (candidate $key tag (later)))
!(collapse (once (find key)))
""", "[(accepted)]\n", ("late-body",), 2
    yield "earlier-body-changes-readiness", """
(= (change-demand)
   (let $p (println! installed)
     (let $i (add-atom &self (: held (-> Atom Atom))) Empty)))
(= (must-be-held) (let $p (println! incorrectly-evaluated) wrong))
(= (find $k)
   (match &self (candidate $k tag (part left) (part right) $out) $out))
(= (find $k) exhausted)
(candidate anchor tag (part left) (part right) warm)
!(collapse (tcalc:space-eval &self (quote (find anchor))))
!(add-atom &self (candidate key tag (part left) (part right) (change-demand)))
!(add-atom &self (candidate $key tag (part $same) (part $same) wrong-a))
!(add-atom &self (candidate $key tag (part $same) (part $same) wrong-b))
!(add-atom &self (candidate key tag (part left) (part right) (held (must-be-held))))
!(collapse (once (find key)))
""", "[((held (must-be-held)))]\n", ("installed",), 2
    yield "earlier-body-removes-pending-answer", """
(= (drop-later)
   (let $p (println! removed)
     (let $i (remove-atom &self (candidate key tag retained)) Empty)))
(= (find $k) (match &self (candidate $k tag $out) $out))
(= (find $k) exhausted)
(candidate anchor tag warm)
!(collapse (tcalc:space-eval &self (quote (find anchor))))
!(add-atom &self (candidate key tag (drop-later)))
!(add-atom &self (candidate $same $same refutation))
!(add-atom &self (candidate key tag retained))
!(collapse (once (find key)))
!(collapse (match &self (candidate key tag retained) unexpectedly-live))
""", "[(retained)]\n[()]\n", ("removed",), 1
    yield "not-a-refutation-if-literals-agree", """
(= (find $k) (match &self (candidate $k tag $out) $out))
(= (find $k) exhausted)
(candidate anchor tag warm)
!(collapse (tcalc:space-eval &self (quote (find anchor))))
!(add-atom &self (candidate $same $same remains))
!(collapse (once (find tag)))
""", "[(remains)]\n", (), 0
    yield "repeated-query-part-refutes-two-stored-symbols", """
(= (later) (let $p (println! late-body) wanted))
(= (find $k)
   (match &self (candidate $k tag (part $again) (part $again) $out)
     (let wanted $out accepted)))
(= (find $k) exhausted)
(candidate anchor tag (part same) (part same) wanted)
!(collapse (tcalc:space-eval &self (quote (find anchor))))
!(add-atom &self (candidate key tag (part same) (part same) wrong))
!(add-atom &self (candidate key tag (part left) (part right) wrong-a))
!(add-atom &self (candidate key tag (part right) (part left) wrong-b))
!(add-atom &self (candidate key tag (part same) (part same) (later)))
!(collapse (once (find key)))
""", "[(accepted)]\n", ("late-body",), 2


def generated():
    random = Random(18440)
    lines, wanted = [], 0
    for i in range(24):
        run, relation, earlier, later = (f"{name}-{i}" for name in ("run", "rel", "earlier", "later"))
        lines += [
            f"(= ({earlier}) (let $p (println! earlier) Empty))",
            f"(= ({later}) (let $p (println! later) winning-{i}))",
            f"(= ({run} $k) (match &self ({relation} $k tag $out) $out))",
            f"(= ({run} $k) exhausted)",
            f"({relation} anchor tag warm)",
            f"!(collapse (tcalc:space-eval &self (quote ({run} anchor))))",
            f"!(add-atom &self ({relation} key tag ({earlier})))",
        ]
        count = random.randrange(1, 13)
        lines += [f"!(add-atom &self ({relation} $same $same lost-{j}))" for j in range(count)]
        lines += [f"!(add-atom &self ({relation} key tag ({later})))",
                  f"!(collapse (once ({run} key)))"]
        wanted += count
    return "generated-interleaving", "\n".join(lines) + "\n", None, ("earlier", "later") * 24, wanted


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--observer", action="store_true")
    args = parser.parse_args()
    comparisons = 0
    with TemporaryDirectory(prefix="first-owned-prefix-", dir=args.scratch) as root:
        for name, body, suffix, effects, refuted in (*named(), generated()):
            guest = Path(root) / f"{name}.metta"
            guest.write_text(IMPORT + PADDING + body)
            for backend, low in product(BACKENDS, (False, True)):
                expected, _ = observe(args.binary.absolute(), guest, backend, "owner", low)
                require(suffix is None or expected.endswith(suffix), ("HE source", name, expected))
                observed = tuple(line for line in expected.splitlines() if not line.startswith("["))
                require(observed == effects, ("source effects", name, observed, effects))
                for mode in ("hybrid-handoff", "owner-prefix", "hybrid-frame"):
                    outcome, events = observe(args.binary.absolute(), guest, backend, mode, low)
                    require(outcome == expected, (name, backend, low, mode, outcome, expected))
                    if args.observer:
                        if mode == "hybrid-handoff" or not refuted:
                            require(not events.get(AFTER_MATCH), ("unexpected refutation", mode, name, events))
                        else:
                            require(events.get(OWNER_REFUTER, 0) > 0 and
                                    events.get(OWNER_REFUTED, 0) >= refuted and
                                    events.get(AFTER_MATCH, 0) == refuted,
                                    ("no refutation from the live owner", mode, name, backend, low, events))
                    comparisons += 1
    print(f"{comparisons} owner-held prefix comparisons passed.")


if __name__ == "__main__":
    main()
