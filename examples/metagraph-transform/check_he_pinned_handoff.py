#!/usr/bin/env python3
"""Check that HE consumes a pending occurrence and its suffix on the same scan."""

import argparse
from itertools import product
from pathlib import Path
from random import Random
from tempfile import TemporaryDirectory

from check_equation_emission_vectors import require
from check_he_native_first_scan import OFFER
from check_he_open_first_scan import BACKENDS, BYPASS, FIRST_ANSWER, IMPORT, PADDING, observe


SAVED, ADOPTED, CHANGED_VIEW, OTHER_QUESTION, PRIOR_DELIVERY, SKIPPED = range(48, 54)
ALIAS_REFUTED = 55


def prefix(name, template="$out"):
    return f"""
(= ({name} $k) (match &self (candidate $k tag $out) {template}))
(= ({name} $k) no-result)
(candidate anchor tag warm)
!(collapse (tcalc:space-eval &self (quote ({name} anchor))))
"""


def named():
    yield "effect-then-resume", prefix("lookup") + """
(= (delayed) (let $side (println! marked) Empty))
!(add-atom &self (candidate $same $same refuted-1))
!(add-atom &self (candidate $same $same refuted-2))
!(add-atom &self (candidate $key tag (delayed)))
!(add-atom &self (candidate key tag rescued))
!(collapse (once (lookup key)))
""", "[(rescued)]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 2}, 1
    yield "unresolved-keeps-its-identity", prefix("lookup") + """
!(add-atom &self (candidate $same $same refuted))
!(add-atom &self (candidate $key tag (pair $live $live)))
!(add-atom &self (candidate key tag too-late))
!(collapse (once (lookup key)))
""", "[((pair $live $live))]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 1}, 0
    yield "earlier-delivery-is-not-a-refutation", prefix(
        "lookup", "(let wanted $out accepted)"
    ) + """
(= (delayed) (let $side (println! marked) wanted))
!(add-atom &self (candidate $key tag wrong))
!(add-atom &self (candidate $key tag (delayed)))
!(add-atom &self (candidate key tag too-late))
!(collapse (once (lookup key)))
!(collapse (once (lookup another)))
""", "[(accepted)]\n[(accepted)]\n", {PRIOR_DELIVERY: 1, SAVED: 0, ADOPTED: 0, BYPASS: 1}, 2
    yield "effect-edits-the-live-space", prefix("lookup") + """
(= (delayed) (let $side (remove-atom &self (candidate key tag retained)) Empty))
!(add-atom &self (candidate $same $same refuted))
!(add-atom &self (candidate $key tag (delayed)))
!(add-atom &self (candidate key tag retained))
!(collapse (once (lookup key)))
!(collapse (match &self (candidate key tag retained) unexpectedly-live))
""", "[(retained)]\n[()]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 1}, 0
    yield "same-head-different-variable-sharing", """
(= (lookup $k) (match &self (candidate $k tag $same $same) coupled))
(= (lookup $k) (match &self (candidate $k tag $left $right) $right))
(= (lookup $k) no-result)
(candidate anchor tag warm warm)
!(collapse (tcalc:space-eval &self (quote (lookup anchor))))
!(add-atom &self (candidate $same $same a b))
!(add-atom &self (candidate $key tag plain (pair $open $open)))
!(add-atom &self (candidate key tag plain later))
!(collapse (once (lookup key)))
""", "[((pair $open $open))]\n", {SAVED: 1, ADOPTED: 1, OTHER_QUESTION: 1, SKIPPED: 1}, 0
    yield "alias-at-two-nested-parts", """
(= (lookup $k) (match &self (candidate $k tag (port left) (port right) $out) $out))
(= (lookup $k) no-result)
(candidate anchor tag (port left) (port right) warm)
!(collapse (tcalc:space-eval &self (quote (lookup anchor))))
!(add-atom &self (candidate $k tag (port $same) (port $same) wrong))
!(add-atom &self (candidate $k tag (port left) (port right) (pair $live $live)))
!(add-atom &self (candidate key tag (port left) (port right) too-late))
!(collapse (once (lookup key)))
""", "[((pair $live $live))]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 1, ALIAS_REFUTED: 1}, 0
    yield "blocked-port-is-not-refuted", """
(= (lookup $k) (match &self (candidate $k tag (port leaf) (port (port leaf)) $out) $out))
(= (lookup $k) no-result)
(candidate anchor tag (port leaf) (port (port leaf)) warm)
!(collapse (tcalc:space-eval &self (quote (lookup anchor))))
!(add-atom &self (candidate $k tag $whole (port $whole) reached))
!(collapse (once (lookup key)))
""", "[(reached)]\n", {FIRST_ANSWER: 1, ALIAS_REFUTED: 0, ADOPTED: 0}, 0
    yield "two-equal-rigid-keys-agree", prefix("lookup") + """
!(add-atom &self (candidate $same $same intended))
!(collapse (once (lookup tag)))
""", "[(intended)]\n", {FIRST_ANSWER: 1, ALIAS_REFUTED: 0, ADOPTED: 0}, 0
    ready = """
(= (delayed) (let $side (println! marked) released))
""" + prefix("lookup") + """
!(add-atom &self (candidate $same $same refutation))
!(add-atom &self (candidate $key tag (held (delayed))))
!(collapse (once (lookup key)))
"""
    yield ("owner-holds-typed-operand", "(: held (-> Atom Atom))\n" + ready,
           "[((held (delayed)))]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 1}, 0)
    yield ("owner-evaluates-untyped-operand", ready,
           "[((held released))]\n", {SAVED: 1, ADOPTED: 1, SKIPPED: 1}, 1)
    yield ("owner-sees-installed-demand", ready + """
!(add-atom &self (: held (-> Atom Atom)))
!(collapse (once (lookup key)))
""", "[((held released))]\n[()]\n[((held (delayed)))]\n",
           {SAVED: 2, ADOPTED: 2, SKIPPED: 2}, 1)


def generated():
    rng = Random(19731)
    lines, rejected = [], 0
    for i in range(24):
        names = f"pick-{i}", f"bucket-{i}"
        picked, bucket = names
        lines += [f"(= ({picked} $k) (match &self ({bucket} $k tag $out) $out))",
                  f"(= ({picked} $k) exhausted)",
                  f"({bucket} anchor tag warm)",
                  f"!(collapse (tcalc:space-eval &self (quote ({picked} anchor))))"]
        repeats = rng.randrange(1, 13)
        lines += [f"!(add-atom &self ({bucket} $same $same no-{j}))" for j in range(repeats)]
        lines += [f"!(add-atom &self ({bucket} $k tag (pair $value $value)))",
                  f"!(add-atom &self ({bucket} key tag later))",
                  f"!(collapse (once ({picked} key)))"]
        rejected += repeats
    return ("generated-suffixes", "\n".join(lines) + "\n", None,
            {SAVED: 24, ADOPTED: 24, SKIPPED: rejected}, 0)


def changed_view(binary, root, append):
    prelude = IMPORT + PADDING + prefix("lookup")
    if append:
        prelude += """
(= (delayed) (let $side (println! marked) Empty))
!(add-atom &self (candidate $same $same refutation))
!(add-atom &self (candidate key tag (delayed)))
"""
        mutation = "(add-atom &self (candidate key tag current-answer))"
    else:
        prelude += """
(= (delayed) (let $side (println! marked) removed-result))
!(add-atom &self (candidate $same $same refutation))
!(add-atom &self (candidate key tag (delayed)))
!(add-atom &self (candidate key tag current-answer))
"""
        mutation = "(remove-atom &self (candidate key tag (delayed)))"
    subject = root / "changed-view.metta"
    reference = root / "explicit-edit.metta"
    subject.write_text(prelude + "!(collapse (once (lookup key)))\n")
    reference.write_text(prelude + f"""
!(let $ignored {mutation}
      (collapse (once (lookup key))))
""")
    for backend, low in product(BACKENDS, (False, True)):
        expected, _ = observe(binary, reference, backend, "owner", low)
        actual, events = observe(binary, subject, backend, "hybrid-handoff", low,
                                 {"CETTA_TEST_EDIT_HANDOFF": "append" if append else "remove"})
        require(expected.endswith("[(current-answer)]\n") and actual == expected and
                actual.count("marked\n") == int(append),
                ("stale snapshot used", backend, low, append, actual, expected))
        require(events.get(SAVED) == events.get(CHANGED_VIEW) == 1 and not events.get(ADOPTED),
                ("stale image was not actually offered", backend, low, events))
    return 4


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("--scratch", type=Path, required=True)
    parser.add_argument("--observer", action="store_true")
    parser.add_argument("--edit-control", type=Path)
    args = parser.parse_args()
    comparisons = 0
    with TemporaryDirectory(prefix="first-pinned-handoff-", dir=args.scratch) as root:
        for name, body, suffix, want, effects in (*named(), generated()):
            guest = Path(root) / f"{name}.metta"
            guest.write_text(IMPORT + PADDING + body)
            for backend, low in product(BACKENDS, (False, True)):
                expected, _ = observe(args.binary.absolute(), guest, backend, "owner", low)
                require(suffix is None or expected.endswith(suffix), ("HE control", name, expected))
                require(expected.count("marked\n") == effects, ("effects changed", name, expected))
                for mode in ("hybrid-open", "hybrid-handoff"):
                    outcome, events = observe(args.binary.absolute(), guest, backend, mode, low)
                    require(outcome == expected, (name, backend, low, mode, outcome, expected))
                    if args.observer:
                        if mode == "hybrid-handoff":
                            require(all(events.get(k, 0) == v for k, v in want.items() if k != SKIPPED),
                                    ("wrong handoff", name, backend, low, events, want))
                            if want.get(ADOPTED):
                                # A less selective reader can also offer unrelated atoms.
                                # Every offer before the pending one must be accounted for.
                                skipped = events.get(SKIPPED, 0)
                                remaining = events.get(OFFER, 0) - events[ADOPTED]
                                complete = (skipped <= remaining if want.get(OTHER_QUESTION)
                                            else skipped == remaining)
                                require(skipped >= want[SKIPPED] and complete,
                                        ("unaccounted prefix", name, backend, low, events, want))
                        else:
                            require(not any(events.get(k) for k in (SAVED, ADOPTED, SKIPPED)),
                                    ("unexpected handoff", backend, name, events))
                    comparisons += 1
        if args.edit_control:
            for append in (False, True):
                comparisons += changed_view(args.edit_control.absolute(), Path(root), append)
    print(f"{comparisons} pinned handoff comparisons passed.")


if __name__ == "__main__":
    main()
