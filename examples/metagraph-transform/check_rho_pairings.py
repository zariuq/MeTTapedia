#!/usr/bin/env python3
"""Compare the Lean closed-channel criterion, all pairings, and two ground Transform stores."""
import argparse
from itertools import permutations
from math import comb, factorial
from pathlib import Path
import tempfile

from check_channel_rounds_host import read_run
from check_prefix_host import trace_file


def expected(n, forward, live):
    # Match each physical receiver to a different physical sender, even for
    # identical bodies and messages. Observation is the bag of live outputs.
    return {sum(bool(forward & (1 << i)) and bool(live & (1 << j))
                for i, j in enumerate(order)) for order in permutations(range(n))}


def source(n, forward, live):
    receivers = ["(recv forward)" if forward & (1 << i) else "(recv discard)" for i in range(n)]
    senders = ["(send live)" if live & (1 << i) else "(send empty)" for i in range(n)]
    return "\n".join([*receivers, *senders,
                      "(rule forward-live (take (recv forward) (send live)) (make (delivered)))",
                      "(rule forward-empty (take (recv forward) (send empty)))",
                      "(rule discard (take (recv discard) (send $payload)))", ""])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", type=Path)
    parser.add_argument("lean_verdicts", type=Path, help="stdout from RhoPairingCheck.lean")
    parser.add_argument("--trace", action="store_true", help="verify providers on the positive and negative 2x2 controls")
    args = parser.parse_args()
    verdicts = {}
    for line in args.lean_verdicts.read_text().splitlines():
        n, f, l, answer = line.split()
        key = (int(n), int(f), int(l))
        if key in verdicts or answer not in ("true", "false"):
            raise ValueError(f"duplicate or invalid verdict: {line}")
        verdicts[key] = answer == "true"
    domain = {(n, f, l) for n in range(5) for f in range(2**n) for l in range(2**n)}
    if set(verdicts) != domain:
        raise ValueError("the Lean oracle must cover every layout for 0..4 participants on each side")
    binary = args.binary.resolve(strict=True)
    tested = 0
    with tempfile.TemporaryDirectory() as work:
        path = Path(work) / "channel.tcalc"
        trace = trace_file(Path(work)) if args.trace else None
        for (n, f, l), accept in sorted(verdicts.items()):
            want = expected(n, f, l)
            if accept != (len(want) == 1):
                raise ValueError(f"{n,f,l}: Lean says {accept}, independent final multiplicities {sorted(want)}")
            path.write_text(source(n, f, l))
            # Even distinguishing every participant, there are at most this
            # many partial matchings. Unlabelled ground exploration needn't spend all of it.
            budget = sum(comb(n,k)**2*factorial(k) for k in range(n+1))
            inspect = trace if (n,f,l) in ((2,1,1),(2,3,1)) else None
            runs = [read_run(binary, path, budget, native, inspect) for native in (False, True)]
            desired = {(("delivered",),)*k for k in want}
            for _, stat, outcomes in runs:
                if (stat["finished"] != "true" or int(stat["states"]) != int(stat["work"]) or
                        not 1 <= int(stat["work"]) <= budget or set(outcomes) != desired or len(outcomes) != len(desired)):
                    raise ValueError(f"{n,f,l}: wrong native terminal inventory: {stat} {outcomes} vs {desired}")
            if runs[0][0] != runs[1][0]:
                raise ValueError(f"{n,f,l}: distinct native reports")
            tested += factorial(n)
    print(f"{len(domain)} Lean verdicts, {sum(verdicts.values())} accepted; "
          f"{tested} independent full pairings; {2*len(domain)} native runs passed")


if __name__ == "__main__":
    main()
