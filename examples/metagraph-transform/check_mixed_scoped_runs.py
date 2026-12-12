"""Cross-check reached scopes, causal orders and later observations.

The hosted reference creates separate labelled occurrences. C reads the
actual occurrence A made, not an occurrence inferred from an equal result.
The Lean port separately checks replacement at the original nested paths.
"""
import argparse
import json
from pathlib import Path
from check_scoped_activation import compare, guest_fixture, require


def normal(plan, numbered=False):
    """Independent certificate oracle for the three concrete participants."""
    def permitted(word):
        scopes = [n for _, n in word]
        return len(set(scopes)) == len(scopes) and set(scopes).isdisjoint({7, 41})
    source, target = list(plan["source"]), plan["target"]
    if not permitted(source) or not permitted(target):
        return False
    uses_policy = numbered and any(i == 2 for i, _ in target)
    if uses_policy and not plan["registered"]:
        return False

    def trace(word, previous=None):
        for i, n in word:
            if i == 0:
                previous = n
            if i == 2 and (previous is None or (numbered and 10 not in (previous, n))):
                return False, previous
        return True, previous

    if numbered:
        require((trace(source)[0], trace(target)[0]) == (plan["sourceRuns"], plan["targetRuns"]), plan)
    for j in plan["swaps"]:
        if j < 0 or j + 1 >= len(source):
            return False
        reached, seen = trace(source[:j])
        pair = source[j:j+2]
        if not reached or any(not trace([v], seen)[0] for v in pair):
            return False
        a, b = [v[0] for v in pair]
        # Two copies of the same selected destination conflict. A and C
        # share a read/write dependency. C is enabled only after A.
        if a == b or {a, b} == {0, 2}:
            return False
        source[j], source[j+1] = source[j+1], source[j]
    if [i for i, _ in source] != [i for i, _ in target]:
        return False
    return not uses_policy or all((a == 10) == (b == 10) for (_, a), (_, b) in zip(source, target))


class Oracle:
    def __init__(self):
        self.code, self.expected = [], []

    def reset(self):
        self.code.append("RESET")

    def fire(self, locals_, *ops, ok=True, cut="after"):
        self.code.extend([f"FIRE locals={locals_} fresh=0 cut={cut} budget=-1", *ops, "END"])
        self.expected.append("ADMITTED" if ok else "REFUSED")

    def text(self):
        return "\n".join(self.code) + "\n"


def mixed(data):
    q = Oracle()
    for entry in data["orders"]:
        word = entry["word"]
        require(sorted(word) == [0, 1, 2], word)
        require(entry["admitted"] == (word.index(0) < word.index(2)), entry)
        q.reset()
        q.fire(1, "MAKE 0 0 0 (seed (lam (lam (pair (pair ^1 ^1) (pair ^0 $0)))))")
        ids = {}
        for j, i in enumerate(word):
            if i < 2:
                q.fire(2, "READ 1 (seed (lam (@apply $0 ^0)))", f"MAKE 0 0 0 (w{i} (lam (@apply $0 $1)))")
            elif 0 not in ids:
                q.fire(5, "READ 99 (w0 (lam (lam (@apply $0 ^0))))", "MAKE 0 0 0 (w2 (lam (@apply $0 $1)))", ok=False)
                # Refusal did not publish C or advance the next occurrence.
                q.fire(0, "MAKE 0 0 0 sentinel")
                q.fire(0, f"READ {j+2} sentinel")
                break
            else:
                q.fire(5, f"READ {ids[0]} (w0 (lam (lam (@apply $0 ^0))))",
                       f"READ {ids[0]} (w0 (lam (lam (pair (pair $2 $3) (pair ^0 $4)))))",
                       "EQ $2 | $3", "MAKE 0 0 0 (w2 (lam (@apply $0 $1)))")
            ids[i] = j + 2
        if not entry["admitted"]:
            continue
        def read(i, x, y, z, c):
            p = f"(pair (pair {x} {y}) (pair {z} {c}))"
            return f"READ {ids[i]} (w{i} (lam " + (f"(lam {p})" if i < 2 else p) + "))"
        # All ten unknown fields are read independently. An equality test
        # below must check sharing; the pattern itself must not create it.
        reads = [read(0, "$0", "$1", "^0", "$8"), read(1, "$2", "$3", "^0", "$9"),
                 read(2, "$4", "$5", "$6", "$7")]
        q.fire(10, *reads, "EQ $0 | $1", "EQ $2 | $3", "EQ $4 | $0", "EQ $5 | $0",
               "EQ $7 | $8", "EQ $7 | $9")
        q.fire(10, *reads, "TELL $0 | a", "TELL $2 | b", "TELL $6 | c", "TELL $7 | caller")
        for probe in data["probes"]:
            expected = ["a","a","b","b","a","a","c","caller"]
            require(probe["matches"] == (probe["values"] == expected), probe)
            q.fire(10, *reads, *(f"EQ ${i} | {val}" for i, val in enumerate(probe["values"])), ok=probe["matches"])
    return q


def adjacent_guards():
    """Reference-only: nonlinear scans and a delayed disequality under lam."""
    q = Oracle()
    for cut in ("before", "after"):
        for stored in ("made", "told", "schema"):
            q.reset()
            if stored == "made":
                q.fire(1, "MAKE 0 0 0 (pair (lam $0) (lam ^0))")
            elif stored == "told":
                q.fire(2, "TELL $0 | (pair (lam $1) (lam ^0))", "MAKE 0 0 0 $0")
            else:
                q.fire(0, "MAKE 0 1 0 (pair (lam $0) (lam ^0))")
            # A schema local is opened per scan; it is not raw binder text.
            for op in ("NONE 0 (pair $0 $0)", "COUNT 0 0 (pair $0 $0)", "COLLECT 0 - (pair $0 $0)"):
                q.fire(1, op, cut=cut)
            q.fire(1, "COUNT 0 1 (pair $0 $0)", cut=cut, ok=False)
            if stored == "schema":
                q.fire(0, "MAKE 0 0 4 (pair (lam ^0) (lam ^0))")
                for obs in ("COUNT 0 1 (pair $0 $0)", "COLLECT 0 4 (pair $0 $0)"):
                    # With an open query parameter there is only a possible
                    # match. A previous read settles it at either guard cut.
                    q.fire(1, obs, cut=cut, ok=False)
                    q.fire(1, "READ 4 (pair $0 $0)", obs, cut=cut)
                    q.fire(1, "TELL $0 | (lam ^0)", obs, cut=cut, ok=cut == "after")
                q.fire(1, "READ 4 (pair $0 $0)", "COLLECT 0 1 (pair $0 $0)", cut=cut, ok=False)
    for idx in (0, 1):
        q.reset()
        q.fire(2, "MAKE 0 0 0 (slots $0 $1)")
        q.fire(0, f"APART (lam ?0) | (lam (f ^{idx}))")
        q.fire(0, "TELL ?0 | (f ?1)")
        q.fire(0, "TELL ?1 | ^0", ok=idx==0)
    return q


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("vectors", type=Path)
    parser.add_argument("--tcalc-reference", type=Path)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--rust-he", type=Path)
    parser.add_argument("--swi-petta", type=Path)
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    data = json.loads(args.vectors.read_text())
    require(data["format"] == "mixed-scoped-runs-v1", "bad format")
    for p in data["plans"]:
        require(normal(p) == p["certificate"], p)
    for p in data["policies"]:
        require(normal(p, numbered=True) == p["certificate"], p)
    print(f'{len(data["plans"])} certificate and {len(data["policies"])} policy expectations')
    m = mixed(data)
    if args.tcalc_reference:
        t = args.tcalc_reference.resolve(strict=True)
        for label, group in (("mixed terms", m), ("reference-only guard controls", adjacent_guards())):
            print(label)
            compare(t, group.text(), group.expected)
    if args.cetta or args.rust_he or args.swi_petta:
        guest_fixture(args, "equation-export-consumer.metta", ("yes", "yes", "yes", "no", "no", "no", "yes"))


if __name__ == "__main__":
    main()
