"""Cross-check scoped captures, signed constraints, and independent rigid name supply.

The reference uses its original selected occurrences, not the proof's
nested store representation. Its absolute names @n are rigid eigenvalues,
not the export unknowns of the addressed-rule specimen.
"""
import argparse
from itertools import permutations
from pathlib import Path
from check_live_scoped_knowledge import run_backends
from check_scoped_activation import guest_fixture, require


class History:
    def __init__(self):
        self.steps = []

    def fire(self, locals_, *ops, cut="after", fresh=0, levels="", want="ADMITTED"):
        src = f"FIRE locals={locals_} fresh={fresh} cut={cut} budget=-1{levels}\n"
        self.steps.append((src + "".join(op + "\n" for op in ops) + "END\n", want))


DENY = "REFUSED reason=GUARD:0"
CONFLICT = "REFUSED reason=UNSOLVABLE"


def capture_order(order):
    h = History()
    h.fire(2, "MAKE 0 0 0 (seed (lam (lam (pair (pair ^1 ^1) (pair ^0 $0)))))",
           "MAKE 0 0 0 (switch $1)")
    ids = {}
    for j, i in enumerate(order):
        if i in "ab":
            tells = ["APART $1 | red", "TELL $2 | red"] if i == "a" else ["TELL $1 | red"]
            h.fire(3, "READ 1 (seed (lam (@apply $0 ^0)))", "READ 2 (switch $2)", *tells,
                   f"MAKE 0 0 0 ({i} (lam (@apply $0 $1)))")
        elif "a" not in ids:
            h.fire(2, "READ 99 (a (lam (lam (@apply $0 ^0))))", want="REFUSED reason=FITS")
            h.fire(0, "MAKE 0 0 0 sentinel")
            h.fire(0, f"READ {j+3} sentinel")
            break
        else:
            a = ids["a"]
            h.fire(5, f"READ {a} (a (lam (lam (@apply $0 ^0))))",
                   f"READ {a} (a (lam (lam (pair (pair $2 $3) (pair ^0 $4)))))",
                   "EQ $2 | $3", "DIFF $2 | red", "TELL $1 | $2",
                   "MAKE 0 0 0 (c (lam (@apply $0 $1)))", cut="before")
        ids[i] = j + 3
    if len(ids) == 3:
        # Distinct query variables: the READ patterns do not force the aliases being tested.
        reads = [f"READ {ids['a']} (a (lam (lam (pair (pair $0 $1) (pair ^0 $2)))))",
                 f"READ {ids['b']} (b (lam (lam (pair (pair $3 $4) (pair ^0 $5)))))",
                 f"READ {ids['c']} (c (lam (pair (pair $6 $7) (pair $8 $9))))"]
        h.fire(10, *reads, "EQ $0 | $1", "EQ $3 | $4", "EQ $6 | $0", "EQ $7 | $0", "EQ $8 | $0",
               "EQ $2 | $5", "EQ $2 | $9", "EQ $3 | red", "DIFF $8 | red")
        h.fire(10, *reads, "EQ $8 | $3", want=DENY)
        h.fire(10, *reads, "TELL $8 | red", want=CONFLICT)
        h.fire(10, *reads, "TELL $8 | blue", "TELL $5 | caller")
        h.fire(10, *reads, "EQ $0 | blue", "EQ $3 | red", "EQ $9 | caller")
    return h


def cut_histories():
    hs = []
    for cut in ["before","after"]:
        h = History()
        h.fire(1, "TELL $0 | red", "EQ $0 | red", "MAKE 0 0 0 got", cut=cut,
               want=DENY if cut == "before" else "ADMITTED")
        hs.append(h)
    for first in ["permission","contradiction"]:
        h = History()
        h.fire(1, "MAKE 0 0 0 (switch $0)")
        if first == "permission":
            h.fire(1, "READ 1 (switch $0)", "EQ $0 | red", cut="before", want=DENY)
        h.fire(1, "READ 1 (switch $0)", "TELL $0 | red")
        h.fire(1, "READ 1 (switch $0)", "EQ $0 | red", cut="before")
        h.fire(1, "READ 1 (switch $0)", "TELL $0 | blue", want=CONFLICT)
        hs.append(h)
    return hs


def supply_histories():
    hs = []
    for retained in ["apart","binding"]:
        h = History()
        h.fire(1, "MAKE 0 0 0 (slot $0)", levels=" llevels=2")
        h.fire(1, "TAKE 1 (slot $0)", ("APART" if retained=="apart" else "TELL")+" $0 | #0",
               fresh=1, levels=" llevels=2 flevels=1")
        # No occurrence remains. ?0 and @0 still matter to the following decisions.
        h.fire(0, "EQ @1 | @1", want="REFUSED reason=SHAPES")
        h.fire(0, "EQ #0 | @0", fresh=1, levels=" flevels=1", want=DENY)
        h.fire(0, "EQ @1 | @1", want="REFUSED reason=SHAPES")
        h.fire(0, "DIFF #0 | @0", fresh=1, levels=" flevels=1")
        h.fire(0, "TELL ?0 | @0" if retained=="apart" else "TELL ?0 | @1", want=CONFLICT)
        h.fire(0, "TELL ?0 | @1" if retained=="apart" else "EQ ?0 | @0")
        hs.append(h)
    for level in [0,2]:
        h = History()
        h.fire(2, "MAKE 0 0 0 (old $0 $1)", levels=f" llevels={level},{level}")
        h.fire(2, "TAKE 1 (old $0 $1)", "APART $0 | $1", levels=f" llevels={level},{level}")
        # ADVANCE with zero makes and no new occurrence containing the fresh name.
        h.fire(0, "DIFF #0 | red", fresh=1, levels=" flevels=1")
        h.fire(0, "TELL ?0 | @0", want=CONFLICT if level==0 else "ADMITTED")
        hs.append(h)
    for refused, actual in [(0,2),(2,0)]:
        h = History()
        h.fire(1, "MAKE 0 0 0 (slot $0)", levels=" llevels=1")
        h.fire(1, "TAKE 1 (slot $0)", "APART $0 | red", levels=" llevels=1")
        h.fire(0, "EQ blue | red", fresh=1, levels=f" flevels={refused}", want=DENY)
        h.fire(0, "EQ @0 | @0", want="REFUSED reason=SHAPES")
        # No uses of #0 at all. The new name has the successful firing's
        # level, not the level on the unsuccessful attempt with the same id.
        h.fire(0, fresh=1, levels=f" flevels={actual}")
        h.fire(0, "EQ @0 | @0")
        h.fire(0, "TELL ?0 | @0", want=CONFLICT if actual>1 else "ADMITTED")
        hs.append(h)
    return hs


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tcalc-reference", type=Path, required=True)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--rust-he", type=Path)
    parser.add_argument("--swi-petta", type=Path)
    parser.add_argument("--work-dir", type=Path)
    args = parser.parse_args()
    words = list(permutations("abc"))
    require(sum(w.index("a") < w.index("c") for w in words)==3, "unexpected dependency orders")
    ref = args.tcalc_reference.resolve(strict=True)
    for name, hs in [("captures and later bindings",[capture_order(w) for w in words]),
                     ("original guard cuts",cut_histories()),("unrooted rigid names",supply_histories())]:
        print(name)
        run_backends(ref, hs)
    if args.cetta or args.rust_he or args.swi_petta:
        guest_fixture(args, "equation-export-consumer.metta", ("yes","yes","yes","no","no","no","yes"))
        guest_fixture(args, "equation-live-export.metta", ("yes","no","no","no","yes"))


if __name__ == "__main__":
    main()

