#!/bin/sh
# Usage: sh run-structural-induction.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" structural-induction
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess
import sys
import tempfile

from lesson import HERE, display, source_forms
from feature_check import readback_focus, readback_option, readback_recursion
from sources import COURSE, LEAN_ROOT, run
from structural_source import replay


def decode(proof):
    if proof == ("ih", "first"):
        return "ih"
    if isinstance(proof, str):
        return proof
    return tuple(map(decode, proof))


out = Path(sys.argv[1])
session = Path(tempfile.mkdtemp(prefix="readback-", dir=out))
for rung in ("09", "10", "17", "19", "21", "37"):
    source, = HERE.glob(f"{rung}-*.tcalc")
    authored = source_forms(source)
    _, name, goal, method = next(f for f in authored if f[0] == "prove")
    context = {f[1]: f[2] for f in authored if f[0] == "given"}
    folder = session / rung
    folder.mkdir()
    if rung == "10":
        # The structural proof and the separate unifier exercise share a lesson.
        authored = [f for f in authored if f[0] != "unify"]
        source = folder / "induction.tcalc"
        source.write_text("\n".join(map(display, authored)) + "\n")
    witness = out / f"{rung}.tcalc"
    with witness.open("w") as stream:
        subprocess.run([out / "structural-induction", source, "accepted"], stdout=stream, check=True)
    if rung == "10":
        match source_forms(witness):
            case [("proved", published, ("certified",
                   ("forall", "Term", ("lam", ("=", ("ap-id", "^0"), "^0"))),
                   ("induction", ("case", "var", var,
                    ("case", "const", const, ("case", "node", node, "end"))))))]:
                assert published == name and var == const == "refl"
            case malformed:
                raise ValueError(f"Unexpected term induction receipt {malformed!r}")
        assert goal == ("=", ("ap-id", method[1]), method[1])
        names = {("ih", "first"): "IHl", ("ih", ("next", "first")): "IHr"}
        tag, constructor, left, right = node
        assert (tag, constructor) == ("cong2", "node")
        body = f"f_equal2 Node {names[left]} {names[right]}"
        prefix = (
            "term_ind (fun t => ap idsub t = t) (fun _ => eq_refl) (fun _ => eq_refl) "
        )
        rocq = folder / "TermInduction.v"
        rocq.write_text(
            (COURSE / "Coq/ICL09_unification.v").read_text()
            + f"\nDefinition returned : forall t, ap idsub t = t :=\n"
            + f"  {prefix}(fun l IHl r IHr => {body}).\n"
            + f"Fail Definition wrong : forall t, ap idsub t = t :=\n"
            + f"  {prefix}(fun l IHl r IHr => f_equal2 Node {names[left]} {names[left]}).\n"
        )
        run(["rocq", "c", rocq], folder)
        wrong = ("=", goal[1], ("node", goal[2], goal[2]))
    elif rung == "17":
        match source_forms(witness):
            case [("proved", published, ("certified", _, ("compute", value)))]:
                assert published == name and value == goal[2]
            case malformed:
                raise ValueError(f"Unexpected computation receipt {malformed!r}")
        readback_recursion(folder, value)
        wrong = ("=", goal[1], ("s", "m"))
    elif rung == "19":
        match source_forms(witness):
            case [("proved", published, ("certified", ("forall", "Option", _),
                   ("induction", ("case", "none", none, ("case", "some", some, "end")))))]:
                assert published == name
            case malformed:
                raise ValueError(f"Unexpected case receipt {malformed!r}")
        readback_option(folder, (none, some))
        wrong = ("=", goal[1], "none")
    elif rung == "21":
        match source_forms(witness):
            case [("proved", published, ("certified", _, ("congruence", "succ", "0", ("citation", cite))))]:
                assert published == name
                proof = ("cong", "s", cite)
            case malformed:
                raise ValueError(f"Unexpected rewrite receipt {malformed!r}")
        readback_focus(folder, proof)
        wrong = ("=", goal[1], goal[1])
    else:
        match source_forms(witness):
            case [("proved", published, ("certified", ("forall", "List", _), ("induction", branches)))]:
                assert published == name
            case malformed:
                raise ValueError(f"Unexpected induction receipt {malformed!r}")
        match branches:
            case ("case", "nil", base, ("case", "cons", successor, "end")):
                pass
            case _:
                raise ValueError(f"Unexpected induction cases {branches!r}")
        proof = ("induct", method[1], decode(base), decode(successor))
        replay(folder, goal, proof, context)
        wrong = ("=", goal[1], "nil" if rung == "09" else ("len", "xs"))

    altered = [f for f in authored if f[0] != "prove"] + [("prove", name, wrong, method)]
    negative = folder / "wrong.tcalc"
    negative.write_text("\n".join(map(display, altered)) + "\n")
    subprocess.run([out / "structural-induction", negative, "refused"], check=True)
    if rung in ("09", "37"):
        replay(folder, wrong, proof, context, False)
    print(f"{rung} checked from its constructor signature, with matching compiled and reference witnesses.")

# Use the admitted theorem through a field of a constructor. Its instance
# is checked at the argument's sort even though the call has a target.
source = (HERE / "09-lists.tcalc").read_text()
claim = "(prove append-length (= (len (append nil nil)) (len nil))"
good = session / "instance.tcalc"
good.write_text(source + claim + " (rewrite (instance append-nil (cell nil nil))))\n")
receipt = subprocess.check_output([out / "structural-induction", good, "accepted"], text=True)
receipt_file = session / "instance-receipt.tcalc"
receipt_file.write_text(receipt)
assert source_forms(receipt_file)[-1][-1][-1] == (
    "congruence", "len", "0", ("theorem-use", "append-nil", ("cell", "nil", "nil"))
)
bad = session / "wrong-instance.tcalc"
bad.write_text(source + claim + " (rewrite (instance append-nil (cell zero nil))))\n")
subprocess.run([out / "structural-induction", bad, "refused"], check=True)
lean = session / "Instance.lean"
lean.write_text(
    "theorem ret : List.length (([] : List Nat) ++ []) = List.length ([] : List Nat) :=\n"
    "  congrArg List.length (List.append_nil ([] : List Nat))\n"
)
run(["lean", lean], LEAN_ROOT)
coq = session / "Instance.v"
coq.write_text(
    "From Coq Require Import Lists.List.\n"
    "Definition ret : length (nil ++ nil : list nat) = length (nil : list nat) :=\n"
    "  f_equal (@length nat) (app_nil_r (nil : list nat)).\n"
)
run(["rocq", "c", coq], session)
print("A previously admitted universal equation rewrites one field at a checked argument.")
PY
