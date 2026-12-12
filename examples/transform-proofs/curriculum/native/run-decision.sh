#!/bin/sh
# Usage: sh run-decision.sh RULEC OUTPUT
set -eu
test "$#" -eq 2
here=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
sh "$here/build-proof.sh" "$1" "$2" decision
out=$(CDPATH= cd -- "$2" && pwd)
cd "$here/.."
python3 - "$out" <<'PY'
from pathlib import Path
import subprocess
import sys

from lesson import display, source_forms
from sources import COURSE, LEAN_ROOT, holmake, run


work = Path(sys.argv[1])
forms = source_forms(Path("16-decision.tcalc"))
atoms = [p for p in forms if p[0] == "prop"]
claim, = (p for p in forms if p[0] == "show")
symbols = {name: index for index, (_, name) in enumerate(atoms)}


def execute(filename, statements, verdict, *grants):
    source = work / filename
    source.write_text("\n".join(display(p) for p in statements) + "\n")
    receipt = work / (filename + ".receipts")
    with receipt.open("w") as stream:
        subprocess.run([work / "decision", source, verdict, *grants], stdout=stream, check=True)
    return source_forms(receipt)


def formula_text(formula):
    match formula:
        case "bottom":
            return "Bot"
        case ("implies", left, right):
            return f"(Imp {formula_text(left)} {formula_text(right)})"
        case str(name):
            return f"(Var {symbols[name]})"
    raise ValueError(f"Unknown ICL15 formula {formula!r}")


def proof_text(names, tree, equalities=()):
    match names, tree:
        case "nil", "leaf":
            rewrite = "" if not equalities else "rewrite " + ", ".join(f"?{a}" for a in equalities) + ". "
            return f"cbn [eval]. {rewrite}reflexivity."
        case ("cell", atom, rest), ("branch", split, false, true) if split == atom:
            equation = f"observed_{symbols[atom]}"
            solved = (*equalities, equation)
            high = proof_text(rest, true, solved)
            low = proof_text(rest, false, solved)
            return f"destruct (v {symbols[atom]}) eqn:{equation}. {{ {high} }} {{ {low} }}"
    raise ValueError(f"Wrong coverage shape: {names!r}, {tree!r}")


receipt, = execute("peirce.tcalc", [*atoms, claim], "accepted")
match receipt:
    case ("proved", "peirce", ("certified", ("valid", formula), ("table", names, tree))):
        assert claim[2] == ("valid", formula)
    case _:
        raise ValueError(f"Unexpected receipt: {receipt!r}")
assert not execute("invalid.tcalc", [*atoms, ("show", "invalid", ("valid", "P"), "decide")], "refused")
assert not execute("undeclared.tcalc", [atoms[0], claim], "refused")

rocq = work / "DecisionReceipt.v"
source = (COURSE / "Coq/ICL15_tableau_decision.v").read_text()
rocq.write_text(source + f"""
Lemma returned_valid : forall v, eval v {formula_text(formula)} = true.
Proof. intro v. {proof_text(names, tree)} Qed.
Definition returned := (proj2 (decide_valid_correct _)) returned_valid.
""")
run(["rocq", "c", rocq], work)
print(display(receipt))
print("16 Peirce certificate checked on both Transform paths and in Rocq.")


def object_formula(formula, env):
    match formula:
        case "bottom":
            return "Bot"
        case ("not", atom):
            return f"(Neg {object_formula(atom, env)})"
        case ("implies", left, right):
            return f"(Imp {object_formula(left, env)} {object_formula(right, env)})"
        case ("and", left, right):
            return f"(And {object_formula(left, env)} {object_formula(right, env)})"
        case str(name):
            return env[name]
    raise ValueError(f"Unknown source formula {formula!r}")


def membership(index):
    prefix = ""
    while isinstance(index, tuple) and len(index) == 2 and index[0] == "there":
        prefix += "right. "
        index = index[1]
    assert index == "here"
    return "simpl. " + prefix + "left. reflexivity."


def sequent_proof(proof):
    match proof:
        case ("s_ax", index):
            return "apply s_ax. " + membership(index)
        case ("s_impR", body):
            return "apply s_impR. " + sequent_proof(body)
        case ("s_andL", index, body):
            return f"eapply s_andL. {{ {membership(index)} }} {{ {sequent_proof(body)} }}"
        case ("s_andR", left, right):
            return f"apply s_andR. {{ {sequent_proof(left)} }} {{ {sequent_proof(right)} }}"
    raise ValueError(f"Unknown sequent witness {proof!r}")


forms = source_forms(Path("12-tableau.tcalc"))
branch_receipt, = execute("tableau.tcalc", forms, "accepted")
match branch_receipt:
    case ("proved", "closed", ("certified", ("unsat", formula), ("closed", branch, atom, positive, negative))):
        assert ("show", "closed", ("unsat", formula), ("split", atom)) in forms
    case _:
        raise ValueError(f"Unexpected tableau receipt: {branch_receipt!r}")
assert not execute("open-branch.tcalc", [
    ("prop", "P"), ("show", "open", ("unsat", ("and", "P", "P")), ("split", "P"))
], "refused")
env = {atom: "(FVar n)"}
members = []
while branch != "nil":
    _, head, branch = branch
    members.append(object_formula(head, env))
assert members == ["(FVar n)", "(Neg (FVar n))"]
tableau = work / "TableauReceipt.v"
tableau.write_text((COURSE / "Coq/ICL11_tableau.v").read_text() + f"""
Lemma returned_branch : forall n, closed [{'; '.join(members)}].
Proof. intro n. exists (FVar n). split. {{ {membership(positive)} }} {{ {membership(negative)} }} Qed.
Lemma returned : forall n v, eval v {object_formula(formula, env)} = false.
Proof.
  intros n v. destruct (eval v {object_formula(formula, env)}) eqn:holds.
  - exfalso. apply (closed_unsat _ (returned_branch n) v).
    apply andb_true_iff in holds as [a b].
    intros f member. simpl in member. destruct member as [<- | [<- | []]]; assumption.
  - reflexivity.
Qed.
""")
run(["rocq", "c", tableau], work)

forms = source_forms(Path("13-gentzen.tcalc"))
sequent_receipt, = execute("gentzen.tcalc", forms, "accepted")
match sequent_receipt:
    case ("proved", "swap", ("certified", ("sequent", "nil", goal), witness)):
        assert any(p[:3] == ("show", "swap", ("sequent", "nil", goal)) for p in forms)
    case _:
        raise ValueError(f"Unexpected sequent receipt: {sequent_receipt!r}")
_, _, _, written_proof = next(p for p in forms if p[0] == "show")
invalid = ("show", "swap", ("sequent", "nil", ("implies", ("and", "P", "P"), ("and", "Q", "P"))), written_proof)
assert not execute("missing-antecedent.tcalc", [*(p for p in forms if p[0] == "prop"), invalid], "refused")
gentzen = work / "GentzenReceipt.v"
gentzen.write_text((COURSE / "Coq/ICL12_gentzen.v").read_text() + f"""
Lemma returned : forall P Q, seq nil {object_formula(goal, {"P": "P", "Q": "Q"})}.
Proof. intros P Q. {sequent_proof(witness)} Qed.
""")
run(["rocq", "c", gentzen], work)
print(display(branch_receipt))
print(display(sequent_receipt))
print("12 and 13 checked their ordered proof witnesses on both paths and in Rocq.")

forms = source_forms(Path("34-classical-logic.tcalc"))
classical, = execute("classical.tcalc", forms, "accepted", "excluded-middle")
match classical:
    case ("proved", "excluded-middle", ("certified", ("or", p, ("not", q)), ("classical", index))):
        assert p == q == index == "P"
    case _:
        raise ValueError(f"Unexpected classical receipt: {classical!r}")
assert not execute("without-classical.tcalc", forms, "refused")
assert not execute("wrong-classical.tcalc", [
    ("prop", p), ("show", "excluded-middle", ("or", p, p), "classical")
], "refused", "excluded-middle")

lean = work / "ClassicalReceipt.lean"
lean.write_text((COURSE / "Lean/15_impredicative_axioms.lean").read_text()
                + f"\nexample ({p} : Prop) : {p} ∨ ¬{p} := Classical.em {index}\n")
run(["lean", lean], LEAN_ROOT)
hol = work / "ClassicalReceiptScript.sml"
hol.write_text(f'''
open HolKernel Parse boolLib bossLib;
val _ = new_theory "ClassicalReceipt";
val returned = prove(“{p} \\/ ~{p}”, ACCEPT_TAC (SPEC “{index}:bool” EXCLUDED_MIDDLE));
val _ = save_thm("returned", returned);
val _ = export_theory();
''')
holmake([hol], work / "classical-hol")
print("34 used the declared law and rechecked its citation in Lean and HOL4.")
PY
