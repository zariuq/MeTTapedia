"""Read the actual lesson-16 case tree into the original ICL15 Boolean semantics."""

import shutil
from sources import COURSE, run


def check(formula, atoms, tree, work):
    index = {p: i for i, p in enumerate(atoms)}

    def imp(l, r):
        return f"(Imp {l} {r})"

    def neg(x):
        return imp(x, "Bot")

    def conj(x, y):
        return neg(imp(x, neg(y)))

    def form(t):
        if t == "hol-true":
            return imp("Bot", "Bot")
        if t == "hol-false":
            return "Bot"
        if isinstance(t, str):
            return f"(Var {index[t]})"
        h, *ts = t
        vs = [form(x) for x in ts]
        if h == "not":
            return neg(vs[0])
        x, y = vs
        if h == "and":
            return conj(x, y)
        if h == "or":
            return imp(neg(x), y)
        if h == "iff":
            return conj(imp(x, y), imp(y, x))
        if h == "implies":
            return imp(x, y)
        raise ValueError(f"unknown HOL Boolean connective {h}")

    def proof(t):
        if t == "leaf":
            return "reflexivity"
        tag, p, no, yes = t
        if tag != "cases":
            raise ValueError("unrecognized lesson-16 certificate")
        return f"destruct (v {index[p]}); [ {proof(yes)} | {proof(no)} ]"

    from live_tools import active, shared_tool

    if active() is None:
        lib = work.parent / "decision-library"
        lib.mkdir(exist_ok=True)
        prepare_library(lib)
        resident = None
    else:
        lib, resident = shared_tool("decision-library", prepare)
    text = f"""From Curriculum Require Import DecisionLibrary.
Definition received_formula : form := {form(formula)}.
Definition by_decision : forall v, eval v received_formula = true :=
  (proj1 (decide_valid_correct received_formula)) eq_refl.
Lemma by_returned_tree : forall v, eval v received_formula = true.
Proof. intro v; cbn [received_formula eval]; {proof(tree)}. Qed.
Print Assumptions by_returned_tree.
Print Assumptions by_decision.
"""
    p = work / "Valuation.v"
    p.write_text(text)
    result = (
        resident.check(p)
        if resident
        else run(["rocq", "c", "-Q", lib, "Curriculum", p.name], work)
    )
    if result.count("Closed under the global context") != 2:
        raise ValueError("unexpected assumption in Boolean readback")


def prepare_library(lib):
    source = lib / "DecisionLibrary.v"
    if not (lib / "DecisionLibrary.vo").exists():
        shutil.copyfile(COURSE / "Coq/ICL15_tableau_decision.v", source)
        run(["rocq", "c", "-Q", lib, "Curriculum", source.name], lib)


def prepare(root):
    from live_tools import RocqSession, active

    lib = root / "decision-library"
    lib.mkdir(exist_ok=True)
    prepare_library(lib)
    s = RocqSession(lib, ["-Q", lib, "Curriculum"])
    active()[2].callback(s.close)
    s.sentence("From Curriculum Require Import DecisionLibrary.")
    return lib, s
