"""Run native proofs against the teaching sources, chapter by chapter."""

import re

from lesson import HERE, source_forms
from equational_chapter import load
from rocq_chapter import Chapter, Equations
from logical_chapter import logical_readback, transport_readback, even_readback
from definition_chapter import PROGRAMS, rocq_definition
from sources import COURSE
from chapter_decisions import finite_readback, structural_decider, combine, pointwise_readback
from chapter_packages import packages
from family_chapter import families


def rocq(n, work):
    (path,) = (COURSE / "Coq").glob(f"ICL{n}_*.v")
    ch = Chapter(path.relative_to(COURSE))
    for name in re.findall(r"^(?:Fixpoint|Definition) ([\w']+)", ch.clean, re.M):
        if name in PROGRAMS:
            rocq_definition(ch, PROGRAMS[name], work)
    forms = source_forms(HERE / "chapters" / f"icl{n}.tcalc")
    eqs = [f for f in forms if f[0] == "prove"]
    algebra = load(eqs, work) if eqs else None
    reader = Equations(ch, n == "01")
    fs = [f for f in forms if f[0] == "theorem"]
    if fs:
        families(ch, fs, n, work)
    packages(ch, forms, work)
    for f in forms:
        if f[0] in (
            "theorem",
            "package",
            "project",
            "dependent-data",
            "view-decision",
            "record-projection",
        ):
            continue
        if f[0] == "pointwise":
            pointwise_readback(ch, f, work)
            continue
        if f[0] == "decider":
            structural_decider(ch, f, work)
            continue
        if f[0] == "decision-combine":
            combine(ch, f, work)
            continue
        if f[0] == "finite":
            finite_readback(ch, f, work)
        elif f[0] == "beta":
            from logical_chapter import RULES
            from lesson import native

            _, name, g = f
            from binder_admission import admit

            admit([("prove", name, g, "beta")], work, RULES)
            facts, _ = native([("prove", name, g, "beta")], work, RULES)
            if ("shown", name, g) not in facts:
                raise ValueError("beta receipt missing")
            l, r = g[1:]
            fn, arg = l[1:]
            if fn[0] != "fn":
                raise ValueError(fn)
            ch.add(name, f"(fun {fn[1]} : nat => {fn[2]}) {arg} = {r}", "reflexivity.")
        elif f[0] == "prove":
            if n == "06" and f[1] == "nat_eqb_22":
                ch.helpers += "Lemma nat_eqb_ss n m : nat_eqb (S n) (S m) = nat_eqb n m. Proof. unfold nat_eqb, nat_eq_dec; simpl. destruct (native_nat_eq_dec n m); reflexivity. Qed.\n"
            reader.add(f, algebra.trees[f[1]])
        elif f[0] == "logic":
            logical_readback(ch, f, work)
        elif f[0] == "transport":
            transport_readback(ch, f, work)
        elif f[0] == "even":
            even_readback(ch, f, work, *({"02": ("even_O", "even_SS"), "07": ("ev0", "evSS")}[n]))
        else:
            raise ValueError(f[0])
    ch.verify(work)
    return ch.names
