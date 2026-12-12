"""Check receipt identity, isolated interactive contexts, and typed library grants."""

import shutil
from pathlib import Path
from tempfile import TemporaryDirectory
from common import HERE, LEAN_ROOT, WORKSPACE
from sources import DK, run
from live_tools import RocqSession
from receiver_session import LeanSession
from replay_receipt import interface, same_article
from material_receiver import prepare as material_library


def rejected(action, needle):
    try:
        action()
    except ValueError as exc:
        if needle.lower() not in str(exc).lower():
            raise
    else:
        raise AssertionError("incorrect proof passed: " + needle)


def sessions(work):
    directory = work / "sessions"
    directory.mkdir()
    source = directory / "Returned.v"
    rocq = RocqSession(directory)
    try:
        source.write_text("Definition premise : nat := 7.")
        rocq.load(source)
        source.write_text(
            "Lemma privateCourseLemma : premise = 7. Proof. reflexivity. Qed."
        )
        rocq.check(source)
        source.write_text(
            "Definition privateCourseToken := 4. Lemma wrong : premise = 8. Proof. reflexivity. Qed."
        )
        rejected(lambda: rocq.check(source), "unify")
        source.write_text(
            "Fail Check privateCourseLemma. Fail Check privateCourseToken. Check premise."
        )
        rocq.check(source)
    finally:
        rocq.close()
    source = directory / "Candidate.lean"
    lean = LeanSession(directory)
    try:
        source.write_text("def premise : Nat := 7\n")
        lean.request("context", "checked", source)
        source.write_text("theorem result : premise = 7 := rfl\n#print axioms result\n")
        assert "does not depend on any axioms" in lean.request(
            "check", "checked", source
        )
        source.write_text("def escaped := 4\ntheorem wrong : premise = 8 := rfl\n")
        rejected(lambda: lean.request("check", "checked", source), "type mismatch")
        for spelling in ("escaped", "result"):
            source.write_text("#check " + spelling + "\n")
            rejected(
                lambda: lean.request("check", "checked", source), "unknown identifier"
            )
    finally:
        lean.close()

    from receiver_session import check_lean, check_rocq
    from live_tools import tool_session

    with tool_session(directory):
        check_rocq(
            "From Stdlib Require Import Arith.",
            ["Variable subject : nat."],
            ["Lemma subject_refl : subject = subject. Proof. reflexivity. Qed."],
            directory,
        )
        check_lean(
            "import Std\nnamespace Received\n",
            ["variable (subject : Nat)"],
            ["theorem subject_refl : subject = subject := rfl"],
            directory,
        )


def receipt(work):
    prefix = "p : hol.term hol.bool.\n"
    statement = "hol.proof (hol.eq hol.bool p p)"
    proof = "hol.REFL hol.bool p"
    text = prefix + f"thm thm_1 : {statement} := {proof}.\n"
    other = prefix + f"thm thm_1 : {statement} := hol.SYM hol.bool p p ({proof}).\n"
    for name, value in (("Original", text), ("Different", other)):
        (work / (name + ".dk")).write_text(value)
    shutil.copyfile(WORKSPACE / "repos/Holide/dedukti/hol.dk", work / "hol.dk")
    run([DK, "check", "-e", "hol.dk", "Original.dk", "Different.dk"], work)
    data = interface(text, "thm_1", {"thm_1"})
    same_article(data, text, text, "thm_1")
    rejected(lambda: same_article(data, text, other, "thm_1"), "different proof")


def grants(work):
    env = material_library(work)
    code = "import MaterialSets\nopen Material\n"
    check = work / "Changed.lean"
    check.write_text(
        code
        + "example (a b x : U) (h : mem x a) : mem x (union a b) := memUnionLeft a b x h\n"
    )
    run(["lean", check], LEAN_ROOT, env=env)
    check.write_text(
        code
        + "example (a b x : U) (h : mem x a) : mem x (union a b) := memUnionRight a b x h\n"
    )
    rejected(lambda: run(["lean", check], LEAN_ROOT, env=env), "type mismatch")
    from cubical_material import prepare as cubical_library

    args = cubical_library(work)
    agda = work / "Changed.agda"
    header = "{-# OPTIONS --safe --cubical --guardedness #-}\nmodule Changed where\nopen import MaterialHierarchy\n"
    claim = "test : (a : U) (f : U → U) (x : U) → mem x a → mem (f x) (replace a f)\n"
    agda.write_text(header + claim + "test = memImage\n")
    run([*args, "-i", work, agda], work)
    agda.write_text(
        header
        + claim.replace("mem (f x) (replace a f)", "mem x (replace a f)")
        + "test = memImage\n"
    )
    rejected(lambda: run([*args, "-i", work, agda], work), "!=")
    theory = (HERE / "compression/ChurchNat.v").read_text()
    source = work / "ChurchCheck.v"
    source.write_text(
        theory + "\nPrint Assumptions nat_induction.\n"
        "Fail Definition wrong (A : Type) (z : A) (s : A -> A) : natural A z s z := two_natural A z s.\n"
    )
    assert "Closed under the global context" in run(["rocq", "c", source], work)
    source.write_text(
        "Definition directed (a b : bool) := a = false /\\ b = true.\n"
        "Example opened_membership_can_fail : ~ ((fun _ _ : bool => False) false true) := fun h => h.\n"
        "Example opened_symmetry_can_fail : ~ (directed false true -> directed true false).\n"
        "Proof. intro f. destruct (f (conj eq_refl eq_refl)) as [bad _]. discriminate bad. Qed.\n"
    )
    run(["rocq", "c", source], work)


def check(work):
    directory = work / "qualification-controls"
    directory.mkdir()
    sessions(directory)
    receipt(directory)
    grants(directory)
    print(
        "Both independent derivations checked; the changed source witness, leaked declarations, wrong set port and wrong Church numeral were refused."
    )


if __name__ == "__main__":
    with TemporaryDirectory() as work:
        check(Path(work))
