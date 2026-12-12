"""Interpret an emitted reflexivity witness in the curriculum's actual receivers."""

import os
from pathlib import Path
from types import SimpleNamespace
from sources import WORKSPACE, COURSE, LEAN_ROOT, MM0, MEG, DK, AGDA, run, holmake
from micromath import Receiver


def check_receivers(work, declarations, goal, witness, negative):
    variables = [x for _, x, _ in declarations]
    if (
        not variables
        or set(variables) != {"x", "y"}
        or witness[0] != "refl"
        or witness[1] not in variables
    ):
        raise ValueError(
            "this source interface expects x,y in a common carrier and a reflexivity witness"
        )
    v = witness[1]
    stock = Path(os.environ.get("MICROMATH_ROOT", WORKSPACE / "repos/Micromath"))
    mm = Receiver(SimpleNamespace(opaque=variables), [], stock, work)
    slot = mm.issue("refl", mm.symbol(v))
    for target, ok in [(goal, True), (negative, False)]:
        _, a, b = target
        if not {a, b} <= set(variables):
            raise ValueError("unknown requested endpoint")
        if (mm.read(slot) == (mm.symbol(a), mm.symbol(b), 0, 1)) != ok:
            raise ValueError("bad Micromath root")
    print(
        "  Micromath: stock projection signature; issued slot matches only the requested positive equation"
    )
    mmcheck = work / "mm0-c"
    run(["cc", "-O2", MM0 / "mm0-c/main.c", "-o", mmcheck], work)
    mega_pre = (COURSE / "Megalodon/02_tactics.mg").read_text().split("Theorem ", 1)[0]
    for target, ok in [(goal, True), (negative, False)]:
        _, a, b = target
        sub = work / ("positive" if ok else "negative")
        sub.mkdir()

        def checked(label, filename, source, cmd, cwd, errs):
            p = sub / filename
            p.write_text(source)
            run([*cmd, p], cwd, expect=ok, errors=errs)
            if not ok:
                print(f"  {label}: accepted original, refused changed endpoint")

        checked(
            "Lean",
            "Return.lean",
            f"example {{A : Type}} (x y : A) : {a} = {b} := Eq.refl {v}\n",
            ["lean"],
            LEAN_ROOT,
            ("expected", "type mismatch"),
        )
        checked(
            "Rocq",
            "Return.v",
            f"Definition ret (A:Type) (x y:A) : {a} = {b} := @eq_refl A {v}.\n",
            ["rocq", "c"],
            sub,
            ("expected", "has type"),
        )
        checked(
            "Agda",
            "Return.agda",
            f"""{{-# OPTIONS --safe --without-K #-}}
module Return where
open import Agda.Builtin.Equality
ret : {{A : Set}} (x y : A) → {a} ≡ {b}
ret x y = refl {{x = {v}}}
""",
            [AGDA, "--no-libraries", "-i", sub],
            sub,
            ("UnequalTerms", "!="),
        )
        # The native theorem is parametric; select the same HOL num and HOTG prop
        # instances as HOL06.refl_ex and Megalodon 02.test_reflexivity.
        script = sub / "ReturnScript.sml"
        script.write_text(f"""open HolKernel Parse boolLib bossLib;
val _ = new_theory "Return";
val result = prove (“({a}:num) = {b}”, ACCEPT_TAC (REFL “{v}:num”));
val _ = save_thm ("returned",result);
val _ = export_theory();
""")
        holmake([script], sub / "hol", expect=ok, errors=("ACCEPT_TAC", "TAC_PROOF", "unsolved"))
        if not ok:
            print("  HOL4: accepted original, refused changed endpoint")
        mg = (
            mega_pre
            + f"Theorem cite : forall z:prop, z = z.\nlet z.\nreflexivity.\nQed.\nTheorem returned : forall x y:prop, {a} = {b}.\nlet x y.\nexact (cite {v}).\nQed.\n"
        )
        checked("Megalodon", "return.mg", mg, [MEG], sub, ("expected to prove", "does not match"))
        dk = f"obj : Type.\neq : obj -> obj -> Type.\nrefl : z:obj -> eq z z.\ndef ret : x:obj -> y:obj -> eq {a} {b} := x:obj => y:obj => refl {v}.\n"
        checked("Dedukti", "return.dk", dk, [DK, "check"], sub, ("error", "type", "convertible"))
        # Reuse the exact interface from MM0/EqualitySharing; the proof witness
        # supplies eq_refl only. mm0-c independently reads the requested spec.
        spec = (COURSE / "MM0/EqualitySharing.mm0").read_text().split("theorem ", 1)[0]
        mmu = (COURSE / "MM0/EqualitySharing.mmu").read_text().split("(theorem ", 1)[0]
        compiled = sub / "returned.mmb"
        src = sub / "returned.mmu"
        # Compile the actual proof against its inferred statement first. Comparing
        # the externally requested .mm0 file must catch the wrong right endpoint.
        src.write_text(
            mmu + f"(theorem ret ((x obj ()) (y obj ())) () (eq {v} {v}) () (eq_refl ({v})))\n"
        )
        run([MM0 / "mm0-rs/target/release/mm0-rs", "compile", "-s", src, compiled], sub)
        run(
            [mmcheck, compiled],
            sub,
            data=(spec + f"theorem ret (x y: obj): $ {a} = {b} $;\n").encode(),
            expect=ok,
            errors=("mismatch", "unify", "different", "error", "expected"),
        )
        if not ok:
            print("  MM0: original checked by mm0-c; changed external statement refused")
