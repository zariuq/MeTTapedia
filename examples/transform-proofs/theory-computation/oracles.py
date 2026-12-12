"""Read elaborated objects from fresh invocations of each source prover."""

import os
from pathlib import Path
import shutil
import subprocess
from native import HERE, PROJECT, choose, forms


def capture(work, scale=False):
    executables = {
        "agda": choose("agda", PROJECT.parent / "repos/agda-2.8.0.2/bin/agda"),
        "rocq": choose("rocq", "rocq"),
        "lean": choose("lean", "lean"),
    }
    serial = 0

    def check(lang, filename, *, changes=(), contents=None, flags=(), rejects=()):
        nonlocal serial
        serial += 1
        fresh = work / f"source-{serial}"
        fresh.mkdir()
        # Agda records module flags in its interfaces. Never import an
        # interface checked under a different K setting in a comparison.
        if filename in ("KCases.agda", "LibraryJ.agda"):
            shutil.copy(HERE / "source/KBase.agda", fresh)
        p = fresh / filename
        text = contents if contents is not None else (HERE / "source" / filename).read_text()
        for old, new in changes:
            if text.count(old) != 1:
                raise ValueError(f"ambiguous substitution in {filename}: {old}")
            text = text.replace(old, new)
        p.write_text(text)
        command = [executables[lang]]
        if lang == "agda":
            command += ["--no-libraries", "-i", str(fresh), "-v", "transform.proof:1", *flags]
        if filename == "LibraryJ.agda":
            lib = Path(
                os.environ.get("AGDA_STDLIB", PROJECT.parent / "repos/agda-stdlib-2.4/src")
            ).resolve()
            command += ["-i", str(lib)]
        if lang == "rocq":
            command += ["c"]
        cwd = PROJECT / "lean/mettapedia" if lang == "lean" else fresh
        proc = subprocess.run([*command, str(p)], cwd=cwd, capture_output=True, text=True)
        message = proc.stdout + proc.stderr
        if rejects:
            if proc.returncode == 0 or not all(s in message for s in rejects):
                raise ValueError(f"expected source refusal in {filename}: {message}")
            return {}
        if proc.returncode:
            raise ValueError(message)
        wires = {}
        for line in message.splitlines():
            if line.startswith("SOURCE "):
                _, label, wire = line.split(maxsplit=2)
                if label in wires:
                    raise ValueError("duplicate source root")
                wires[label] = forms(wire)
        return wires

    lean = check("lean", "Profiles.lean")
    rocq = check("rocq", "Self.v")
    check("rocq", "ProofCase.v", rejects=("p = p", "p = q"))
    data = "theorem differentData (A : Type) (a b : A) : a = b := Eq.refl a\n"
    check("lean", "Data.lean", contents=data, rejects=("a = a", "a = b"))
    check(
        "rocq",
        "Data.v",
        contents="Definition differentData (A : Type) (a b : A) : a = b := @eq_refl A a.\n",
        rejects=("a = a", "a = b"),
    )
    # Even a supplied proof of the proposition does not extend definitional equality.
    assumption = "Definition byHyp (P : Prop) (p q : P) (h : p = q) : p = q := h.\n"
    check("rocq", "GivenProof.v", contents=assumption)
    check(
        "rocq",
        "GivenProof.v",
        contents=assumption.replace(":= h.", ":= @eq_refl P p."),
        rejects=("p = p", "p = q"),
    )

    agda = check("agda", "KCases.agda")
    forced = check("agda", "KCases.agda", changes=[("OPTIONS --safe", "OPTIONS --safe --with-K")])
    if agda != forced:
        raise ValueError("default Agda and --with-K produced different clauses")
    no_k = check("agda", "KBase.agda", flags=("--without-K",))
    check(
        "agda",
        "KCases.agda",
        flags=("--without-K",),
        rejects=("Cannot eliminate reflexive equation", "K has"),
    )
    supplied = """{-# OPTIONS --safe --without-K #-}
module Supplied where
open import Agda.Builtin.Equality
caseWith : {A : Set} (x : A) (F : x ≡ x → Set) →
           (F refl → (p : x ≡ x) → F p) → F refl → (p : x ≡ x) → F p
caseWith x F k b p = k b p
"""
    check("agda", "Supplied.agda", contents=supplied)
    check(
        "agda",
        "Supplied.agda",
        contents=supplied.replace("b p = k b p", "b refl = b"),
        rejects=("Cannot eliminate reflexive equation", "K has"),
    )
    check(
        "agda",
        "Neutral.agda",
        contents="""{-# OPTIONS --safe #-}
module Neutral where
open import Agda.Builtin.Equality
bad : {A : Set} (x : A) (p : x ≡ x) → p ≡ refl
bad x p = refl
""",
        rejects=("p != refl", "expression refl"),
    )

    no_k.update(check("agda", "LibraryJ.agda", flags=("--without-K",)))
    cases = {}
    for lang, ext, old, new, why in [
        ("lean", "lean", "flipN 5 false = true", "flipN 5 false = false", ("false", "rfl")),
        (
            "rocq",
            "v",
            "flipN 5 false = true",
            "flipN 5 false = false",
            ("flipN 5 false = false", "expected"),
        ),
        (
            "agda",
            "agda",
            "flipN 5 false ≡ true",
            "flipN 5 false ≡ false",
            ("false", "expression refl"),
        ),
    ]:
        cases[lang, 5] = check(lang, "Flip." + ext)["odd"]
        check(lang, "Flip." + ext, changes=[(old, new)], rejects=why)
        if scale:
            for n in (0, 16):
                correct = old.replace("5", str(n)).replace("true", "false")
                cases[lang, n] = check(lang, "Flip." + ext, changes=[(old, correct)])["odd"]
    return lean, rocq, agda, no_k, cases
