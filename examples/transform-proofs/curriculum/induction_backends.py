from sources import COURSE, DK, run, holmake


def readback(work, goal, certificate, negative):
    if certificate != ("induct", "n", "refl", ("cong", "s", "ih")):
        raise ValueError(f"unexpected induction witness: {certificate}")
    for turn, (target, ok) in enumerate([(goal, True), (negative, False)]):
        folder = work / f"ind{turn}"
        folder.mkdir()
        _, lhs, rhs = target

        def term(t, hol):
            if t == "n":
                return "n"
            if t == "zero":
                return "0" if hol else "z"
            if t[0] == "s":
                return f"({'SUC' if hol else 's'} {term(t[1], hol)})"
            if t[0] == "+":
                return (
                    f"({term(t[1], hol)} + {term(t[2], hol)})"
                    if hol
                    else f"(plus {term(t[1], hol)} {term(t[2], hol)})"
                )
            raise ValueError(t)

        # Reuse the actual declarations of the Dedukti LF exercise: NatRec is
        # its installed recursor, and J supplies congruence in Id.
        library = (COURSE / "DeduktiLambdapi/10_kernel_curriculum_lf_positive.dk").read_text()
        p = folder / "returned.dk"
        p.write_text(
            library
            + f"""
def sucCong : a:nat -> b:nat -> Id u_nat a b -> Id u_nat (s a) (s b) :=
 a:nat => b:nat => h:Id u_nat a b =>
 J u_nat a (v:nat => e:Id u_nat a v => u_id u_nat (s a) (s v)) (refl u_nat (s a)) b h.
def returned : n:nat -> Id u_nat {term(lhs, False)} {term(rhs, False)} :=
 NatRec (n:nat => u_id u_nat {term(lhs, False)} {term(rhs, False)}) (refl u_nat z)
 (k:nat => ih:Id u_nat (plus k z) k => sucCong (plus k z) k ih).
"""
        )
        run([DK, "check", p], folder, expect=ok, errors=("type", "error", "convertible"))
        script = folder / "InductReturnScript.sml"
        script.write_text(f"""open HolKernel Parse boolLib bossLib arithmeticTheory;
val _ = new_theory "InductReturn";
Theorem returned:
 !n:num. {term(lhs, True)} = {term(rhs, True)}
Proof
 Induct THENL [REWRITE_TAC [ADD_CLAUSES], POP_ASSUM (fn ih =>
   CONV_TAC (LAND_CONV (REWRITE_CONV [ADD])) THEN ACCEPT_TAC (AP_TERM “SUC” ih))]
QED
val _ = export_theory();
""")
        holmake(
            [script],
            folder / "hol",
            expect=ok,
            errors=("tactic", "proof", "unsolved", "ACCEPT_TAC", "exception"),
        )
