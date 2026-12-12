from lesson import HERE, native, roots, source_forms, display
from structural_source import replay


def check(path, work):
    fs = source_forms(path)
    ctx = {f[1]: f[2] for f in fs if f[0] == "given"}
    decls = [f for f in fs if f[0] == "given"]
    reports = []
    for _, n, g, method in [f for f in fs if f[0] == "prove" and f[2][0] == "="]:
        theory = [HERE / "structural.tcalc"]

        def attempt(goal, spelling):
            f, steps = native([*decls, ("prove", n, goal, spelling)], work, theory, True)
            return roots(f), steps, f

        result, steps, facts = attempt(g, method)
        if n not in result or result[n][0] != g:
            raise ValueError(f"{n}: missing the submitted goal")
        cert = result[n][1]
        comparison = ""
        if method != "compute":
            alternative = "compute" if method == "refl" else cert
            explicit, other, _ = attempt(g, alternative)
            if result != explicit:
                raise ValueError("explicit and short proof disagree")
            comparison = f", written {len(display(alternative))} chars/{other} firings"
        replay(work, g, cert, ctx)
        # Keep the proof of the correct statement and change the requested right endpoint.
        if n == "right-zero":
            wrong = ("=", g[1], "zero")  # base succeeds but step becomes false
        elif n == "append-nil":
            wrong = ("=", g[1], "nil")
        elif n == "double-not":
            wrong = ("=", g[1], ("not", "b"))
        elif n == "length-append":
            wrong = ("=", g[1], ("len", "xs"))
        elif n in ("two-plus-two", "double-two"):
            wrong = ("=", g[1], ("s", g[2]))
        else:
            raise ValueError(f"no refusal control for {n}")
        rejected, _, _ = attempt(wrong, method)
        if n in rejected:
            raise ValueError("accepted wrong equation")
        replay(work, wrong, cert, ctx, False)
        if n == "right-zero":
            from induction_backends import readback

            readback(work, g, cert, wrong)
        if n == "length-append":
            from sources import COURSE, LEAN_ROOT, run, holmake

            for file in ("Coq/ICL08_lists.v", "ProgramVerification/Lean/01_verified_programs.lean"):
                src = (COURSE / file).read_text()
                if file.endswith(".v"):
                    p = work / "Rung.v"
                    p.write_text(src + "\nDefinition compared := length_app'.\n")
                    run(["rocq", "c", p], work)
                else:
                    p = work / "Rung.lean"
                    p.write_text(src)
                    run(["lean", p], LEAN_ROOT)
            for rhs, ok in [("LENGTH xs + LENGTH ys", True), ("LENGTH xs", False)]:
                p = work / "LengthReturnScript.sml"
                p.write_text(f"""open HolKernel Parse boolLib bossLib arithmeticTheory listTheory;
val _=new_theory "LengthReturn";
Theorem ret:
 !xs ys:'a list. LENGTH (xs ++ ys) = {rhs}
Proof
 Induct >> simp[]
QED
val _=export_theory();
""")
                holmake([p], work / str(ok), expect=ok, errors=("proof", "tactic", "unsolved"))
        reports.append(
            f"{n}: {display(cert)}; author {len(display(method))} chars/{steps} firings{comparison}"
        )
    return reports
