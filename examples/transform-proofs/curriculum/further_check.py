from lesson import HERE, source_forms, native, roots, display
from sources import WORKSPACE, COURSE, LEAN_ROOT, MM0, MEG, run, holmake


def shared_readback(data, result, work, header=None):
    spec = COURSE / "MM0/EqualitySharing.mm0"
    binary = work / "ret.mmb"
    src = work / "ret.mmu"
    original = source_forms(spec.with_suffix(".mmu"))
    equations = {**{k: g for k, (g, _) in result.items()},
                 **{x[1]: x[2] for x in data if x[0] == "premise"}}

    def obj(x):
        return (x,) if x == "point" else x

    def proof(c):
        if c[0] == "refl":
            return ("eq_refl", (obj(c[1]),))
        _, a, b = c
        _, left, middle = equations[a]
        _, middle2, right = equations[b]
        if middle != middle2:
            raise ValueError("the MM0 references have different middle terms")
        return ("eq_trans", (obj(left), obj(middle), obj(right)), a, b)

    forms = list(header or [])
    for decl in original:
        if header is not None and decl[0] != "theorem":
            continue
        if decl[0] == "theorem":
            name = decl[1]
            returned = proof(result[name][1])
            if name == "twice":
                returned = (":let", "same", proof(result["same"][1]), returned)
            decl = (*decl[:-1], returned)
        forms.append(decl)
    src.write_text("\n".join(display(t) for t in forms) + "\n")
    run([MM0 / "mm0-rs/target/release/mm0-rs", "compile", "-s", src, binary], work)
    check = work / "mm0-c"
    run(["cc", "-O2", MM0 / "mm0-c/main.c", "-o", check], work)
    run([check, binary], work, data=spec.read_bytes())
    assert binary.read_bytes() == spec.with_suffix(".mmb").read_bytes()
    return spec, binary, check


def check(path, work, header=None):
    n = int(path.name[:2])
    data = source_forms(path)
    if n == 36:
        from check import native_run, render, rich_check
        from proof_source import read_source
        from micromath import Receiver

        s = read_source(path.read_text())
        f, k, _ = native_run(
            s, WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta", work, measure=True
        )
        mm = Receiver(s, f, WORKSPACE / "repos/Micromath", work)
        root = mm.proof("involution")
        out, fn, x, y = mm.read(root)
        assert fn == mm.symbol("f") and (x, y) == (0, 1)
        for lang in ("lean", "rocq", "agda"):
            rich_check(render(s, lang), work, WORKSPACE, lang)
        bad = read_source(
            path.read_text().replace("(= (twice x y) (f x y))", "(= (twice x y) (f y x))")
        )
        f, _, _ = native_run(bad, WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta", work)
        assert not any(t[0] == "proved" for t in f)
        return [
            f"involution: 4 proof characters, {k} firings; stock Micromath used {len(mm.instructions)} slots"
        ]
    if n == 35:
        good, k = native(data, work, [HERE / "more-rules.tcalc"], True)
        result = roots(good)
        wanted = {name: (g, p) for tag, name, g, p in (x for x in data if x[0] == "prove")}
        assert result["twice"] == wanted["twice"] and result["compose"] == wanted["compose"]
        spec, binary, check = shared_readback(data, result, work, header)
        for name, wrong in [("twice", ("trans", "same", "missing")), ("compose", ("trans", "bc", "ab"))]:
            altered = [(*t[:3], wrong) if t[:2] == ("prove", name) else t for t in data]
            neg, _ = native(altered, work, [HERE / "more-rules.tcalc"])
            assert name not in roots(neg)
        import sys

        sys.path.insert(0, str(COURSE / "MM0"))
        from check_upstream_mmb import corrupt_reference

        corrupt = work / "bad.mmb"
        corrupt.write_bytes(corrupt_reference(binary.read_bytes())[0])
        run([check, corrupt], work, expect=False, errors=("bad ref step",), data=spec.read_bytes())
        return [
            f"twice and compose: {k} firings; both MM0 proof bodies regenerated; exact original MMB bytes"
        ]
    *ctx, (_, id, g, w) = data
    license = "choice" if n == 33 else "excluded-middle"

    def trial(goal, p, allow=True):
        f, k = native(
            [*ctx, ("show", id, goal, p), *([("licensed", license)] if allow else [])],
            work,
            [HERE / "more-rules.tcalc"],
            True,
        )
        return roots(f), k

    good, k = trial(g, w)
    _, cert = good[id]
    assert trial(g, cert)[0] == good and id not in trial(g, w, False)[0]
    wrong = ("P", "x") if n == 33 else ("or", "P", "P")
    assert id not in trial(wrong, w)[0]
    if n == 33:
        _, pred, x, h = cert
        for ok, claim in [(True, f"{pred} (@y. {pred} y)"), (False, f"~{pred} (@y. {pred} y)")]:
            script = work / "ChoiceReturnScript.sml"
            script.write_text(f"""open HolKernel Parse boolLib bossLib;
val _=new_theory "ChoiceReturn";
Theorem ret : !(P:'a->bool) x. P x ==> {claim}
Proof
 metis_tac[SELECT_AX]
QED
val _=export_theory();""")
            holmake([script], work / str(ok), expect=ok, errors=("tactic", "proof", "unsolved"))
        pre = COURSE / "Megalodon/06_pairing_singletons.mg.pre"
        for conclusion, ok in [("P (Eps_i P)", True), ("P x -> False", False)]:
            p = work / "choice.mg"
            p.write_text(
                f"Theorem ret : forall P:set->prop, forall x:set, P x -> {conclusion}.\nlet P x. assume h: P x. exact (Eps_i_ax P x h). Qed.\n"
            )
            run(
                [MEG, "-I", MEG.parents[1] / "examples/egal" / pre.read_text().strip(), p],
                work,
                expect=ok,
                errors=("expected", "type", "claim"),
            )
    else:
        _, p = cert
        for val, ok in [(True, True), (False, False)]:
            s = work / "ClassicalReturnScript.sml"
            concl = "P \\/ ~P" if val else "P \\/ P"
            s.write_text(f"""open HolKernel Parse boolLib bossLib;
val _=new_theory "ClassicalReturn";
val t=prove(“{concl}”, ACCEPT_TAC (SPEC “{p}:bool” EXCLUDED_MIDDLE));
val _=save_thm("returned",t);
val _=export_theory();""")
            holmake([s], work / str(ok), expect=ok, errors=("proof", "tactic", "ACCEPT_TAC"))
            target = "P ∨ ¬P" if val else "P ∨ P"
            s = work / "ClassicalReturn.lean"
            s.write_text(f"example (P:Prop) : {target} := Classical.em P\n")
            run(["lean", s], LEAN_ROOT, expect=ok, errors=("expected", "type"))
    return [
        f"{id}: {display(cert)}, {len(display(w))}/{len(display(cert))} chars, {k} firing(s); missing {license} refused"
    ]
