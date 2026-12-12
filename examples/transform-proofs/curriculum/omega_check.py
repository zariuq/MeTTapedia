from lesson import HERE, source_forms, native, roots, display
from sources import COURSE, MEG, run


def check(path, work):
    fs = source_forms(path)
    forms = [f for f in fs if f[0] == "given"]
    _, name, goal, proof = next(f for f in fs if f[0] == "prove" and f[2][0] == "all-natural")
    licenses = ["nat_0", "nat_ordsucc", "nat_ind"]
    libs = [HERE / "structural.tcalc", HERE / "omega.tcalc"]

    def trial(p, ls):
        f, k = native(
            [*forms, ("prove", name, goal, p), *(("licensed", x) for x in ls)], work, libs, True
        )
        return roots(f), k

    good, k = trial(proof, licenses)
    _, cert = good[name]
    assert cert[0] == "induct"
    written, j = trial(cert, licenses)
    assert good == written
    for omit in licenses:
        assert name not in trial(proof, [x for x in licenses if x != omit])[0]
    bad = ("induct", cert[1], "nat_0", cert[3])
    assert name not in trial(bad, licenses)[0]

    def obj(t):
        if t == "zero":
            return "0"
        if t == "n":
            return "n"
        if t[0] == "rigid":
            return "m"
        if t[0] == "s":
            return f"(ordsucc {obj(t[1])})"
        raise ValueError(t)

    def pf(p):
        if p == "ih":
            return "IH"
        if p == "nat_0":
            return p
        if p[0] == "nat_ordsucc":
            return f"(nat_ordsucc {obj(p[1])} {pf(p[2])})"
        raise ValueError(p)

    t = obj(goal[2][1])
    pre = (COURSE / "Megalodon/07_separation_replacement.mg.pre").read_text().strip()
    for c, ok in [(cert, True), (bad, False)]:
        path = work / "Ordinary.mg"
        path.write_text(f"""Theorem returned : forall n:set, nat_p n -> nat_p {t}.
claim Base : nat_p (ordsucc 0).
{{ exact {pf(c[2])}. }}
claim Step : forall m:set, nat_p m -> nat_p (ordsucc m) -> nat_p (ordsucc (ordsucc m)).
{{ let m. assume Hm: nat_p m. assume IH: nat_p (ordsucc m). exact {pf(c[3])}. }}
exact (nat_ind (fun n:set => nat_p {t}) Base Step).
Qed.
""")
        run(
            [MEG, "-I", MEG.parents[1] / "examples/egal" / pre, path],
            work,
            expect=ok,
            errors=("expected", "claim", "type"),
        )
    return [
        f"{name}: {display(cert)}; {len(display(proof))}/{len(display(cert))} chars, {k}/{j} firings; stock Egal"
    ]
