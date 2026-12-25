"""Controls for negsel.py and eqlogic.py, without a prover.

  python3 -I -B test_negsel.py        (also under -O)

Each control states what must happen. A checker that accepts everything fails the false clauses; one that
rejects everything fails the true ones.
"""
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from eqlogic import KBO, LPO, TRS, Open, solve, unify_all
from negsel import Model, Outside, convergent_system, read_model, supported, symbols_of, units
from tptp import read_output, read_text

FAILS = []


def expect(name, got, want):
    if got != want:
        FAILS.append(f"{name}: got {got!r}, want {want!r}")
        print("FAIL", name, got, want)
    else:
        print("ok  ", name)


def clauses(text):
    return [st[3] for st in read_text(text) if st[0] == "cnf"]


CAT = """
cnf(a1,axiom, codomain(domain(X)) = domain(X) ).
cnf(a2,axiom, domain(codomain(X)) = codomain(X) ).
cnf(a3,axiom, compose(domain(X),X) = X ).
cnf(a4,axiom, compose(X,codomain(X)) = X ).
cnf(a5,axiom, ( codomain(X) != domain(Y) | domain(compose(X,Y)) = domain(X) ) ).
cnf(a6,axiom, ( codomain(X) != domain(Y) | codomain(compose(X,Y)) = codomain(Y) ) ).
"""
UNITS = """
cnf(u1,plain, compose(X1,codomain(X1))=X1).
cnf(u2,plain, compose(domain(X1),X1)=X1).
cnf(u3,plain, domain(codomain(X1))=codomain(X1)).
cnf(u4,plain, codomain(domain(X1))=domain(X1)).
cnf(u5,plain, domain(domain(X1))=domain(X1)).
cnf(u6,plain, codomain(codomain(X1))=codomain(X1)).
cnf(u7,plain, compose(codomain(X1),codomain(X1))=codomain(X1)).
cnf(u8,plain, compose(domain(X1),domain(X1))=domain(X1)).
"""


def model_of(unit_text, problem_text, constants=("c",)):
    final = [(st[1], st[2], st[3]) for st in read_text(unit_text) if st[0] == "cnf"]
    eqs, facts = units(final)
    order, rules, log = convergent_system(eqs, symbols_of([[(True, ("=", s, t))] for s, t in eqs]) or {"_": 0})
    sig = symbols_of(clauses(problem_text) + [c for _, _, c in final])
    for c in constants:
        sig.setdefault(c, 0)
    return Model(order, rules, log, facts, sig)


def verdicts(model, text):
    return [model.check_clause(c)["result"] for c in clauses(text)]


def main():
    m = model_of(UNITS, CAT)
    expect("category axioms hold", verdicts(m, CAT), ["holds"] * 6)
    expect("commutativity is false", verdicts(m, "cnf(x,axiom, compose(X,Y) = compose(Y,X))."), ["false"])
    expect("wrong conclusion of a condition", verdicts(m, "cnf(x,axiom, ( codomain(X) != domain(Y) | domain(compose(X,Y)) = codomain(X) ))."), ["false"])
    expect("negative clause with a solution", verdicts(m, "cnf(x,axiom, codomain(X) != domain(Y))."), ["false"])
    expect("negative clause with a solution through the rules", verdicts(m, "cnf(x,axiom, domain(X) != compose(X,X))."), ["false"])
    expect("negative clause without a solution", verdicts(m, "cnf(x,axiom, c != domain(X))."), ["holds"])
    expect("a variable only in the conclusion", verdicts(m, "cnf(x,axiom, ( codomain(X) != domain(Y) | X = Z ))."), ["false"])
    # crossed goals: every order of narrowing steps first binds a variable to a value that contains a
    # variable eliminated later; such a value must not be used for pruning (X = Z = c(a) solves both)
    crossed = TRS([(("f", ("c", "U")), "U"), (("g", ("c", "U")), ("a",))])
    found = solve([(("f", "X"), ("g", "Z")), (("f", "Z"), ("g", "X"))], crossed, ["X", "Z"])
    expect("crossed goals keep their solution", any(crossed.normal(t.get("X", "X")) == ("c", ("a",)) and
           crossed.normal(t.get("Z", "Z")) == ("c", ("a",)) for t in found), True)
    k = model_of("cnf(u1,plain, f(c(U)) = U).\ncnf(u2,plain, g(c(U)) = a).", "cnf(x,axiom, pair(X,X) = pair(X,X)).", ("a",))
    expect("a clause false only at the crossed solution",
           verdicts(k, "cnf(x,axiom, pair(f(X),f(Z)) != pair(g(Z),g(X)))."), ["false"])
    # case splits must not capture a variable of the problem: with X := s(X_s_0) a problem variable called
    # X_s_0 would be identified with the new one, and the clause would seem to hold
    n = model_of("cnf(u1,plain, p(z,V)).\ncnf(u2,plain, p(s(V),V)).", "cnf(x,axiom, p(z,z)).", ("z",))
    expect("a split variable does not capture", verdicts(n, "cnf(x,axiom, p(X,X_s_0)). cnf(y,axiom, p(X,Y))."), ["false", "false"])
    expect("predicates are not terms of the model", sorted(n.sig), ["s", "z"])
    # true for every closed term over z and s, false only if p(z,z) were a term
    w = model_of("cnf(u1,plain, q(z)).\ncnf(u2,plain, q(s(V))).", "cnf(x,axiom, p(z)).", ("z",))
    expect("no counterexample outside the signature", verdicts(w, "cnf(x,axiom, q(X))."), ["holds"])
    # inputs that would be misread are refused
    def refused(text):
        try:
            supported([(st[1], st[2], st[3], "") for st in read_text(text) if st[0] == "cnf"])
            return False
        except Outside:
            return True
    # the last but one: with f(b) = a the atom f(b) would be rewritten to a, and ~f(b) would seem to hold
    expect("empty, numeric, distinct-object, defined and overloaded inputs are refused",
           [refused(t) for t in ("% empty", "cnf(a,axiom, p(3)).", 'cnf(a,axiom, p("x")).', "cnf(a,axiom, ~ $true).",
                                 "cnf(a,axiom, p(f(a),f(a,a))).", "cnf(a,axiom, f(b) = a). cnf(b,axiom, ~ f(b)).",
                                 "cnf(a,axiom, p(f(a)) | ~ p(a)).")], [True] * 6 + [False])

    # the output is not trusted: with f/2 in place of f/1 the case split would miss f(a), and p(X) would seem to hold
    def p_everywhere(output):
        given = [(st[1], st[2], st[3], "") for st in read_text("cnf(a,axiom, p(X)). cnf(b,axiom, q(f(a))).")]
        return verdicts(read_model(read_output("cnf(u,plain, p(a)). " + output), given)[0], "cnf(x,axiom, p(X)).")[0]
    expect("a symbol that the output uses in another way than the problem is another symbol",
           [p_everywhere(t) for t in ("cnf(v,plain, p(f(X,Y))).", "cnf(v,plain, p(f(X,Y))). cnf(w,plain, p(f(X))).",
                                      "cnf(v,plain, f(X)).", "cnf(v,plain, p(f(X))).")], ["false", "holds", "false", "holds"])
    q = model_of("cnf(u1,plain, p(abc)).", "cnf(x,axiom, p(abc)).")
    expect("'abc' and abc are one name", verdicts(q, "cnf(x,axiom, ~ p('abc')). cnf(y,axiom, ~ p('Abc'))."), ["false", "holds"])
    # harmless presentation changes keep the verdicts: renamed variables, reordered clauses, other names
    renamed = CAT.replace("X", "U").replace("Y", "W").replace("cnf(a", "cnf(z")
    reordered = "\n".join(reversed([l for l in renamed.splitlines() if l.strip()]))
    expect("renamed and reordered clauses", verdicts(m, reordered), ["holds"] * 6)
    # a polarity error in an axiom is noticed
    expect("a flipped polarity that stays true", verdicts(m, "cnf(x,axiom, ( codomain(X) = domain(Y) | domain(compose(X,Y)) != domain(X) ))."), ["holds"])
    expect("a polarity error", verdicts(m, "cnf(x,axiom, ( codomain(X) != domain(Y) | domain(compose(X,Y)) != domain(X) ))."), ["false"])
    # collapsing two distinct constants: a model where a = b refutes a clause that keeps them apart
    collapsed = model_of(UNITS + "\ncnf(u9,plain, b = a).", CAT, ("a", "b"))
    expect("collapsed constants", verdicts(collapsed, "cnf(x,axiom, a != b)."), ["false"])
    # removing a unit changes the model: the axiom it supported must fail
    weaker = "\n".join(l for l in UNITS.splitlines() if not l.startswith("cnf(u1"))
    m2 = model_of(weaker, CAT)
    expect("a removed unit is noticed", verdicts(m2, CAT)[3], "false")
    # injectivity and distinct constructors in the free algebra
    free = model_of("cnf(f,plain, p(a)).", "cnf(x,axiom, p(a)).")
    expect("injectivity holds", verdicts(free, "cnf(x,axiom, ( s(X) != s(Y) | X = Y ))."), ["holds"])
    expect("distinct constructors", verdicts(free, "cnf(x,axiom, s(X) != a)."), ["holds"])
    expect("a false injectivity", verdicts(free, "cnf(x,axiom, ( f(X,Y) != f(Y,X) | X = a ))."), ["false"])
    expect("a fact that is not in the model", verdicts(free, "cnf(x,axiom, p(s(a)))."), ["false"])
    expect("a fact with a variable", verdicts(free, "cnf(x,axiom, p(X))."), ["false"])
    # disjunctive conclusions
    two = model_of("cnf(f,plain, p(a)). cnf(g,plain, q(s(X))).", "cnf(x,axiom, p(a)).")
    expect("a disjunction false at one value", verdicts(two, "cnf(x,axiom, ( p(X) | q(X) ))."), ["false"])
    expect("a disjunction true at every value", verdicts(two, "cnf(x,axiom, ( p(X) | q(X) | X = s(a) | X = s(s(a)) | ~r(X) ))."), ["holds"])
    expect("a closed disjunction", verdicts(two, "cnf(x,axiom, ( p(b) | q(s(b)) ))."), ["holds"])
    expect("a tautology", verdicts(two, "cnf(x,axiom, ( ~p(X) | p(X) ))."), ["holds"])
    # facts modulo equations: product(G,X,inv(G,X),e(G)) with inv(G,inv(G,X)) = X
    grp = model_of("""cnf(f1,plain, prod(G,X,inv(G,X),e(G))).
                      cnf(f2,plain, prod(G,inv(G,X),X,e(G))).
                      cnf(r1,plain, inv(G,inv(G,X))=X).""", "cnf(x,axiom, prod(g,a,inv(g,a),e(g))).", ("a", "g"))
    expect("fact through the rule", verdicts(grp, "cnf(x,axiom, prod(G,inv(G,inv(G,X)),inv(G,X),e(G)))."), ["holds"])
    expect("condition through the rule", verdicts(grp, "cnf(x,axiom, ( ~prod(G,X,Y,Z) | Z = e(G) ))."), ["holds"])
    expect("a false conclusion from a fact", verdicts(grp, "cnf(x,axiom, ( ~prod(G,X,Y,Z) | X = Y ))."), ["false"])
    expect("closure decides a closed atom", grp.holds_ground(("prod", ("g",), ("inv", ("g",), ("inv", ("g",), ("a",))), ("inv", ("g",), ("a",)), ("e", ("g",)))), True)
    expect("closure refutes a closed atom", grp.holds_ground(("prod", ("g",), ("a",), ("a",), ("e", ("g",)))), False)
    # an unfinished search is reported, not guessed
    try:
        solve([(("f", "X"), ("a",))], TRS([(("f", ("s", "Y")), ("f", "Y"))]), ["X"], depth=3)
        expect("a search that does not end", "finished", "open")
    except Open:
        expect("a search that does not end", "open", "open")
    try:
        convergent_system([(("f", "X", "Y"), ("f", "Y", "X"))], {"f": 2})
        expect("commutativity cannot be oriented", "oriented", "outside")
    except Outside:
        expect("commutativity cannot be oriented", "outside", "outside")
    print("failures:", len(FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
