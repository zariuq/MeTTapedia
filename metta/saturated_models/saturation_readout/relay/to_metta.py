"""Write a TPTP program and an automaton certificate as Relay data (untrusted conversion; the receiver checks
the converted certificate itself, and test_observer_relay.py compares its verdicts with regular.py).

  python3 -I -B to_metta.py PROGRAM.p --name NAME [--certificate CERT.json --cert-name NAME]

A name is written as it is. Refused is what would arrive as something else: a clause that is not definite, a name in
quotes or with $, a word that the engine evaluates, two states that would get one name.
"""
import argparse, json, re, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
from tptp import read_problem
from regular import Outside, Program, parse_term

# the plain words of the engine's symbol table, and two of its library: in front of arguments they can be evaluated,
# and then the data change; (quote t) arrives as t, and (let a a b) as b
EVALUATED = frozenset("""and assert assertAlphaEqual assertAlphaEqualMsg assertAlphaEqualToResult assertAlphaEqualToResultMsg
assertEqual assertEqualMsg assertEqualToResult assertEqualToResultMsg assertIncludes atom_chars atom_concat auto capture
case chain collapse collect copy_term decons empty eval evalc exp fold function hyperpose id if implies include interpreter
last let lex match max member metta min mork msort native noeval nop not once or order parse quote reduce reify repr return
reverse sealed select sha256 shortlex size sort superpose switch term_hash transaction unify unquote with_mutex xor""".split())


def symbol(name):
    if not re.fullmatch(r"[a-z][A-Za-z0-9_]*", name) or name in EVALUATED:
        raise Outside(f"the name {name} would not arrive in Relay as it is")
    return name


def variable(x):
    """Only the first letter changes, so XA and Xa stay two variables."""
    return x[0].lower() + x[1:]


def term(t):
    if isinstance(t, str):
        return f"(Var {variable(t)})"
    return symbol(t[0]) if len(t) == 1 else f"({symbol(t[0])} {' '.join(term(a) for a in t[1:])})"


def atom(a):
    return symbol(a[0]) if len(a) == 1 else f"({symbol(a[0])} {' '.join(term(x) for x in a[1:])})"


def program(path):
    out, clauses = [], read_problem(path)
    if not clauses:
        raise Outside("no input clause was read")
    Program(clauses)  # refuses equality, a second positive literal, and a name that is used in two ways
    for name, role, clause, origin in clauses:
        if not re.fullmatch(r"[a-z0-9][A-Za-z0-9_]*", name):
            raise Outside(f"the clause name {name} would not arrive in Relay as it is")
        heads = [a for pos, a in clause if pos]
        body = [a for pos, a in clause if not pos]
        head = atom(heads[0]) if heads else "None"
        out.append(f"(Clause {name} {head} ({' '.join(atom(b) for b in body)}))")
    return f"({' '.join(out)})"


def certificate(data):
    used = {*data["states"], *data["reps"], *(x for _, args, r in data["delta"] for x in [*args, r]),
            *(x for ts in data["accept"].values() for t in ts for x in t)}
    if len({q(s) for s in used}) < len(used):
        raise Outside("two states would get one name")
    delta = " ".join(f"(({symbol(f)} {' '.join(q(x) for x in args)}) {q(r)})" if args else f"(({symbol(f)}) {q(r)})"
                     for f, args, r in data["delta"])
    accept = " ".join(f"({symbol(p)} ({' '.join(q(x) for x in t)}))" for p, ts in data["accept"].items() for t in ts)
    reps = " ".join(f"({q(s)} {term(parse_term(t))})" for s, t in data["reps"].items())
    if data.get("upper"):
        return f"(Automaton ({delta}) ({accept}) ({reps}) ({' '.join(map(symbol, data['upper']))}))"
    return f"(Automaton ({delta}) ({accept}) ({reps}))"


def q(name):
    """A state name as a symbol: braces and commas are not part of MeTTa symbols."""
    return "S_" + "".join(c if c.isalnum() else "_" for c in name)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("program", type=Path)
    ap.add_argument("--name", required=True)
    ap.add_argument("--certificate", type=Path)
    ap.add_argument("--cert-name")
    a = ap.parse_args()
    print(f"(= ({a.name}) {program(a.program)})")
    if a.certificate:
        print(f"(= ({a.cert_name}) {certificate(json.loads(a.certificate.read_text()))})")


if __name__ == "__main__":
    main()
