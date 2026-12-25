"""Check an automaton certificate for a definite program and read its least model.

  python3 -I -B regular.py PROGRAM.p CERT.json [--query ATOM ...]

The program is a TPTP CNF file of definite clauses (one positive literal each) without equality, possibly
with clauses without a positive literal (goals), which are checked separately. A certificate gives

  states        names of the states
  delta         [symbol, [states of the arguments], state], for every symbol and every tuple of
                represented states (no hidden partial functions)
  accept        {predicate: [tuples of states]}; a nullary predicate accepts [] or nothing
  reps          {state: closed term}: a representative for each represented state
  rank          {predicate: number}
  depth         unfolding depth of the justification
  upper         predicates read by descent instead of by the automaton

What is checked (the conditions of RegularLayer.lean, extended by the descent layer):

  reps          each representative runs to its state; the represented states are closed under delta
  closure       every clause with a lower conclusion, for every assignment of represented states to its
                variables: accepted conditions give an accepted conclusion
  justification every accepted tuple of represented states, for every combination of depth-d unfoldings of
                its components: some clause with a linear conclusion fits, with conditions that are
                accepted and either of lower rank or of equal rank and smaller for every value of the
                variables; variables not in the conclusion only in conditions of lower rank, with a
                represented state chosen for them
  descent       every clause with an upper conclusion: upper conditions have no variables outside the
                conclusion and are smaller (lower rank, or equal rank with fewer symbols and no variable
                more often); lower conditions may have more variables
  goals         every clause without a positive literal: no represented assignment makes its conditions
                true, else the clauses are inconsistent; goals on upper predicates are outside this check

The least model is then: a lower atom holds iff its tuple of states is accepted; an upper atom holds iff a
clause instance with true conditions concludes it, found by recursion on (rank, size). Evaluation always
ends. The first failing obligation is reported.
"""
import argparse, itertools, json, sys
from functools import lru_cache
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from tptp import ParseError, Reader, read_problem, show, tokens, uses


class Invalid(Exception):
    """The certificate fails an obligation; the message names the first one."""


class Outside(Exception):
    """The program is outside the supported fragment; the message names the violated hypothesis."""


class Inconsistent(Exception):
    """A goal clause fails in the least model, hence in every model: the clauses have no model."""


def is_var(t):
    return isinstance(t, str)


def term_vars(t, acc=None):
    acc = [] if acc is None else acc
    if is_var(t):
        acc.append(t)
    else:
        for a in t[1:]:
            term_vars(a, acc)
    return acc


def whole(text, read, what):
    """The text read as one term or literal. A text with anything else in it is refused, not cut."""
    try:
        r = Reader(tokens(text))
        got = read(r)
    except ParseError:
        got = None
    if got is None or r.peek()[0] is not None:
        raise Invalid(f"{text!r} is not {what}")
    return got


def parse_term(text):
    return whole(text, Reader.term, "a term")


def parse_literal(text):
    positive, atom = whole(text, Reader.literal, "a literal")
    if atom[0] == "=":
        raise Invalid(f"{text!r} is an equation; the automaton layer has no equality")
    try:
        uses([[(positive, atom)]])  # $true is not a predicate that happens to have no facts
    except ParseError as e:
        raise Invalid(str(e)) from None
    return positive, atom


def parse_atom(text):
    positive, atom = parse_literal(text)
    if not positive:
        raise Invalid(f"{text!r} is not an atom; ask for the atom without the negation")
    return atom


class Program:
    def __init__(self, clauses):
        try:
            uses([clause for _, _, clause, _ in clauses])
        except ParseError as e:
            raise Outside(str(e)) from None
        self.rules, self.goals = [], []
        for name, role, clause, origin in clauses:
            heads = [a for pos, a in clause if pos]
            body = [a for pos, a in clause if not pos]
            for a in heads + body:
                if a[0] == "=":
                    raise Outside(f"{name}: equality is outside the automaton layer")
            if len(heads) > 1:
                raise Outside(f"{name}: more than one positive literal")
            (self.rules if heads else self.goals).append((name, heads[0] if heads else None, body))
        self.preds, self.funs = {}, {}
        for name, head, body in self.rules + self.goals:
            for a in ([head] if head else []) + body:
                self.preds[a[0]] = len(a) - 1
                for t in a[1:]:
                    self.collect(t)
        if not any(n == 0 for n in self.funs.values()):
            self.funs["$c0"] = 0

    def collect(self, t):
        if not is_var(t):
            self.funs[t[0]] = len(t) - 1
            for a in t[1:]:
                self.collect(a)

    def check_query(self, atom):
        """Only closed atoms of this signature have a model reading."""
        if self.preds.get(atom[0]) != len(atom) - 1:
            raise Invalid(f"unknown predicate or wrong arity: {show(atom)}")
        todo = list(atom[1:])
        while todo:
            t = todo.pop()
            if is_var(t):
                raise Invalid("a model query must be ground")
            if self.funs.get(t[0]) != len(t) - 1:
                raise Invalid(f"unknown function or wrong arity: {show(t)}")
            todo.extend(t[1:])


class Certificate:
    def __init__(self, data, program):
        self.p = program
        self.states = list(data["states"])
        self.delta = {}
        for f, args, q in data["delta"]:
            if (f, tuple(args)) in self.delta:
                raise Invalid(f"duplicate transition for {f}{args}")
            self.delta[(f, tuple(args))] = q
        self.accept = {p: {tuple(t) for t in ts} for p, ts in data.get("accept", {}).items()}
        self.reps = {q: parse_term(t) for q, t in data.get("reps", {}).items()}
        self.rank = dict(data.get("rank", {}))
        self.depth = int(data.get("depth", 1))
        self.upper = set(data.get("upper", []))
        for p in program.preds:
            self.rank.setdefault(p, 0)

    # -- running the automaton
    def run(self, t):
        if is_var(t):
            raise Invalid("a variable has no state")
        key = (t[0], tuple(self.run(a) for a in t[1:]))
        if key not in self.delta:
            raise Invalid(f"no transition for {key[0]}{list(key[1])}")
        return self.delta[key]

    def run_open(self, t, rho):
        if is_var(t):
            return rho[t]
        key = (t[0], tuple(self.run_open(a, rho) for a in t[1:]))
        if key not in self.delta:
            raise Invalid(f"no transition for {key[0]}{list(key[1])}")
        return self.delta[key]

    def accepts(self, atom, rho):
        return tuple(self.run_open(a, rho) for a in atom[1:]) in self.accept.get(atom[0], set())

    # -- obligations
    def check_names(self):
        if any(type(r) is not int for r in self.rank.values()):
            raise Invalid("a rank that is not an integer")
        known = set(self.states)
        for (f, args), q in self.delta.items():
            if f not in self.p.funs or len(args) != self.p.funs[f] or not set(args) | {q} <= known:
                raise Invalid(f"a transition {f}{list(args)} -> {q} with an unknown symbol, arity or state")
        for pred, tuples in self.accept.items():
            if pred not in self.p.preds:
                raise Invalid(f"acceptance for {pred}, which is not a predicate of the program")
            for t in tuples:
                if len(t) != self.p.preds[pred] or not set(t) <= known:
                    raise Invalid(f"an accepted tuple {list(t)} for {pred} of the wrong arity or with an unknown state")

    def check_reps(self):
        for q, t in self.reps.items():
            if q not in self.states:
                raise Invalid(f"representative for an unknown state {q}")
            if self.run(t) != q:
                raise Invalid(f"the representative {show(t)} runs to {self.run(t)}, not {q}")
        rep = set(self.reps)
        for f, n in self.p.funs.items():
            for args in itertools.product(sorted(rep), repeat=n):
                q = self.delta.get((f, args))
                if q is None:
                    raise Invalid(f"no transition for {f}{list(args)}: the operation is partial")
                if q not in rep:
                    raise Invalid(f"{f}{list(args)} runs to {q}, which has no representative")

    def assignments(self, names):
        rep = sorted(self.reps)
        for values in itertools.product(rep, repeat=len(names)):
            yield dict(zip(names, values))

    def check_closure(self):
        for name, head, body in self.p.rules:
            if head[0] in self.upper:
                continue
            for b in body:
                if b[0] in self.upper:
                    raise Outside(f"{name}: a lower conclusion depends on the upper predicate {b[0]}")
            names = sorted(set(term_vars(("c", *head[1:], *[x for b in body for x in b[1:]]))))
            for rho in self.assignments(names):
                if all(self.accepts(b, rho) for b in body) and not self.accepts(head, rho):
                    raise Invalid(f"closure: clause {name} with {rho}")

    def unfoldings(self, q, d):
        """Trees of transitions of depth d below q; a leaf is ('?', q)."""
        if d == 0:
            return [("?", q)]
        out = []
        rep = sorted(self.reps)
        for f, n in sorted(self.p.funs.items()):
            for args in itertools.product(rep, repeat=n):
                if self.delta.get((f, args)) == q:
                    for kids in itertools.product(*[self.unfoldings(a, d - 1) for a in args]):
                        out.append((f, *kids))
        return out

    def fit(self, pattern, tree, binding):
        """Match a linear pattern against an unfolding: variables get subtrees."""
        if is_var(pattern):
            if pattern in binding:
                return None  # a repeated variable cannot be matched against states
            binding[pattern] = tree
            return binding
        if tree[0] == "?" or tree[0] != pattern[0] or len(tree) != len(pattern):
            return None
        for p, t in zip(pattern[1:], tree[1:]):
            if self.fit(p, t, binding) is None:
                return None
        return binding

    def tree_state(self, tree):
        if tree[0] == "?":
            return tree[1]
        return self.delta[(tree[0], tuple(self.tree_state(k) for k in tree[1:]))]

    @staticmethod
    def symbols(t):
        return 0 if is_var(t) else 1 + sum(Certificate.symbols(a) for a in t[1:])

    def smaller(self, b, head):
        """b is smaller than head for every value of the variables."""
        if self.rank[b[0]] < self.rank[head[0]]:
            return True
        if self.rank[b[0]] > self.rank[head[0]]:
            return False
        vb, vh = term_vars(("b", *b[1:])), term_vars(("h", *head[1:]))
        if any(vb.count(x) > vh.count(x) for x in set(vb)):
            return False
        return sum(map(self.symbols, b[1:])) < sum(map(self.symbols, head[1:]))

    def justified(self, p, trees):
        for name, head, body in self.p.rules:
            if head[0] != p:
                continue
            binding = {}
            if any(self.fit(a, t, binding) is None for a, t in zip(head[1:], trees)):
                continue
            rho = {x: self.tree_state(t) for x, t in binding.items()}
            extra = sorted({x for b in body for x in term_vars(("b", *b[1:]))} - set(rho))
            if any(x in term_vars(("b", *b[1:])) for x in extra for b in body if self.rank[b[0]] >= self.rank[p]):
                continue
            if not all(self.smaller(b, head) for b in body):
                continue
            for more in self.assignments(extra):
                full = {**rho, **more}
                if all(self.accepts(b, full) for b in body):
                    return name
        return None

    def check_justification(self):
        rep = set(self.reps)
        for p, tuples in self.accept.items():
            if p in self.upper:
                continue
            for qs in sorted(tuples):
                if not all(q in rep for q in qs):
                    continue
                for trees in itertools.product(*[self.unfoldings(q, self.depth) for q in qs]):
                    if self.justified(p, trees) is None:
                        raise Invalid(f"justification: {p}{list(qs)} at the unfolding {trees}")

    def check_descent(self):
        for name, head, body in self.p.rules:
            if head[0] not in self.upper:
                continue
            hv = set(term_vars(("h", *head[1:])))
            for b in body:
                if b[0] in self.upper:
                    if not set(term_vars(("b", *b[1:]))) <= hv:
                        raise Outside(f"{name}: an upper condition has a variable outside the conclusion")
                    if not self.smaller(b, head):
                        raise Outside(f"{name}: the upper condition {b[0]} is not smaller")

    def check_goals(self):
        for name, head, body in self.p.goals:
            if any(b[0] in self.upper for b in body):
                raise Outside(f"{name}: a goal on an upper predicate")
            names = sorted(set(x for b in body for x in term_vars(("b", *b[1:]))))
            for rho in self.assignments(names):
                if all(self.accepts(b, rho) for b in body):
                    raise Inconsistent(f"goal {name} fails in the least model with {rho}")

    def check(self):
        self.check_names()
        self.check_reps()
        self.check_closure()
        self.check_justification()
        self.check_descent()
        self.check_goals()
        return True

    # -- evaluation in the least model
    def holds(self, atom):
        self.p.check_query(atom)
        if atom[0] not in self.upper:
            return tuple(self.run(a) for a in atom[1:]) in self.accept.get(atom[0], set())
        return self._upper(atom)

    @lru_cache(maxsize=None)
    def _upper(self, atom):
        for name, head, body in self.p.rules:
            if head[0] != atom[0]:
                continue
            s = match_args(head[1:], atom[1:])
            if s is None:
                continue
            extra = sorted({x for b in body for x in term_vars(("b", *b[1:]))} - set(s))
            upper_ok = all(self.holds(subst(b, s)) for b in body if b[0] in self.upper)
            if not upper_ok:
                continue
            lower = [b for b in body if b[0] not in self.upper]
            rho0 = {x: self.run(v) for x, v in s.items()}
            if any(all(self.accepts(b, {**rho0, **more}) for b in lower) for more in self.assignments(extra)):
                return True
        return False


def subst(t, s):
    if is_var(t):
        return s[t]
    return (t[0], *(subst(a, s) for a in t[1:]))


def match_args(patterns, terms):
    if len(patterns) != len(terms):
        return None
    s = {}
    todo = list(zip(patterns, terms))
    while todo:
        p, t = todo.pop()
        if is_var(p):
            if s.setdefault(p, t) != t:
                return None
        elif is_var(t) or p[0] != t[0] or len(p) != len(t):
            return None
        else:
            todo.extend(zip(p[1:], t[1:]))
    return s


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("program", type=Path)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--query", nargs="*", default=[])
    a = ap.parse_args()
    try:
        given = read_problem(a.program)
        if not given:
            raise Outside("no input clause was read")
        prog = Program(given)
        cert = Certificate(json.loads(a.certificate.read_text()), prog)
        cert.check()
        queries = {q: cert.holds(parse_atom(q)) for q in a.query}
    except (Invalid, Outside, Inconsistent) as e:
        print(json.dumps({"result": type(e).__name__.lower(), "first failing obligation": str(e)}))
        sys.exit(1)
    out = {"result": "least model", "states": len(cert.states), "depth": cert.depth}
    if a.query:
        out["queries"] = queries
    print(json.dumps(out))


if __name__ == "__main__":
    main()
