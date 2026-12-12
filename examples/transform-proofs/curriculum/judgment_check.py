"""Elaborate finite first-order constructor cases into scoped Transform proofs.

The elaborator proposes first-order index refinements. Transform checks their
equality evidence against the incoming and outgoing case environments, walks
the constructor list, and joins the premises of each proof in order.
"""
from dataclasses import dataclass
from itertools import product

from lesson import HERE, native
from judgment_sorts import check_sorts, check_tokens

LIB = HERE / "judgments"


def variable(t):
    return isinstance(t, str) and t.startswith("?")


def variables(t):
    if isinstance(t, tuple):
        return set().union(*(variables(child) for child in t))
    return {t} if variable(t) else set()


def replace(t, env):
    if isinstance(t, tuple):
        return tuple(replace(x, env) for x in t)
    if t in env:
        return replace(env[t], env)
    return t


def head(t):
    return t[0] if isinstance(t, tuple) else t


class Unsupported(ValueError):
    """An obligation the case compiler cannot justify."""


def match_pattern(pattern, term):
    env = {}
    def go(a, b):
        if variable(a):
            return env.setdefault(a, b) == b
        if isinstance(a, tuple):
            return isinstance(b, tuple) and len(a) == len(b) and all(go(x, y) for x, y in zip(a, b))
        return a == b
    return env if go(pattern, term) else None


def chain(items):
    result = "end"
    for item in reversed(items):
        result = ("more", item, result)
    return result


@dataclass
class Schema:
    args: tuple
    premises: tuple
    conclusion: tuple


@dataclass
class Branch:
    aliases: dict
    local: dict
    smaller: frozenset = frozenset()
    unequal: tuple = ()

    def instantiate(self, env):
        return Branch(
            {k: replace(v, env) for k, v in self.aliases.items()},
            {k: replace(v, env) for k, v in self.local.items()},
            self.smaller, replace(self.unequal, env),
        )


class Course:
    def __init__(self, signature):
        self.free, self.families = set(), {}
        self.schemas, self.theorems = {}, {}
        self.symbols = {}
        self.relations = {}
        self.atoms = []
        self.nodes = {}
        self.inversions = {}
        self.claims = {}
        self.expressions = {}
        self.serial = 0
        self.sorts = {}
        for atom in signature:
            op, *xs = atom
            if op == "symbol":
                self.symbols[xs[0]] = tuple(xs[1:])
            elif op == "free":
                self.free.update(xs)
            elif op == "family":
                self.families.update((x, []) for x in xs)
            elif op == "relation":
                name, fields, quantified, premises, result = xs
                self.relations[name] = (fields, quantified, premises, result)
                self.add_schema("use-" + name, Schema((), (("relation", (name, *fields)), *premises), result))
            elif op in ("ctor", "law"):
                if op == "ctor":
                    name, premises, result = xs
                    # Fields that the premises do not determine are supplied at use.
                    params = tuple(sorted(variables(result) - variables(premises)))
                    self.families[result[0]].append(name)
                else:
                    name, params, premises, result = xs
                self.add_schema(name, Schema(params, premises, result))
            else:
                raise ValueError(f"unknown signature declaration {op}")

        from judgment_refinement import install
        install(self)

    @staticmethod
    def bindings(local):
        tail = "end"
        for h, j in local.items():
            tail = ("binding", h, j, tail)
        return tail

    def fresh(self, stem):
        self.serial += 1
        return f"{stem}{self.serial}"

    def rule(self, reads, result):
        self.atoms.append(("rule", self.fresh("proof-rule"), ("read", *reads), ("make", result)))

    def add_schema(self, name, sc, licence=None):
        if name in self.schemas:
            raise ValueError(f"duplicate rule {name}")
        check_sorts([*(j for _, j in sc.premises), sc.conclusion], self.symbols)
        if set(sc.args) | variables(sc.premises) != variables((sc.args, sc.premises, sc.conclusion)) - self.bound(sc.conclusion):
            raise ValueError(f"{name}: result has a field missing from its inputs")
        self.schemas[name] = sc
        self.call_rule(name, sc, licence)

    def call_rule(self, name, sc, licence=None, major=None):
        args = {x: f"$u{i}" for i, x in enumerate(sorted(variables((sc.args, sc.premises, sc.conclusion)) - self.bound(sc.conclusion)))}
        kids = tuple(f"$k{i}" for i in range(len(sc.premises)))
        reads = [("apply-rule", "$s", "$p", name, ("args", *replace(sc.args, args)), ("kids", *kids))]
        if licence:
            reads.append(("closed", licence))
        if major is not None:
            reads.append(("recursive-child", "$s", kids[major]))
        reads.extend(("holds", "$s", k, replace(j, args)) for k, (_, j) in zip(kids, sc.premises))
        self.rule(reads, ("holds", "$s", "$p", replace(sc.conclusion, args)))

    @staticmethod
    def bound(t):
        if not isinstance(t, tuple):
            return set()
        result = {t[1]} if t and t[0] == "exists" else set()
        return result.union(*(Course.bound(x) for x in t))

    def resolve(self, t, br):
        missing = variables(t) - br.aliases.keys()
        if missing:
            raise ValueError(f"unbound field {sorted(missing)}")
        return replace(t, br.aliases)

    def theorem(self, form):
        check_tokens(form)
        tag, name, params, premises, goal, proof = form
        if tag != "theorem" or name in {"ih", "map", "refl", "cases", "induct", "names", "witness"}:
            raise ValueError("expected an author theorem with a fresh name")
        sorts, bound = check_sorts([*(j for _, j in premises), goal], self.symbols)
        if (len(set(params)) != len(params) or any(v not in sorts or v in bound for v in params)):
            raise ValueError("theorem parameters must be distinct free variables with known sorts")
        if name in self.schemas:
            raise ValueError(f"duplicate claim {name}")
        sc = Schema(params, premises, goal)
        root = self.fresh("claim")
        self.major = None
        self.ihname = self.fresh("induction")
        self.claim = sc
        aliases = {x: "?~" + self.fresh("e") for x in sorted(variables((premises, goal, params)) - bound)}
        br = Branch(aliases, {h: replace(p, aliases) for h, p in premises})
        if len(br.local) != len(premises):
            raise ValueError("repeated premise name")
        if isinstance(proof, tuple) and proof[0] == "induct":
            h = proof[1]
            self.major = list(br.local).index(h)
            self.atoms.append(("induct-at", root, h))
            self.call_rule(self.ihname, sc, major=self.major)
            proof = ("cases", *proof[1:])
        self.claims[root] = (name, sc, self.major)
        self.sorts.update((aliases[v], k) for v, k in sorts.items() if v in aliases)
        self.bound_sorts = {v: sorts[v] for v in bound}
        self.check(root, br, replace(goal, aliases), proof)
        self.add_schema(name, sc, root)
        self.theorems[name] = root

    def check(self, s, br, goal, proof):
        self.nodes[s] = (br, goal, proof, [], self.claim, self.major)
        self.atoms.append(("board", s, goal, self.bindings(br.local)))
        child_log = self.nodes[s][3]
        if isinstance(proof, tuple) and proof[0] == "have":
            _, (h, annotation), value, continuation = proof
            if h in br.local:
                raise ValueError(f"{h} already names a premise")
            j = self.resolve(annotation, br)
            check_sorts([j], self.symbols, self.sorts)
            first, rest = self.fresh("have"), self.fresh("then")
            child_log.extend([(h, first), (h, rest)])
            self.check(first, br, j, value)
            child = br.instantiate({})
            child.local[h] = j
            self.check(rest, child, goal, continuation)
            self.atoms.append(("branches", s, chain([first, rest])))
            return
        if isinstance(proof, tuple) and proof[0] == "introduce":
            fields, quantified, premises, result = self.relations[goal[0]]
            _, eigen, labels, body = proof
            if (len(eigen) != len(quantified) or len(labels) != len(premises)
                or len(set(eigen)) != len(eigen) or len(set(labels)) != len(labels)
                or set(eigen) & br.aliases.keys() or set(labels) & br.local.keys()):
                raise ValueError("introduction requires fresh variables and premise labels")
            child = br.instantiate({})
            ids = ["?~" + self.fresh("e") for _ in eigen]
            child.aliases.update(zip(eigen, ids))
            env = dict(zip((*fields, *quantified), (*goal[1:], *ids)))
            child.local.update((h, replace(j, env)) for h, (_, j) in zip(labels, premises))
            sorts, _ = check_sorts([(goal[0], *fields), *(j for _, j in premises), result], self.symbols)
            self.sorts.update((env[q], sorts[q]) for q in quantified)
            cid = self.fresh("intro")
            child_log.append((tuple(ids), cid))
            self.check(cid, child, replace(result, env), body)
            self.atoms.append(("branches", s, chain([cid])))
            return
        if isinstance(proof, tuple) and proof[0] in ("cases", "invert"):
            short = proof[0] == "invert"
            _, h, *arms = proof
            if short:
                labels, body = arms
                arms = []
            subject = br.local[h]
            constructors = self.families[subject[0]]
            named = {a[0]: a for a in arms}
            if len(named) != len(arms) or set(named) - set(constructors):
                raise ValueError("unknown or repeated case")
            from judgment_refinement import Proof
            self.atoms.append(("split", s, subject[0], h, subject, goal))
            for name in constructors:
                sc = self.schemas[name]
                cid = self.fresh("case")
                self.atoms.append(("arm", s, name, cid))
                fresh = {v: f"?~field:{cid}:{v[1:]}" for v in variables((sc.conclusion, sc.premises))}
                sorts, _ = check_sorts([*(j for _, j in sc.premises), sc.conclusion], self.symbols)
                self.sorts.update((fresh[v], k) for v, k in sorts.items())
                evidence = Proof(self, cid)
                conclusion = replace(sc.conclusion, fresh)
                if not evidence.equate(subject, conclusion):
                    continue
                env = evidence.env
                child = br.instantiate(env)
                if any(a == b for a, b in child.unequal):
                    for a, b in br.unequal:
                        if replace(a, env) == replace(b, env):
                            _, l = evidence.norm(a)
                            _, r = evidence.norm(b)
                            self.atoms.append(("deny-eq", cid, evidence.op("compose", l, evidence.op("flip", r))))
                            break
                    continue
                child_log.append((name, cid))
                if short and len(child_log) == 1:
                    named[name] = (name, labels, body)
                    self.inversions[proof] = ("cases", h, named[name])
                if name not in named:
                    continue  # open obligation prevents the parent from closing
                _, labels, arm = named.pop(name)
                if len(labels) != len(sc.premises) or len(set(labels)) != len(labels) or set(labels) & child.local.keys():
                    raise ValueError(f"{name}: constructor premises must have fresh names")
                for v, val in fresh.items():
                    child.aliases["?" + h + "." + v[1:]] = replace(val, env)
                self.atoms.append(("case-fields", cid, ("labels", *labels)))
                before = dict(br.local)
                for label, (_, premise) in zip(labels, sc.premises):
                    before[label] = replace(premise, fresh)
                    child.local[label] = replace(replace(premise, fresh), env)
                if s in self.claims and self.major is not None:
                    # An IH with a fixed index applies only to child judgments
                    # that are instances of that same indexed premise.
                    pattern = self.claim.premises[self.major][1]
                    for k in labels:
                        candidate = child.local[k]
                        if candidate[0] == subject[0] and match_pattern(pattern, candidate) is not None:
                            child.smaller |= {k}
                evidence.align(("frame", goal, self.bindings(before)), subject, conclusion)
                self.check(cid, child, replace(goal, env), arm)
            if named:
                raise ValueError(f"unreachable case supplied: {list(named)}")
            return
        if isinstance(proof, tuple) and proof[0] == "names":
            _, x, y, yes, no = proof
            x, y = self.resolve((x, y), br)
            if any(self.sorts.get(v) != "Name" for v in (x, y)):
                raise ValueError("names expects two names")
            from judgment_refinement import Proof
            first, second = self.fresh("name"), self.fresh("name")
            label, no = no
            if label in br.local:
                raise ValueError("repeated inequality name")
            self.atoms.append(("name-cases", s, x, y, first, second, label))
            evidence = Proof(self, first)
            evidence.equate(x, y)
            env = evidence.env
            child = br.instantiate(env)
            conflict = next(((a, b) for a, b in br.unequal if replace(a, env) == replace(b, env)), None)
            if conflict:
                a, b = conflict
                _, l = evidence.norm(a)
                _, r = evidence.norm(b)
                self.atoms.append(("deny-eq", first, evidence.op("compose", l, evidence.op("flip", r))))
            else:
                evidence.align(("frame", goal, self.bindings(br.local)), x, y)
                child_log.append((True, first))
                self.check(first, child, replace(goal, env), yes)
            if x != y:
                child = br.instantiate({})
                child.local[label] = ("different", x, y)
                child.unequal += ((x, y),)
                child_log.append((False, second))
                self.check(second, child, goal, no)
            return
        if isinstance(proof, tuple) and proof[0] == "absurd":
            first = self.fresh("absurd")
            child_log.append((None, first))
            self.check(first, br, "falsehood", proof[1])
            self.atoms.append(("branches", s, chain([first])))
            return
        if isinstance(proof, tuple) and proof[0] == "witness":
            if goal[0] != "exists":
                raise ValueError("existential goal expected")
            _, witness, body = proof
            cid = self.fresh("witness")
            w = self.resolve(witness, br)
            check_sorts([w], self.symbols, self.sorts, self.bound_sorts[goal[1]])
            child_log.append((witness, cid))
            self.check(cid, br, replace(goal[2], {goal[1]: self.resolve(witness, br)}), body)
            self.atoms.append(("branches", s, chain([cid])))
            return
        p = self.expression(s, br, proof)
        child_log.append((None, p))
        self.atoms.append(("finish", s, p, goal))

    def expression(self, s, br, t):
        p = self.fresh("proof")
        self.expressions[p] = (t, [])
        if isinstance(t, str):
            if t not in br.local:
                raise ValueError(f"unknown local premise {t}")
            self.atoms.append(("reference", s, p, t))
            return p
        op, *args = t
        if op == "refl":
            if len(args) != 1:
                raise ValueError("refl takes one term")
            check_sorts([self.resolve(args[0], br)], self.symbols, self.sorts, None)
            self.atoms.append(("exact-refl", s, p, self.resolve(args[0], br)))
        elif op == "map":
            target = self.resolve(args[0], br)
            key = self.resolve(args[1], br) if len(args) > 1 else None
            check_sorts([target], self.symbols, self.sorts)
            if key is not None:
                check_sorts([key], self.symbols, self.sorts, "Name")
            self.map_proof(s, p, br, target, key)
        else:
            sc = self.claim if op == "ih" else self.schemas[op]
            params = args.pop(0)[1:] if args and isinstance(args[0], tuple) and args[0][0] == "at" else ()
            if len(params) != len(sc.args) or len(args) != len(sc.premises):
                raise ValueError(f"{op}: expected {sc.args} and {len(sc.premises)} premises")
            field_sorts, _ = check_sorts([*(j for _, j in sc.premises), sc.conclusion], self.symbols)
            for field, term in zip(sc.args, params):
                check_sorts([self.resolve(term, br)], self.symbols, self.sorts, field_sorts[field])
            ids = [self.expression(s, br, x) for x in args]
            self.expressions[p][1].extend(ids)
            self.atoms.append(("apply-rule", s, p, self.ihname if op == "ih" else op,
                               ("args", *self.resolve(tuple(params), br)), ("kids", *ids)))
        return p

    def map_proof(self, scope, p, br, target, key):
        # Split the arbitrary query key against *every* updated or known key.
        # Keys outside its equivalence class need not be pairwise distinct.
        sources = [j for j in br.local.values() if j[0] in ("entry", "incl")]
        if target[0] == "incl":
            key = "?~" + self.fresh("key")
            typ = "?~" + self.fresh("ty")
            sources.append(("entry", target[1], key, typ))
            query = ("entry", target[2], key, typ)
        elif target[0] == "entry":
            key = target[2]
            query = target
        elif (target[0] == "eq" or target == "falsehood") and key is not None:
            query = target
        else:
            raise ValueError("map expects inclusion, entry, or type equality at an explicit key")
        maps, keys = set(), {key}
        for j in [*sources, query]:
            if j[0] == "incl":
                maps.update(j[1:])
            if j[0] == "entry":
                maps.add(j[1])
                keys.add(j[2])
        options = query != "falsehood" and query[0] == "eq" and any(
            isinstance(t, tuple) and t[0] in ("lookup","some") for t in query[1:])
        if options:
            for t in query[1:]:
                if isinstance(t, tuple) and t[0] == "lookup" and t[2] == key:
                    maps.add(t[1])
                elif not isinstance(t, tuple) or t[0] != "some":
                    raise Unsupported("lookup equality needs both sides at the selected key")
        bases = set()
        for g in maps:
            while isinstance(g, tuple) and g[0] == "ext":
                keys.add(g[2])
                g = g[1]
            if g != "empty":
                bases.add(g)
        others = sorted(keys - {key}, key=str)
        test = self.fresh("pointwise")
        self.atoms.append(("key-cases", test, key, chain(others)))
        self.atoms.append(("map-owner", test, scope))
        for j in sources:
            if j[0] == "entry":
                self.atoms.append(("map-entry", test, *j[1:]))
        for mask in product((False, True), repeat=len(others)):
            choices = "end"
            for k, yes in zip(others, mask):
                choices = ("yes" if yes else "no", k, choices)
            c = self.fresh("lookup")
            self.atoms.append(("map-leaf", test, choices, c))
            self.atoms.extend(("base-map", c, g) for g in bases)
            self.atoms.extend(("inspect-map", c, g) for g in maps)
            for j in sources:
                if j[0] == "incl":
                    self.atoms.append(("map-inclusion", c, *j[1:]))
            if options:
                for side, term in zip(("left", "right"), query[1:]):
                    self.atoms.append(("lookup-value" if term[0] == "lookup" else "some-value", c, side, term[1]))
            elif query != "falsehood":
                self.atoms.append(("type-target", c, *query[1:]) if query[0] == "eq"
                                  else ("map-target", c, query[1], query[3]))
        self.rule([("closed", test)], ("holds", scope, p, target))

    def run(self, work):
        # Kernel metavariables use $. Free symbols of each branch are rigid atoms.
        def rigid(t):
            if isinstance(t, tuple):
                return tuple(rigid(x) for x in t)
            if t.startswith("?~field:"):
                _, cid, name = t.split(":")
                return ("eigen", cid, name)
            if t.startswith("?~"):
                return "rigid-" + t[2:]
            return "bound-" + t[1:] if variable(t) else t
        edges = [("nested", s, c) for s, (_, _, _, children, _, _) in self.nodes.items()
                 for _, c in children if c in self.nodes]
        facts, _ = native([rigid(a) for a in [*self.atoms, *edges]], work,
                          [LIB / "replay.tcalc", LIB / "refinement.tcalc"])
        self.evidence = {}
        for f in facts:
            if f[0] == "holds" and self.evidence.setdefault(f[2], f[3]) != f[3]:
                raise ValueError(f"ambiguous native proof at {f[2]}")
        closed = {f[1] for f in facts if f[0] == "closed"}
        return {name for name, root in self.theorems.items() if root in closed}
