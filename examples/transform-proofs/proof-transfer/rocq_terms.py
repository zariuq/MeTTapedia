from common import HERE, COURSE, Missing
from sources import run
from lesson import parse, source_forms
import shutil, os


def build_plugin(work):
    plug = work / "packages/course-export"
    plug.mkdir(parents=True, exist_ok=True)
    for n in ("extract_rocq.ml", "extract_command.mlg"):
        shutil.copyfile(HERE / n, work / n)
    run(["coqpp", "extract_command.mlg"], work)
    run(
        [
            "ocamlfind",
            "ocamlopt",
            "-rectypes",
            "-shared",
            "-package",
            "rocq-runtime.vernac",
            "extract_rocq.ml",
            "extract_command.ml",
            "-o",
            plug / "extract_rocq.cmxs",
        ],
        work,
    )
    (plug / "META").write_text(
        'version = "1"\ndescription = "Export checked curriculum proof bodies"\nplugin(native) = "extract_rocq.cmxs"\n'
    )
    return plug.parent


class LevelCounts(dict):
    def __init__(self):
        super().__init__()
        self.constraints = {}


def export(path, names, work, package):
    shutil.copyfile(COURSE / path, work / "CourseOriginal.v")
    run(["rocq", "c", "CourseOriginal.v"], work)
    (work / "Read.v").write_text(
        'Require Import CourseOriginal.\nDeclare ML Module "course-export".\nExportCurriculumProofs.\n'
    )
    wire = work / "source.sexp"
    env = {
        **os.environ,
        "CURRICULUM_WIRE": str(wire),
        "CURRICULUM_DECLS": ",".join(names),
        "OCAMLPATH": str(package) + os.pathsep + os.environ.get("OCAMLPATH", ""),
    }
    run(["rocq", "c", "Read.v"], work, env=env)
    nodes = []
    entries = {}
    families = {}
    levels = LevelCounts()
    helpers = {}
    for l in wire.read_text().splitlines():
        t = parse(l)
        if t[0] == "node":
            if int(t[1]) != len(nodes):
                raise ValueError("bad Rocq DAG address")
            nodes.append(t[2])
        elif t[0] in ("helper", "assumption"):
            helpers[t[1]] = (int(t[2]), int(t[3]) if len(t) == 4 else None)
        elif t[0] == "family":
            families[t[1]] = (int(t[2]), int(t[3]), t[4])
        elif t[0] == "level-context":
            levels.constraints[t[1]] = (int(t[2]), int(t[3]), t[4])
        elif t[0] == "entry":
            entries[t[1]] = (int(t[3]), int(t[4]))
            levels[t[1]] = int(t[5])
        else:
            raise ValueError(t)
    if set(entries) != set(names):
        raise ValueError("missing Rocq root")
    return nodes, entries, families, levels, helpers


# Every spelling is a qualified source constant, inductive, or constructor.
INFO = {
    "Logic": {
        "True/True": "truth",
        "True/True/I": "unit",
        "False/False": "bottom",
        "and/and": "both",
        "and/and/conj": "pairP",
        "or/or": "sumP",
        "or/or/or_introl": "leftP",
        "or/or/or_intror": "rightP",
        "not": "notP",
        "ex/ex": "ex",
        "ex/ex/ex_intro": "pack",
        "eq/eq": "eq",
        "eq/eq/eq_refl": "refl",
        "eq_ind": "move",
        "eq_sym": "sym",
        "eq_trans": "trans",
        "proj1": "fstP",
        "proj2": "sndP",
    },
    "Datatypes": {
        "nat/nat": "N",
        "nat/nat/O": "zero",
        "nat/nat/S": "succ",
        "bool/bool": "B",
        "bool/bool/true": "yes",
        "bool/bool/false": "no",
        "unit/unit": "Unit",
        "unit/unit/tt": "tt",
        "list/list": "listT",
        "list/list/nil": "nil",
        "list/list/cons": "cons",
    },
    "Specif": {
        "sig/sig": "Sub",
        "sig/sig/exist": "subPair",
        "sigT/sigT": "Sigma",
        "sigT/sigT/existT": "pairS",
        "projT1": "firstS",
        "projT2": "secondS",
        "proj1_sig": "subVal",
    },
    "Nat": {"add": "plusL"},
}
NAMES = {
    f"Corelib.Init.{mod}.{key}": v
    for mod, entries in INFO.items()
    for key, v in entries.items()
}

NAMES.update(
    {
        "Corelib.Lists.ListDef.map": "listMap",
        "Corelib.Init.Datatypes.length": "listLen",
        "Corelib.Init.Logic.False_ind": "absurd",
        "Corelib.Init.Nat.sub": "minusL",
        "Corelib.Init.Nat.mul": "timesL",
        "Stdlib.Arith.PeanoNat.Nat.eqb": "eqb",
        "Corelib.Init.Specif.sumbool/sumbool": "doubleChoice",
        "Corelib.Init.Specif.sumbool/sumbool/left": "chooseL",
        "Corelib.Init.Specif.sumbool/sumbool/right": "chooseR",
        "Stdlib.Lists.List.In": "memL",
        "Stdlib.Lists.List.incl": "inclL",
        "Corelib.Init.Logic.iff": "iffP",
        "Corelib.Init.Logic.eq_ind_r": "rewriteRight",
        "Corelib.Init.Datatypes.nat_ind": "natInd",
        "Corelib.Init.Datatypes.negb": "negb",
        "Corelib.Init.Datatypes.andb": "bAnd",
        "Corelib.Init.Datatypes.orb": "bOr",
        "Corelib.Init.Datatypes.implb": "bImp",
        "Corelib.Init.Nat.eqb": "eqb",
        "Corelib.Init.Datatypes.option/option": "opt",
        "Corelib.Init.Datatypes.option/option/Some": "someT",
        "Corelib.Init.Datatypes.option/option/None": "noneT",
        "Corelib.Init.Datatypes.prod/prod": "product",
        "Corelib.Init.Datatypes.prod/prod/pair": "pairT",
        "Corelib.Init.Datatypes.fst": "firstT",
        "Corelib.Init.Datatypes.snd": "secondT",
        "Corelib.Init.Datatypes.app": "appL",
    }
)


class RocqTerms:
    def __init__(self, nodes, transfer, families, helpers):
        self.blocked = {}
        self.nodes = nodes
        self.helpers = helpers
        self.scheme_bodies = {}
        self.universes = {}
        self.known = dict(NAMES)
        self.known["Corelib.Init.Datatypes.nat_rec"] = "rectT"
        self.known["Corelib.Init.Datatypes.nat_rect"] = "rectT"
        for form in source_forms(HERE / "rocq-library.tcalc"):
            if form[0] == "compute":
                transfer.m.setup([form])
            else:
                _, source, name, ty, word = form
                self.known[source] = name
                transfer.m.checker.declare(name, ty)
                transfer.words["lean"][name] = word
        transfer.context["lean"].append((HERE / "compression/Zify.lean").read_text())
        for form in source_forms(HERE / "compression/zify.tcalc"):
            if form[0] == "compute":
                transfer.m.setup([form])
            else:
                _, n, ty, word = form
                transfer.m.checker.declare(n, ty)
                transfer.words["lean"][n] = word
        from rocq_families import Families

        self.families = Families(self, transfer, families)

    def begin(self, name, level_count):
        self.universes = {"u0": "U"} if level_count == 1 else {}
        if level_count > 1:
            raise Missing(
                "universe-instance",
                f"{name} requires {level_count} source levels and their constraints",
            )

    def level_term(self, level):
        if level in ("Set", "global"):
            return "Type"
        if level not in self.universes:
            raise Missing("universe-instance", level)
        return self.universes[level]

    def at_instance(self, inst, scheme):
        if len(inst) != 1:
            raise Missing(
                "universe-instance", "one source level required for specialization"
            )
        from levels_chapter import replace

        ty, body = scheme
        rank = self.level_term(inst[0])
        return (
            ("fn", (("specialized", replace(ty, "U", rank)),), "specialized"),
            replace(body, "U", rank),
        )

    def term(self, i, ctx=()):
        op, *xs = self.nodes[int(i)]
        v = "x" + str(len(ctx))
        inner = (v, *ctx)
        if op == "variable":
            return ctx[int(xs[0])]
        if op == "sort":
            if (
                xs[0] == "Type"
                and len(xs) > 1
                and any(x.startswith("u") for x, k in xs[1])
            ):
                if len(xs[1]) != 1 or xs[1][0][1] != "0":
                    raise Missing("universe-instance", str(xs[1]))
                return self.level_term(xs[1][0][0])
            if xs[0] in ("Set", "Type"):
                return "Type"
            if xs[0] == "Prop":
                return "Prop"
            raise Missing("source-sort", xs[0])
        if op in ("constant", "constructor", "inductive"):
            if xs[0] in self.scheme_bodies and op == "constant" and len(xs) > 1:
                if len(xs[1]) == 1 and self.level_term(xs[1][0]) == "U":
                    return self.known[xs[0]]
                return self.at_instance(xs[1], self.scheme_bodies[xs[0]])
            if xs[0] in self.blocked:
                cap, reason = self.blocked[xs[0]]
                raise Missing(cap, f"{xs[0]} requires {reason}")
            if xs[0] in self.helpers:
                typ, body = self.helpers[xs[0]]
                if body is not None:
                    previous = self.universes
                    self.universes = (
                        {"u" + str(j): self.level_term(u) for j, u in enumerate(xs[1])}
                        if len(xs) > 1
                        else {}
                    )
                    try:
                        ty = self.term(typ)
                        term = self.term(body)
                    finally:
                        self.universes = previous
                    return (("fn", (("libraryValue", ty),), "libraryValue"), term)
                if self.term(typ) == (
                    "forall",
                    (("x0", "Prop"),),
                    ("sumP", "x0", ("notP", "x0")),
                ):
                    return "excludedMiddle"
            if xs[0] == "Stdlib.Lists.List.NoDup_nodup" and xs[0] not in self.known:
                from lesson import parse

                family, _, _, _, constructors = self.families.decl(
                    "Stdlib.Lists.List.NoDup/NoDup"
                )
                checker = self.families.t
                nil, cons = (checker.words["lean"][ctor[0]] for ctor in constructors)
                declaration = parse(
                    f"(forall ((A Type) (dec (forall ((x A) (y A)) (doubleChoice (eq A x y) (notP (eq A x y))))) (xs (listT A))) ({family} A (nodupList A dec xs)))"
                )
                target = checker.words["lean"][family]
                wrapper = f"def noDuplicates (A : Type) (d : ChoiceEq A) (l : List A) : {target} A (transferNodup A d l) := transferNodupInd A d ({target} A) ({nil} A) ({cons} A) l"
                checker.compile("lean", [*checker.code["lean"], wrapper])
                checker.code["lean"].append(wrapper)
                checker.m.checker.declare("noDuplicates", declaration)
                checker.words["lean"]["noDuplicates"] = "noDuplicates"
                self.known[xs[0]] = "noDuplicates"
            if xs[0] not in self.known and op == "constant" and xs[0].endswith("_ind"):
                base = xs[0][:-4]
                matches = [k for k in self.families.all if k.split("/")[0] == base]
                if matches:
                    tag = self.families.eliminate(
                        matches[0], "Prop", True, source_scheme=True
                    )
                    self.known[xs[0]] = tag
            if xs[0] not in self.known and op in ("constructor", "inductive"):
                self.families.decl(xs[0])
            if xs[0] not in self.known:
                raise Missing(
                    "inductive-presentation"
                    if op != "constant"
                    else "library-interpretation",
                    xs[0],
                )
            return self.known[xs[0]]
        if op in ("lambda", "pi"):
            return (
                "fn" if op == "lambda" else "forall",
                ((v, self.term(xs[0], ctx)),),
                self.term(xs[1], inner),
            )
        if op == "let":
            return (
                "let-value",
                v,
                self.term(xs[0], ctx),
                self.term(xs[1], ctx),
                self.term(xs[2], inner),
            )
        if op == "cast":
            return (("fn", ((v, self.term(xs[0], ctx)),), v), self.term(xs[1], ctx))
        if op == "apply":
            if (
                self.nodes[int(xs[0])][:2]
                == ("constant", "Stdlib.micromega.ZifyClasses.rew_iff_rev")
                and len(xs) == 5
            ):
                from micromega_import import read

                return read(self, xs[1:], ctx)
            head = self.nodes[int(xs[0])]
            if head[0] == "variable":
                local = ctx[int(head[1])]
                if isinstance(local, dict):
                    args = [self.term(j, ctx) for j in xs[1:]]
                    d = local["arg"]
                    smaller = local["children"]
                    if (
                        len(args) != len(local["params"])
                        or args[:d] + args[d + 1 :]
                        != local["params"][:d] + local["params"][d + 1 :]
                    ):
                        raise Missing(
                            "generalized-recursion",
                            "recursive call changes the other parameters",
                        )
                    if args[d] not in smaller:
                        raise Missing(
                            "structural-fixpoint",
                            "call is not on a direct recursive field",
                        )
                    return smaller[args[d]]
            if self.nodes[int(xs[0])][:2] == ("constant", "Corelib.Init.Logic.f_equal"):
                a, b, f, x, y, h = [self.term(j, ctx) for j in xs[1:]]
                return ("cong", a, b, x, y, f, h)
            return tuple(self.term(x, ctx) for x in xs)
        if op == "case":
            ind, params, ret, inversions, scrut, branches, output, indices_in = xs
            if inversions:
                raise Missing("indexed-inversion", ind)

            def branch(pair):
                arity, body = pair
                ns = tuple("x" + str(j) for j in range(len(ctx), len(ctx) + int(arity)))
                val = self.term(body, (*reversed(ns), *ctx))
                return ("intro", ns, val) if ns else val

            family, ps, indices, sort, ctors = self.families.decl(ind)
            motive = branch(ret)
            if self.nodes[int(ret[1])][0] == "sort" and self.nodes[int(ret[1])][1] in (
                "Set",
                "Type",
            ):
                output = "Kind"

            tag = self.families.eliminate(ind, output)
            bs = [branch(x) for x in branches]
            return (
                tag,
                *(self.term(x, ctx) for x in params),
                motive,
                *(self.term(x, ctx) for x in indices_in),
                self.term(scrut, ctx),
                *bs,
            )
        if op == "fix":
            return self.fold(xs, ctx)
        raise Missing("rocq-expression", op)

    def fold(self, data, ctx):
        from rocq_families import spine, apply

        chosen, positions, types, bodies = data
        if chosen != "0" or len(types) != 1:
            raise Missing("mutual-inductives", "mutual structural recursion")
        d = int(positions[0])
        T = self.term(types[0], ctx)
        dom = []
        t = T
        while isinstance(t, tuple) and t[0] == "forall":
            dom += list(t[1])
            t = t[2]
        names = [v for v, _ in dom]
        if d >= len(names):
            raise Missing("structural-fixpoint", "missing recursion argument")
        body = self.nodes[int(bodies[0])]
        for _ in dom:
            if body[0] != "lambda":
                raise Missing("structural-fixpoint", "partially abstracted recursion")
            body = self.nodes[int(body[2])]
        if body[0] != "case":
            raise Missing(
                "structural-fixpoint", "recursive body needs commuting conversions"
            )
        _, key, _, _, inv, sc, branches, _, _ = body
        if inv:
            raise Missing("indexed-inversion", key)
        family, ps, ix, sort, ctors = self.families.decl(key)
        head, args = spine(dom[d][1])
        if ix or head != family:
            raise Missing("indexed-recursion", key)
        if self.nodes[int(sc)] != ("variable", str(len(names) - 1 - d)):
            raise Missing("structural-fixpoint", "nested scrutinee")
        # A non-dependent result term has its sort determined by its exported head.
        hd, _ = spine(t)
        typ = self.families.t.m.checker.types.get(hd, ("const", "Type"))
        while typ[0] == "pi":
            typ = typ[2][1]
        tag = self.families.eliminate(
            key, "Prop" if typ == ("const", "Prop") else "Type", True
        )
        motive = ("fn", ((names[d], dom[d][1]),), t)
        arms = []
        for (c, _, fields, ret), (arity, br) in zip(ctors, branches, strict=True):
            if len(fields) != int(arity):
                raise Missing("constructor-telescope", c)
            vs = ["field" + str(i) for i in range(len(fields))]
            smaller = {
                v: "result" + str(i)
                for i, (v, (_, ft)) in enumerate(zip(vs, fields))
                if spine(ft)[0] == family
            }
            fix = {"arg": d, "params": names, "children": smaller}
            env = (*reversed(vs), *reversed(names), fix, *ctx)
            rb = self.term(br, env)
            argsbranch = (*vs, *smaller.values())
            arms.append(("intro", argsbranch, rb) if argsbranch else rb)
        return ("fn", tuple(dom), apply(tag, *args, motive, *arms, names[d]))
