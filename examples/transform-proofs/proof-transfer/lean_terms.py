"""Lower the Lean kernel AST. Dictionary erasure is licensed only at the canonical instance."""

from common import Missing

NAMES = {
    "Nat": "N",
    "Nat.zero": "zero",
    "Nat.succ": "succ",
    "Nat.add": "plus",
    "Bool": "B",
    "Bool.true": "yes",
    "Bool.false": "no",
    "True": "truth",
    "True.intro": "unit",
    "False": "bottom",
    "False.elim": "absurd",
    "Unit": "Unit",
    "Unit.unit": "tt",
    "Not": "notP",
    "Iff": "iffP",
    "And": "both",
    "And.intro": "pairP",
    "And.left": "fstP",
    "And.right": "sndP",
    "Or": "sumP",
    "Or.inl": "leftP",
    "Or.inr": "rightP",
    "Nat.lt_or_gt_of_ne": "strictCases",
    "Or.elim": "casesOr",
    "Or.casesOn": "orCases",
    "Exists": "ex",
    "Exists.intro": "pack",
    "Exists.casesOn": "exCases",
    "Eq": "eq",
    "rfl": "refl",
    "Eq.refl": "refl",
    "Eq.symm": "sym",
    "Eq.trans": "trans",
    "Eq.rec": "J",
    "Eq.ndrec": "move",
    "of_eq_true": "useTruth",
    "Decidable.byContradiction": "contraD",
    "instDecidableEqNat": "eqDecision",
    "Nat.decLt": "lessDecision",
    "List.length": "listLen",
    "List.append": "appL",
    "List.rec": "listRecP",
    "List.append_nil": "appendNil",
    "List.append_assoc": "appendAssoc",
    "congrFun'": "applyCong",
    "congr": "congrBoth",
    "Nat.succ_add": "succAdd",
    "congrArg": "cong",
    "Nat.rec": "natInd",
    "Nat.recAux": "natInd",
    "Bool.casesOn": "boolCases",
    "Sigma": "Sigma",
    "Sigma.mk": "pairS",
    "Sigma.fst": "firstS",
    "Subtype": "Sub",
    "Subtype.mk": "subPair",
    "Subtype.val": "subVal",
    "String": "Text",
    "Option": "opt",
    "Option.casesOn": "optCases",
    "Option.some": "someT",
    "Option.none": "noneT",
    "Nat.div": "divideN",
    "Nat.mod": "moduloN",
    "Nat.mul_one": "mulOne",
    "Nat.add_comm": "addCommR",
    "List": "listT",
    "List.brecOn": "brecL",
    "List.below": "belowL",
    "List.casesOn": "casesListT",
    "List.nil": "nil",
    "List.cons": "cons",
    "ICL06.Vec": "vT",
    "ICL06.Vec.nil": "vnil",
    "ICL06.Vec.cons": "vcons",
    "PVLean.Vec": "vT",
    "PVLean.Vec.nil": "vnil",
    "PVLean.Vec.cons": "vcons",
    "id": "Id",
}


def numeral(n):
    if n > 200:
        raise Missing("binary-literals", "unary receipt too large")
    v = "zero"
    for _ in range(n):
        v = ("succ", v)
    return v


class LeanTerms:
    def __init__(self, nodes, helpers=None, transfer=None, families=None, levels=None):
        self.blocked = {}
        self.levels = levels or {}
        self.current_levels = []
        self.transfer = transfer
        self.nodes = nodes
        self.families = None
        if transfer is not None:
            from lean_families import LeanFamilies

            self.families = LeanFamilies(self, transfer, families or {})

        self.known = dict(NAMES)
        self.helpers = helpers or {}
        self.us = {}
        self.known.update(
            {
                "Nat.mul": "timesR",
                "And.casesOn": "andCases",
                "Eq.mp": "castForward",
                "Prod": "product",
                "Prod.mk": "pairT",
                "Prod.fst": "firstT",
                "Prod.snd": "secondT",
                "PProd": "product",
                "PProd.mk": "pairT",
                "Nat.brecOn": "brecN",
                "Nat.below": "belowN",
                "Nat.casesOn": "casesNatT",
                "ICL05.MyNat.brecOn": "brecN",
                "ICL05.MyNat.below": "belowN",
                "ICL05.MyNat.casesOn": "casesNatT",
                "ICL05.MyList.brecOn": "brecL",
                "ICL05.MyList.below": "belowL",
                "ICL05.MyList.casesOn": "casesListT",
                "Bool.rec": "boolRecT",
                "Eq.mpr": "castR",
                "Nat.add_succ": "addSucc",
                "Nat.add_zero": "addZero",
                "Nat.zero_add": "zeroAdd",
                "ICL05.MyNat": "N",
                "ICL05.MyNat.zero": "zero",
                "ICL05.MyNat.succ": "succ",
                "ICL05.MyList": "listT",
                "ICL05.MyList.nil": "nil",
                "ICL05.MyList.cons": "cons",
            }
        )

    def begin(self, name):
        self.current_levels = self.levels.get(name, [])
        if len(self.current_levels) > 1:
            raise Missing(
                "universe-instance",
                "independent universe parameters: " + ", ".join(self.current_levels),
            )

    def level(self, val):
        if not isinstance(val, list):
            return val
        if val[0] == "parameter":
            return self.us.get(repr(val), val)
        return [val[0], *(self.level(x) for x in val[1:])]

    def generic(self, level):
        return bool(
            self.current_levels and level == ["parameter", self.current_levels[0]]
        )

    def spine(self, i):
        args = []
        while self.nodes[i][0] == "app":
            _, i, x = self.nodes[i]
            args.insert(0, x)
        return i, args

    def constant(self, i, n):
        return self.nodes[i][:2] == ["constant", n]

    def term(self, i, ctx=()):
        op, *xs = self.nodes[i]
        local = "x" + str(len(ctx))
        if op == "variable":
            return ctx[xs[0]]
        if op == "string":
            import json

            val = xs[0]
            k = "str" + val.encode().hex()
            if self.transfer and k not in self.transfer.m.checker.types:
                self.transfer.m.checker.declare(k, "Text")
                for lang in self.transfer.targets:
                    self.transfer.words[lang][k] = (
                        ('("' + val.replace('"', '""') + '"%string)')
                        if lang == "rocq"
                        else json.dumps(val, ensure_ascii=False)
                    )
            return k
        if op == "natural":
            return numeral(xs[0])
        if op == "sort":
            level = self.level(xs[0])
            if (
                isinstance(level, list)
                and level[0] == "succ"
                and self.generic(level[1])
            ):
                return "U"
            if level == "0":
                return "Prop"
            if level == ["succ", "0"]:
                return "Type"
            raise Missing("universe-instance", str(xs[0]))
        if op in ("pi", "lambda"):
            return (
                "forall" if op == "pi" else "fn",
                ((local, self.term(xs[0], ctx)),),
                self.term(xs[1], (local, *ctx)),
            )
        if op == "let":
            return (
                "let-value",
                local,
                self.term(xs[0], ctx),
                self.term(xs[1], ctx),
                self.term(xs[2], (local, *ctx)),
            )
        if op == "projection":
            if xs[0] in ("PProd", "Prod", "Sigma", "Subtype") or (
                self.families and xs[0] in self.families.specs
            ):
                return ("field", xs[0], str(xs[1]), self.term(xs[-1], ctx))
            raise Missing("record-projection", str(xs[:2]))
        head, args = self.spine(i)
        h = self.nodes[head]
        if h[0] != "constant":
            if op != "app":
                raise Missing("lean-expression", op)
            return (self.term(head, ctx), *(self.term(a, ctx) for a in args))
        n = h[1]
        if (
            n == "Lean.Omega.Constraint.not_sat'_of_isImpossible"
            and len(args) == 5
            and self.transfer
            and (self.transfer.cubical or "affineLT" in self.transfer.m.checker.types)
        ):
            from arithmetic_import import OmegaBranch, euclidean_branch

            try:
                return OmegaBranch(self, ctx).read(args)
            except Missing:
                return euclidean_branch(self, ctx, args)
        if (
            n == "of_eq_true"
            and self.transfer
            and "useTruthIff" in self.transfer.m.checker.types
        ):
            from constructive_lean_import import lower_use_truth

            lowered = lower_use_truth(self, args, ctx)
            if lowered is not None:
                return lowered
        if self.transfer and "fixMeasure" in self.transfer.m.checker.types:
            if (
                n == "WellFounded.Nat.fix_eq"
                and "unfoldMeasureExt" in self.transfer.m.checker.types
            ):
                from constructive_lean_import import lower_unfold_measure

                lowered = lower_unfold_measure(self, args, ctx)
                if lowered is not None:
                    return lowered
            if (
                n == "dite_eq_left_of_eq_true"
                and "leftIfIff" in self.transfer.m.checker.types
            ):
                from constructive_lean_import import lower_left_if

                lowered = lower_left_if(self, args, ctx)
                if lowered is not None:
                    return lowered
            name = {
                "WellFounded.Nat.fix": "fixMeasure",
                "WellFounded.Nat.fix_eq": "unfoldMeasure",
                "InvImage": "inverseImage",
                "dite": "dependentIf",
                "Nat.decLe": "decideLe",
                "dite_eq_left_of_eq_true": "leftIfEq",
            }.get(n)
            if name:
                return (name, *(self.term(x, ctx) for x in args)) if args else name
            if (
                n == "Std.le_refl._simp_1"
                and len(args) == 4
                and self.constant(args[0], "Nat")
                and self.constant(args[1], "instLENat")
            ):
                return ("leReflTrue", self.term(args[3], ctx))
        if self.transfer and "affineLT" in self.transfer.m.checker.types:
            if n in ("Nat.le_of_not_lt", "Nat.lt_of_not_le"):
                return (
                    ("geOfNotLt" if n == "Nat.le_of_not_lt" else "ltOfNotGe"),
                    *(self.term(x, ctx) for x in args),
                )
            if (
                n == "LE.le"
                and len(args) == 4
                and self.constant(args[0], "Nat")
                and self.constant(args[1], "instLENat")
            ):
                return ("leNat", *(self.term(x, ctx) for x in args[2:]))
        if self.families is not None and n not in self.known:
            resolved = self.families.resolve(n, h[2])
            if resolved:
                return (
                    (resolved, *(self.term(a, ctx) for a in args)) if args else resolved
                )
        if n in self.helpers and n not in self.known:
            # Generated matcher motives use the actual universe instantiation at the call.
            before = self.us
            self.us = {
                **before,
                **{
                    repr(
                        [
                            "parameter",
                            self.levels[n][j]
                            if n in self.levels
                            else "u_" + str(j + 1),
                        ]
                    ): self.level(u)
                    for j, u in enumerate(h[2])
                },
            }
            try:
                body = self.term(self.helpers[n][1], ())
            finally:
                self.us = before
            return (body, *(self.term(a, ctx) for a in args)) if args else body
        if (
            n == "Nat.add_left_cancel_iff._simp_1"
            and self.transfer
            and "addCancelProp" in self.transfer.m.checker.types
        ):
            return (
                ("addCancelProp", *(self.term(x, ctx) for x in args))
                if args
                else "addCancelProp"
            )
        if (
            n == "eq_self"
            and self.transfer
            and "eqSelfTrue" in self.transfer.m.checker.types
        ):
            return ("eqSelfTrue", *(self.term(x, ctx) for x in args))
        if (
            n in ("LT.lt", "GT.gt")
            and len(args) == 4
            and self.constant(args[0], "Nat")
            and self.constant(args[1], "instLTNat")
        ):
            x, y = [self.term(v, ctx) for v in args[2:]]
            return ("lessN", x, y) if n == "LT.lt" else ("lessN", y, x)
        if (
            n == "HAppend.hAppend"
            and 4 <= len(args) <= 6
            and args[0] == args[1] == args[2]
        ):
            head, as_ = self.spine(args[0])
            f, ins = self.spine(args[3])
            if (
                self.constant(head, "List")
                and len(as_) == 1
                and self.constant(f, "instHAppendOfAppend")
                and len(ins) == 2
                and ins[0] == args[0]
            ):
                inst, aa = self.spine(ins[1])
                if self.constant(inst, "List.instAppend") and aa == as_:
                    op = (
                        "appLU"
                        if any(self.generic(self.level(v)) for v in h[2])
                        else "appL"
                    )
                    return (
                        op,
                        self.term(as_[0], ctx),
                        *(self.term(v, ctx) for v in args[4:]),
                    )
        if n == "ite" and len(args) == 5:
            A, condition, decision, yes, no = args
            hc, cp = self.spine(condition)
            hd, dp = self.spine(decision)
            if self.constant(hc, "Eq") and len(cp) == 3 and dp == cp[1:]:
                pair = (
                    (self.nodes[cp[0]][1], self.nodes[hd][1])
                    if self.nodes[cp[0]][0] == self.nodes[hd][0] == "constant"
                    else None
                )
                op = {
                    ("Bool", "instDecidableEqBool"): "boolEq",
                    ("Nat", "instDecidableEqNat"): "eqb",
                }.get(pair)
                if op:
                    return (
                        "ifBit",
                        self.term(A, ctx),
                        (op, *(self.term(x, ctx) for x in dp)),
                        self.term(yes, ctx),
                        self.term(no, ctx),
                    )
            if (
                self.constant(hc, "LT.lt")
                and len(cp) == 4
                and self.constant(cp[0], "Nat")
                and self.constant(cp[1], "instLTNat")
                and self.constant(hd, "Nat.decLt")
                and cp[2:] == dp
            ):
                return (
                    "ifBit",
                    self.term(A, ctx),
                    ("natLtBit", *(self.term(x, ctx) for x in dp)),
                    self.term(yes, ctx),
                    self.term(no, ctx),
                )
        if n in ("HDiv.hDiv", "HMod.hMod", "HAppend.hAppend") and len(args) == 6:
            domain, dictfn, instance, op = {
                "HDiv.hDiv": ("Nat", "instHDiv", "Nat.instDiv", "divideN"),
                "HMod.hMod": ("Nat", "instHMod", "Nat.instMod", "moduloN"),
                "HAppend.hAppend": (
                    "String",
                    "instHAppendOfAppend",
                    "instAppendString",
                    "wordAppend",
                ),
            }[n]
            fn, ds = self.spine(args[3])
            if (
                all(self.constant(x, domain) for x in args[:3])
                and self.constant(fn, dictfn)
                and len(ds) == 2
                and self.constant(ds[0], domain)
                and self.constant(ds[1], instance)
            ):
                return (op, *(self.term(x, ctx) for x in args[4:]))
        if n == "ToString.toString" and len(args) == 3:
            if self.constant(args[0], "Nat") and self.constant(
                args[1], "instToStringNat"
            ):
                return ("decimalN", self.term(args[2], ctx))
            if self.constant(args[0], "String") and self.constant(
                args[1], "instToStringString"
            ):
                return self.term(args[2], ctx)
        if n == "Bind.bind" and len(args) >= 4 and self.constant(args[0], "Option"):
            head, ds = self.spine(args[1])
            if (
                self.constant(head, "Monad.toBind")
                and len(ds) == 2
                and self.constant(ds[0], "Option")
                and self.constant(ds[1], "instMonadOption")
            ):
                return (
                    "bindOU"
                    if any(self.generic(self.level(u)) for u in h[2])
                    else "bindO",
                    *(self.term(x, ctx) for x in args[2:]),
                )
        if n == "OfNat.ofNat" and len(args) == 3 and self.constant(args[0], "Nat"):
            inst, z = self.spine(args[2])
            if self.constant(inst, "instOfNatNat") and z == [args[1]]:
                return self.term(args[1], ctx)
        if (
            n in ("HAdd.hAdd", "HMul.hMul")
            and 4 <= len(args) <= 6
            and all(self.constant(a, "Nat") for a in args[:3])
        ):
            inst, parts = self.spine(args[3])
            instance, operand, op = (
                ("instHAdd", "instAddNat", "plus")
                if n == "HAdd.hAdd"
                else ("instHMul", "instMulNat", "timesR")
            )
            if (
                self.constant(inst, instance)
                and len(parts) == 2
                and self.constant(parts[0], "Nat")
                and self.constant(parts[1], operand)
            ):
                return (op, *(self.term(a, ctx) for a in args[4:])) if args[4:] else op
        if n == "Pure.pure" and len(args) >= 3 and self.constant(args[0], "Option"):
            p, ds = self.spine(args[1])
            if (
                self.constant(p, "Applicative.toPure")
                and len(ds) == 2
                and self.constant(ds[0], "Option")
            ):
                p2, inner = self.spine(ds[1])
                if (
                    len(inner) == 2
                    and self.constant(inner[0], "Option")
                    and (
                        self.constant(p2, "Alternative.toApplicative")
                        and self.constant(inner[1], "instAlternativeOption")
                        or self.constant(p2, "Monad.toApplicative")
                        and self.constant(inner[1], "instMonadOption")
                    )
                ):
                    return (
                        "someTU"
                        if any(self.generic(self.level(u)) for u in h[2])
                        else "someT",
                        *(self.term(x, ctx) for x in args[2:]),
                    )
        if n in ("Classical.em", "propext", "funext"):
            k = {"Classical.em": "excludedP", "propext": "extP", "funext": "extF"}[n]
            if self.transfer and k in self.transfer.m.checker.types:
                return (k, *(self.term(x, ctx) for x in args)) if args else k
        if self.transfer and self.transfer.cubical:
            if n in ("Quot", "Quot.mk", "Quot.sound"):
                k = {
                    "Quot": "quotient",
                    "Quot.mk": "representative",
                    "Quot.sound": "quotientSound",
                }[n]
                return (k, *(self.term(x, ctx) for x in args)) if args else k
            if n == "Quot.ind" and len(args) >= 4:
                a, r, p, *rest = args
                motive = self.term(p, ctx)
                if not (
                    isinstance(motive, tuple)
                    and motive[0] == "fn"
                    and isinstance(motive[2], tuple)
                    and motive[2][0] == "lessN"
                ):
                    raise Missing(
                        "quotient-propositional-motive",
                        "no checked proposition witness for the source motive",
                    )
                witness = ("fn", motive[1], ("lessIsProp", *motive[2][1:]))
                return (
                    "quotientInd",
                    self.term(a, ctx),
                    self.term(r, ctx),
                    motive,
                    witness,
                    *(self.term(x, ctx) for x in rest),
                )
            if n == "Quot.lift" and len(args) >= 5:
                if not self.constant(args[2], "Nat"):
                    raise Missing(
                        "quotient-target-set", "no checked set witness for the target"
                    )
                a, r, b, *rest = [self.term(x, ctx) for x in args]
                return ("quotientLift", a, r, b, "natSet", *rest)
        if self.transfer and "monadD" in self.transfer.m.checker.types:
            record = {
                "Monad": "monadD",
                "Monad.mk": "monadIntro",
                "Applicative.mk": "appIntro",
                "Functor.mk": "functorIntro",
                "Pure.mk": "pureIntro",
                "Bind.mk": "bindIntro",
                "Seq.mk": "seqIntro",
                "SeqLeft.mk": "seqLIntro",
                "SeqRight.mk": "seqRIntro",
                "Monad.toApplicative": "projectApp",
                "Monad.toBind": "projectBind",
                "Applicative.toPure": "projectPure",
                "Pure.pure": "runPure",
                "Bind.bind": "runBind",
                "Function.const": "constFn",
                "Function.comp": "composeFn",
            }.get(n)
            if record:
                return (record, *(self.term(x, ctx) for x in args)) if args else record
        if n in self.blocked:
            cap, reason = self.blocked[n]
            raise Missing(cap, f"{n} requires {reason}")
        if n not in self.known:
            category = (
                "source-recursor"
                if n.endswith(("brecOn", "below", "recAux", "casesOn", "rec"))
                or ".match_" in n
                else "source-dictionary"
                if n.startswith(("inst", "HAdd", "HMul", "OfNat"))
                else "library-interpretation"
            )
            raise Missing(category, n)
        symbol = self.known[n]
        us = [self.level(u) for u in h[2]]
        if symbol in (
            "nonemptyVector",
            "vectorMatch",
            "vecBelow",
            "vecBrec",
        ) and us != [["succ", "0"]]:
            raise Missing("source-recursor", f"{n} has motive level {us}")
        if symbol in ("appendNil", "appendAssoc") and us and self.generic(us[0]):
            symbol += "U"
        if (
            symbol == "move"
            and len(us) == 2
            and isinstance(us[1], list)
            and us[1][0] == "succ"
            and self.generic(us[1][1])
        ):
            symbol = "moveU"
        if (
            symbol in ("eq", "refl", "sym")
            and us
            and isinstance(us[0], list)
            and us[0][0] == "succ"
            and self.generic(us[0][1])
        ):
            symbol += "U"
        if (
            symbol
            in ("opt", "noneT", "someT", "listT", "nil", "cons", "listLen", "appL")
            and us
            and self.generic(us[0])
        ):
            symbol += "U"
        if n == "List.rec" and len(us) == 2 and self.generic(us[1]):
            symbol = "listRecPU"
        if n == "Option.casesOn" and len(us) == 2 and us[0] == "0":
            symbol = "optCasesU" if self.generic(us[1]) else "optCases"

        if n in ("Nat.rec", "Nat.recAux") and us == [["succ", "0"]]:
            symbol = "rectT"
        if n == "Bool.casesOn" and us == [["succ", "0"]]:
            symbol = "boolCasesT"
        if n == "id" and us == ["0"]:
            symbol = "idP"
        if h[2] == ["0"] and symbol in ("eq", "refl"):
            symbol = {"eq": "peq", "refl": "prefl"}[symbol]
        return (symbol, *(self.term(a, ctx) for a in args)) if args else symbol
