from lesson import HERE, native, roots


def packages(ch, forms, work):
    # Both families check the payload against the key. An equality witness
    # stores its index, so a different numeral cannot be used as evidence.
    packages = {}
    for f in forms:
        if f[0] == "package":
            _, name, g, how = f
            fs, _ = native([("prove", name, g, how)], work, [HERE / "structural.tcalc"])
            actual, p = roots(fs)[name]
            if actual != g or p[0] != "witness" or p[2] != "refl":
                raise ValueError(f)
            _, v, _, (_, body, n) = g
            if body != ("+", v, v):
                raise ValueError(body)
            ch.add(
                name,
                "{x : nat | x+x=" + n + "}",
                f"exact (exist _ {p[1]} eq_refl).",
                compare_value=True,
            )
            packages[name] = ("sig", p[1])
        elif f[0] == "view-decision":
            from definition_chapter import checked_program

            _, name, decider = f
            if ("decider", decider, "Nat") not in forms:
                raise ValueError("the Boolean view requires a checked decision")
            plan = ("program", name, "decision-bit", (("h", "SumProof"),), "Bool", ("h",))
            tree, bodies = checked_program(plan, work)
            arms = " ".join("| " + k + " _ => " + bodies[leaf] for k, _, leaf in tree.alternatives)
            alias = "CourseBody_" + name
            statement = f"Definition {alias} (x y:nat) := match {decider} x y with {arms} end."
            ch.compare_definition(name, statement, alias)
        elif f[0] == "record-projection":
            _, name, field = f
            rec = ("pack", "x", "h")
            ctx = [
                ("inspect-record", rec, "A", "P"),
                ("select-field", field),
                ("field-type", "x", "A"),
            ]

            def trial(index):
                facts, _ = native(
                    [*ctx, ("field-type", "h", ("at-index", "P", index))],
                    work,
                    [HERE / "dependent-record.tcalc"],
                )
                return [a for a in facts if a[:3] == ("projection", field, rec)]

            (receipt,) = trial("x")
            if trial("other"):
                raise ValueError("projection accepted a certificate at a different index")
            alias = "CourseBody_" + name
            typ = {"A": "A", ("at-index", "P", "x"): "P (sig_val s)"}[receipt[4]]
            statement = f"Definition {alias} {{A:Type}} {{P:A->Prop}} (s:{{x:A | P x}}) : {typ} := match s with exist _ x h => {receipt[3]} end."
            ch.compare_definition(name, statement, alias)
        elif f[0] == "dependent-data":
            _, name, fam, body = f
            if (
                fam != ("family-if", "Nat", "Bool")
                or body[0] != "pair"
                or not (body[2].isdecimal() or body[2] in ("true", "false"))
            ):
                raise ValueError(f)
            _, k, v = body
            evidence, _ = native(
                [
                    ("payload", k, v),
                    ("shape", "true", "Nat"),
                    ("shape", "false", "Bool"),
                    ("literal", v, "Nat") if v.isdecimal() else ("literal", v, "Bool"),
                    (
                        "rule",
                        "check-pair",
                        (
                            "read",
                            ("payload", "$k", "$v"),
                            ("shape", "$k", "$t"),
                            ("literal", "$v", "$t"),
                        ),
                        ("make", ("checked-pair", "$k", "$v")),
                    ),
                ],
                work,
            )
            if ("checked-pair", k, v) not in evidence:
                raise ValueError("dependent package refused")
            ch.add(
                name,
                "{b : bool & if b then nat else bool}",
                f"exact (existT _ {k} {v}).",
                compare_value=True,
            )
            packages[name] = ("sigT", k, v)
        elif f[0] == "project":
            _, name, field, ref, value = f
            coqname = {"value": "sig_val", "first": "projT1", "second": "projT2"}[field]
            theory = [
                (
                    "rule",
                    "sig-value",
                    ("read", ("take-field", "value", ("sig", "$v"))),
                    ("make", ("got", "$v")),
                ),
                (
                    "rule",
                    "pair-first",
                    ("read", ("take-field", "first", ("sigT", "$k", "$v"))),
                    ("make", ("got", "$k")),
                ),
                (
                    "rule",
                    "pair-second",
                    ("read", ("take-field", "second", ("sigT", "$k", "$v"))),
                    ("make", ("got", "$v")),
                ),
            ]
            fs, _ = native([*theory, ("take-field", field, packages[ref])], work)
            if ("got", value) not in fs:
                raise ValueError("incorrect projection")
            ch.add(name, f"{coqname} {ref} = {value}", "reflexivity.")
