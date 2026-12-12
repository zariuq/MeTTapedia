"""Edit the introductory exercises without editing their source-comparison gates."""

from lesson import HERE, source_forms, native, display


def practice(path, number, work):
    if number in {"39", "40", "41", "42"}:
        from judgment_lessons import exercise
        try:
            print(exercise(number, path, work, pinned=False)[1])
            return True
        except (ValueError, KeyError) as error:
            print(error)
            return False
    data = source_forms(path)
    if number == "01":
        libs, extra = [], [("allows", "symmetric-equality")]
        allowed = {"given", "premise", "prove"}
    elif number in {"02", "03", "05", "07", "08", "09", "10", "17", "32", "37"}:
        libs, extra = [HERE / "structural.tcalc"], []
        allowed = {"given", "prove"}
        if number == "02":
            libs.extend([HERE / "omega.tcalc", HERE / "addition.tcalc"])
            extra.extend(("licensed", k) for k in ("nat_0", "nat_ordsucc", "nat_ind"))
            allowed.add("lemma")
        if number == "10":
            libs.append(HERE / "unification.tcalc")
            allowed.add("unify")
    elif number in {"04", "06", "11", "20"}:
        libs, extra = [HERE / "logic.tcalc"], []
        allowed = {"claim", "prop"}
    else:
        raise ValueError(
            "interactive editing supports the equality, structural and constructive-logic lessons; "
            "the other rungs use the pinned positive/refusal tests"
        )
    for f in data:
        if not isinstance(f, tuple) or not f or f[0] not in allowed:
            raise ValueError(f"{display(f)} is not an author declaration for rung {number}")
    requests = [f for f in data if f[0] in ("prove", "claim", "lemma", "unify")]
    if not requests or len({f[1] for f in requests}) != len(requests):
        raise ValueError("give each exercise its own name")
    facts, steps = native([*data, *extra], work, libs, True)
    accepted = True
    for f in requests:
        if f[0] == "unify":
            results = [t[2:] for t in facts if t[:2] == ("solved", f[1])]
        else:
            goal = f[2][2] if f[0] == "lemma" else f[2]
            results = [t[3] for t in facts if t[:3] == ("proved", f[1], goal)]
        if results:
            print(f"{f[1]} ✓", "; ".join(display(t) for t in results))
        else:
            accepted = False
            print(f"{f[1]} — no proof at the fixed point")
            for t in facts:
                if t[:2] == ("judgment", f[1]) and t[2] in ("base", "step"):
                    print(f"  {t[2]}: {display(t[3])} = {display(t[4])}")
    print(f"{steps} firings")
    return accepted
