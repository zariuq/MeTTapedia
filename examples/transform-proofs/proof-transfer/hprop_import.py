"""Interpret explicit Lean proposition parameters as Cubical hProps, including their witnesses."""


def interpret(term, ctx=None, as_type=True):
    ctx = {} if ctx is None else ctx

    def val(t):
        return interpret(t, ctx, False)

    def typ(t):
        return interpret(t, ctx, True)

    if term == "Prop":
        return "smallProp"
    if isinstance(term, str):
        return ("carrier", term) if as_type and ctx.get(term) == "Prop" else term
    h, *args = term
    if h in ("forall", "fn"):
        binders, body = args
        env = ctx.copy()
        out = []
        for x, t in binders:
            out.append((x, interpret(t, env, True)))
            env[x] = t
        return (h, tuple(out), interpret(body, env, h == "forall"))
    if h == "->":
        return ("->", *(typ(x) for x in args))
    if h == "peq":
        return ("eq", ("carrier", val(args[0])), *(val(x) for x in args[1:]))
    if h == "prefl":
        return ("refl", ("carrier", val(args[0])), val(args[1]))
    if h in ("eq", "refl"):
        return (
            h + "Higher" if args[0] == "Prop" else h,
            typ(args[0]),
            *(val(x) for x in args[1:]),
        )
    names = {
        "iffP": "codeIff",
        "extP": "codeExt",
        "Sub": "subset",
        "subPair": "withProof",
    }
    if isinstance(h, str) and h in names:
        return (names[h], *(val(x) for x in args))
    result = (val(h), *(val(x) for x in args))
    if isinstance(h, str) and as_type:
        signature = ctx.get(h)
        for _ in args:
            if isinstance(signature, tuple) and signature[0] == "forall":
                signature = signature[2]
            elif isinstance(signature, tuple) and signature[0] == "->":
                signature = signature[-1]
            else:
                break
        else:
            if signature == "Prop":
                return ("carrier", result)
    return result
