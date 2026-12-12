"""Read the sorted signature and the receiver's explicit axioms before checking the shared proofs."""

from lesson import HERE, source_forms
from lf_replay import Checker
from sources import COURSE
from further_check import check as shared


def check(work):
    forms = source_forms(HERE / "chapters/remaining/mm0-signature.tcalc")
    original = source_forms(COURSE / "MM0/EqualitySharing.mmu")
    pins = {f[1]: f for f in original if f[0] == "axiom"}
    k = Checker("lf")
    names = []
    header = []
    provable = None
    for f in forms:
        kind, n, *rest = f
        if kind == "sort":
            if rest:
                if rest != ["provable"] or provable is not None:
                    raise ValueError("unsupported provability sort")
                provable = n
            k.declare(n, "Type")
            header.append(f)
            continue
        params, *spec = rest
        if len(set(p for p, _ in params)) != len(params):
            raise ValueError("repeated formal")
        if kind == "term":
            body = spec[0]
            returned = (kind, n, tuple((x, s, ()) for x, s in params), (body, ()))
        elif kind == "assume":
            premises, goal = spec
            if "judgment" not in k.types:
                k.declare("judgment", ("->", provable, "Type"))
            body = ("->", *(("judgment", p) for p in premises), ("judgment", goal))
            returned = (
                "axiom",
                n,
                tuple((x, s, ()) for x, s in params),
                premises,
                goal,
            )
            if returned != pins.get(n):
                raise ValueError(f"{n}: receiver has no such grant")
        else:
            raise ValueError(kind)
        ty = ("forall", params, body)
        k.run("formation-" + n, "Type", ty, work)
        k.declare(n, ty)
        header.append(returned)
        names.append(n)
    if header != [f for f in original if f[0] != "theorem"]:
        raise ValueError("MM0 signatures disagree")
    shared(next(HERE.glob("35-*.tcalc")), work, header=header)
    return names
