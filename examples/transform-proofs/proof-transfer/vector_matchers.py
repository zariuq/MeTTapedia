"""License a compiler-generated matcher by its source constructor equations."""

from common import COURSE, LEAN_ROOT, run


def certified_matchers(path, nodes, helpers, families, work):
    result = {}
    for family in ("ICL06.Vec", "PVLean.Vec"):
        if family not in families:
            continue
        for n, (ty, _) in helpers.items():
            if ".match_" not in n or not n.startswith(family + "."):
                continue
            i = ty
            arity = 0
            while nodes[i][0] == "pi":
                arity += 1
                i = nodes[i][2]
            if arity not in (5, 6):
                continue
            vec = family
            ctor = "@" + vec + ".cons"
            nil = "@" + vec + ".nil"
            if arity == 5:
                equation = f"""example (A : Type) (n : Nat) (P : {vec} A (n+1) → Sort u)
                  (branch : ∀ a xs, P ({ctor} A n a xs)) (x : A) (tail : {vec} A n) :
                  @{n}.{{u}} A n P ({ctor} A n x tail) branch = branch x tail := rfl"""
                tag = "nonemptyVector"
            else:
                ctx = f"""(A : Type) (P : ∀ n, {vec} A n → Sort u) (base : Unit → P 0 ({nil} A))
                  (branch : ∀ k a xs, P (k+1) ({ctor} A k a xs))"""
                equation = f"""example {ctx} : @{n}.{{u}} A P 0 ({nil} A) base branch = base () := rfl
example {ctx} (k : Nat) (x : A) (xs : {vec} A k) :
  @{n}.{{u}} A P (k+1) ({ctor} A k x xs) base branch = branch k x xs := rfl"""
                tag = "vectorMatch"
            src = work / "MatcherEquations.lean"
            src.write_text(
                (COURSE / path).read_text()
                + "\nnamespace TransferMatcherCheck\nuniverse u\n"
                + equation
                + "\nend TransferMatcherCheck\n"
            )
            try:
                run(["lean", src], LEAN_ROOT)
            except ValueError as ex:
                if "error" not in str(ex):
                    raise
                continue
            result[n] = tag
    return result
