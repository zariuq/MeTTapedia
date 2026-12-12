"""Preserve constrained Rocq level instances in a separately named cumulative Agda receiver."""

from common import HERE, Missing, save_directory
from lf_replay import Checker, C
from lesson import display, source_forms
from transfer import render
from sources import run, AGDA
import shutil


class TwoLevels(Checker):
    def __init__(self, floors):
        super().__init__("level")
        self.ranks = {C("Prop"): (0, 0, 0)}
        self.types = {}
        self.words = {"N": "Nat"}
        self.names = {}
        # An absent coordinate is zero. Numerals use one plus their universe level.
        for k in (1, 2, 3, 4):
            for a in range(k + 1):
                for b in range(k + 1):
                    if (a and k < floors[0] + a) or (b and k < floors[1] + b):
                        continue
                    rank = (k, a, b)
                    if a and b:
                        continue  # Mixed products require a further joined sort.
                    n = (
                        {1: "Type", 2: "Kind", 3: "Upper"}.get(k, "S4")
                        if not (a or b)
                        else f"R{k}_{a}_{b}"
                    )
                    self.ranks[C(n)] = rank
                    self.names[rank] = n
                    pieces = [self.level("lzero", k - 1)]
                    if a:
                        pieces.append(self.level("u", a - 1))
                    if b:
                        pieces.append(self.level("v", b - 1))
                    self.words[n] = "(Set (" + " ⊔ ".join(pieces) + "))"
        self.sorts = list(self.ranks)
        for t, (k, a, b) in self.ranks.items():
            succ = (k + 1, a + 1 if a else 0, b + 1 if b else 0)
            if succ in self.names:
                self.types[t[1]] = C(self.names[succ])
        self.types["N"] = C("Type")
        self.laws.extend(source_forms(HERE / "compression/levels.tcalc"))

    @staticmethod
    def level(start, n):
        for _ in range(n):
            start = "(lsuc " + start + ")"
        return start

    def level_facts(self):
        return [("rank3", s, *map(str, r)) for s, r in self.ranks.items()] + [
            ("number3", str(i)) for i in range(5)
        ]

    def cast(self, s, node, term, src, dst):
        if (
            src != dst
            and src in self.ranks
            and dst in self.ranks
            and all(a <= b for a, b in zip(self.ranks[src], self.ranks[dst]))
        ):
            k = self.new()
            self.facts.append(("raise-sort", s, k, node, src, dst))
            return k, term, dst
        return super().cast(s, node, term, src, dst)


def check(nodes, entries, counts, name, work):
    q, u, cs = counts.constraints[name]
    if q or u != 2:
        raise Missing("universe-instance", "requires a different level telescope")
    floors = [0, 0]
    for lhs, r, rhs in cs:
        if lhs != "Set" or r not in ("lt", "le") or rhs not in ("u0", "u1"):
            raise Missing(
                "universe-instance", "non-ground level constraint " + str((lhs, r, rhs))
            )
        floors[int(rhs[1:])] = max(floors[int(rhs[1:])], int(r == "lt"))
    v = TwoLevels(floors)
    env = {
        f"u{j}": v.names[(floors[j] + 1, int(j == 0), int(j == 1))] for j in range(2)
    }
    definitions = []
    installed = {}
    sizes = []

    def lower(i, levels, ctx=()):
        op, *xs = nodes[int(i)]
        x = "x" + str(len(ctx))
        if op == "variable":
            return ctx[int(xs[0])]
        if op == "sort":
            if xs[0] == "Set":
                return "Type"
            if (
                xs[0] == "Type"
                and len(xs) > 1
                and len(xs[1]) == 1
                and xs[1][0][1] == "0"
            ):
                return levels[xs[1][0][0]]
        if op in ("lambda", "pi"):
            return (
                "fn" if op == "lambda" else "forall",
                ((x, lower(xs[0], levels, ctx)),),
                lower(xs[1], levels, (x, *ctx)),
            )
        if op == "apply":
            return tuple(lower(k, levels, ctx) for k in xs)
        if op == "inductive" and xs[0] == "Corelib.Init.Datatypes.nat/nat":
            return "N"
        if op == "constant" and xs[0].startswith("CourseOriginal."):
            n = xs[0].split(".")[-1]
            actual = tuple("Type" if l == "Set" else levels[l] for l in xs[1])
            key = (n, actual)
            if key not in installed:
                if n not in entries or counts.constraints.get(n) != (
                    0,
                    len(actual),
                    (),
                ):
                    raise Missing(
                        "universe-instance", "uncertified referenced level scheme"
                    )
                local = {f"u{j}": a for j, a in enumerate(actual)}
                T, B = (lower(k, local, ()) for k in entries[n])
                sizes.append(len(display(B)))
                t, ty = v.run(n, T, B, work)
                word = "decl" + str(len(installed))
                definitions.extend(
                    [
                        word + " : " + render(ty, v.words, "agda"),
                        word + " = " + render(t, v.words, "agda"),
                    ]
                )
                v.types[word] = ty
                v.defs[word] = t
                v.words[word] = word
                installed[key] = word
            return installed[key]
        raise Missing("universe-instance", f"{op} in cumulative import")

    T, B = (lower(i, env) for i in entries[name])
    t, ty = v.run(name, T, B, work)
    source = [
        "{-# OPTIONS --without-K --cumulativity #-}",
        "module Returned where",
        "open import Agda.Primitive",
        "open import Agda.Builtin.Nat",
        "module Result (u v : Level) where",
        *["  " + s for s in definitions],
        "  result : " + render(ty, v.words, "agda"),
        "  result = " + render(t, v.words, "agda"),
    ]
    path = work / "Returned.agda"
    path.write_text("\n".join(source) + "\n")
    run([AGDA, "--no-libraries", "-i", work, path], work)
    folder = save_directory(name)
    if folder:
        folder = folder / "agda-cumulative"
        folder.mkdir(exist_ok=True)
        for f in (path, work / "lesson.tcalc"):
            shutil.copyfile(f, folder / f.name)
    return len(display(B)) + sum(sizes)
