"""Insert independently typed native readbacks in the original declaration order."""

import re
from sources import COURSE, run
from equational_chapter import Leaf, inside
from lean_data import numerals


def masked(source):
    out = list(source)
    depth = i = 0
    while i < len(source):
        if source.startswith("(*", i):
            depth += 1
            out[i : i + 2] = "  "
            i += 2
        elif depth and source.startswith("*)", i):
            depth -= 1
            out[i : i + 2] = "  "
            i += 2
        else:
            if depth and out[i] != "\n":
                out[i] = " "
            i += 1
    if depth:
        raise ValueError("unclosed source comment")
    return "".join(out)


class Chapter:
    def __init__(self, path):
        self.path = path
        self.source = (COURSE / path).read_text()
        self.clean = masked(self.source)
        self.edits = []
        self.names = []
        self.helpers = ""

    def add(self, name, statement, proof, original_proof=None, compare_value=False):
        m = re.search(
            r"^(Lemma|Theorem|Corollary|Example|Definition) " + re.escape(name) + r"(?![\w'])",
            self.clean,
            re.M,
        )
        if not m:
            raise ValueError(f"{self.path}: unknown statement {name}")
        start = m.start()
        stop = re.search(r"\.(?=\s|$)", self.clean[m.end() :]).start() + m.end()
        assign = self.clean.find(":=", m.end(), stop)
        if assign >= 0:
            end = stop + 1
            header = self.source[start:assign].rstrip() + "."
        else:
            close = re.search(r"\b(Qed|Defined)\s*\.", self.clean[stop + 1 :])
            if not close:
                raise ValueError(f"unclosed proof of {name}")
            end = stop + 1 + close.end()
            header = self.source[start : stop + 1]
        finish = "Defined." if m[1] == "Definition" else "Qed."
        n = "native_" + name
        use = original_proof or "exact " + n + "."
        replacement = f"Definition {n} : {statement}.\nProof. {proof} {finish}\n{header}\nProof. {use} {finish}"
        if compare_value:
            replacement = (
                self.source[start:end]
                + f"\nDefinition {n} : {statement}.\nProof. {proof} Defined.\n"
                + f"Definition body_agrees_{name} : @{n} = @{name} := eq_refl."
            )
        self.edits.append((start, end, self.helpers + replacement))
        self.helpers = ""
        self.names.append(name)

    def compare_decisions(self, name, checks):
        # Keep the source implementation available while the rest of the
        # chapter executes the returned definition under its original name.
        index = next(
            i for i, (_, _, v) in enumerate(self.edits) if f"Definition native_{name} :" in v
        )
        start, end, new = self.edits[index]
        ref = self.source[start:end].replace(
            "Definition " + name, "Definition reference_" + name, 1
        )
        self.edits[index] = (start, end, ref + "\n" + new + "\n" + checks + "\n")

    def compare_definition(self, name, code, alias):
        m = re.search(
            r"^(?:Fixpoint|Definition) " + re.escape(name) + r"(?![\w'])", self.clean, re.M
        )
        if not m:
            raise ValueError(name)
        stop = m.end() + re.search(r"\.(?=\s|$)", self.clean[m.end() :]).end()
        code = f"\n{code}\nDefinition body_agrees_{name} : @{alias} = @{name} := eq_refl.\n"
        self.edits.append((stop, stop, code))
        self.names.append(name)

    def verify(self, work):
        output = self.source
        for start, end, body in sorted(self.edits, reverse=True):
            output = output[:start] + body + output[end:]
        f = work / "Returned.v"
        audit = "\n" + "\n".join(f"Print Assumptions {n}." for n in self.names) + "\n"
        f.write_text(output + audit)
        actual = run(["rocq", "c", f], work)
        original = work / "OriginalChapter.v"
        original.write_text(self.source + audit)
        expected = run(["rocq", "c", original], work)

        def dependencies(text):
            reports = re.split(r"^(Closed under the global context|Axioms:)\s*$", text, flags=re.M)
            return [
                ("closed", "") if heading.startswith("Closed") else ("axioms", body.strip())
                for heading, body in zip(reports[1::2], reports[2::2])
            ]

        if dependencies(actual) != dependencies(expected) or len(dependencies(actual)) != len(
            self.names
        ):
            raise ValueError(f"{self.path}: returned and original assumption reports differ")
        return actual


class Equations:
    def __init__(self, chapter, custom=False):
        self.chapter = chapter
        self.custom = custom
        self.typeargs = {}
        self.ops = dict(
            zero="O",
            s="S",
            plus="plus" if custom else "Nat.add",
            append="app",
            len="length",
            rev="rev'",
            not_="negb",
            some="Some",
            ap="",
            comp="compose",
            sum="(fold_right Nat.add 0)",
        )
        self.ops["not"] = "negb"
        self.ops["nil"] = "(@nil A)"
        self.ops["comp"] = "(fun g f x => g (f x))"
        self.ops["compareNat"] = "nat_eqb"

    def term(self, t):
        if isinstance(t, str):
            return self.ops.get(t, t)
        op, *xs = t
        if op == "comp":
            return f"(fun arg => {self.term(xs[0])} ({self.term(xs[1])} arg))"
        return "(" + " ".join([self.ops.get(op, op), *map(self.term, xs)]) + ")"

    def move(self, change):
        eq = change.rule
        if eq.name == "compare-ss":
            p = "(nat_eqb_ss _ _)"
        elif eq.kind == "def":
            p = "eq_refl"
        elif eq.kind == "ih":
            p = eq.name
        else:
            p = (
                "("
                + eq.name.replace("-", "_")
                + " "
                + " ".join([*self.typeargs[eq.name], *map(self.term, change.args)])
                + ")"
            )
        if change.reversed:
            p = f"(eq_sym {p})"
        if change.position and (eq.kind != "def" or eq.name == "compare-ss"):
            context = inside(change.before, change.position, "hole")
            p = f"(f_equal (fun hole => {self.term(context)}) {p})"
        return f"({p} : {self.term(change.before)} = {self.term(change.after)})"

    def path(self, steps):
        steps = [
            step for step in steps if step.rule.kind != "def" or step.rule.name == "compare-ss"
        ]
        if not steps:
            return "eq_refl"
        out = self.move(steps[-1])
        for step in reversed(steps[:-1]):
            out = f"(eq_trans {self.move(step)} {out})"
        return out

    def script(self, tree, params):
        if isinstance(tree, Leaf):
            return f"exact (eq_trans {self.path(tree.left)} (eq_sym {self.path(tree.right)}))."
        patterns = []
        arms = []
        for ctor, vals, sub in tree.arms:
            pat = []
            for i, v in enumerate(vals):
                pat.append(v)
                if tree.induct and ((ctor == "s" and i == 0) or (ctor == "cons" and i == 1)):
                    pat.append("ih" + str(i))
            patterns.append(" ".join(pat))
            arms.append("{ " + self.script(sub, params) + " }")
        op = "induction" if tree.induct else "destruct"
        return f"{op} {tree.var} as [" + " | ".join(patterns) + "].\n" + "\n".join(arms)

    def add(self, form, tree):
        _, name, params, (_, a, b), _ = form
        types = {
            "List": "list A",
            "Pair": "prod A B",
            "Element": "A",
            "Left": "A",
            "Right": "B",
            "Nat": "nat",
            "Bool": "bool",
            "Fn": "A -> B",
            "FnB": "B -> C",
            "ListB": "list B",
        }
        sorts = {s for _, s in params}
        universals = ["A"] if sorts & {"Element", "List", "Pair", "Fn", "ListB"} else []
        if sorts & {"Fn", "FnB", "Pair", "ListB"}:
            universals.append("B")
        if "FnB" in sorts:
            universals.append("C")
        self.typeargs[name] = universals
        self.ops["nil"] = (
            "nil" if "Fn" in sorts else "(@nil A)" if "A" in universals else "(@nil nat)"
        )
        ctx = [f"({v} : Type)" for v in universals] + [f"({x} : {types[t]})" for x, t in params]
        stmt = (
            ("forall " + " ".join(ctx) + ", " if ctx else "")
            + self.term(numerals(a))
            + " = "
            + self.term(numerals(b))
        )
        names = [*universals, *(v for v, _ in params)]
        pre = "intros " + " ".join(names) + ". " if names else ""
        if name in ("add-zero", "add-succ"):
            self.chapter.helpers += f"Lemma {name.replace('-', '_')} : {stmt}. Proof. {pre + self.script(tree, params)} Qed.\n"
        else:
            self.chapter.add(name, stmt, pre + self.script(tree, params))
