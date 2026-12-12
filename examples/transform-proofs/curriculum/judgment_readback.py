"""Read back the checked branch tree against the original Rocq inductives."""
import re

from judgment_check import LIB, variables, replace, match_pattern
from sources import COURSE, run


def ident(s):
    return s.removeprefix("?~").removeprefix("?").removeprefix("rigid-").replace("-", "_").replace(":", "_")


class Readback:
    def __init__(self, course, source):
        self.c = course
        self.bool = source.startswith("PV03")
        self.nd = source.startswith("ICL")
        self.imp = source.startswith("PV02")
        cutoff = "Lemma bool_canonical" if self.bool else (
            "Lemma canonical_arrow" if source.startswith("PV04") else "Lemma update_eq")
        if self.nd:
            cutoff = "Theorem nd_sound" if source.startswith("ICL13") else "Lemma nd_mono"
        raw = (COURSE / ("Coq" if self.nd else "ProgramVerification/CoqPLF") / source).read_text()
        if self.imp:
            cutoff = "Lemma eqb_refl"
        self.original = raw
        self.blocks = [raw.split(cutoff)[0], "From Stdlib Require Import Arith."]
        if not self.bool and not self.nd and not self.imp:
            self.blocks.append((LIB / "stlc-readback.v").read_text())
            self.blocks.append("Definition entry (G : context) (x : nat) (T : ty) := G x = Some T.")
        self.names = dict(typed="has_type", ext="update", arrow="TArrow", var="Var",
                          abs="Abs", app="App", base="TBase", falsehood="False", incl="included", Bool="TBool",
                          Nat="TNat", true="ttrue", false="tfalse", zero="tzero", succ="tsucc",
                          pred="tpred", iszero="tiszero", left="or_introl", right="or_intror")
        self.names["if"] = "tif"
        if source.startswith("PV05"):
            # afi is declared after the map lemmas in the source.
            start = raw.index("Inductive afi")
            self.blocks.append(raw[start:raw.index("Lemma context_invariance", start)])
            self.blocks.append((LIB / "free-readback.v").read_text())
            self.names["some"] = "Some"

        if not self.nd and not self.imp:
            self.blocks.append(r"Definition ready t := value t \/ exists u, step t u. "
                "Definition done t (v : value t) : ready t := or_introl v. "
                "Definition moves t u (h : step t u) : ready t := or_intror (ex_intro _ u h).")
        if self.imp:
            self.blocks.append(raw[raw.index("Definition assertion"):raw.index("Theorem hoare_skip")])
            self.blocks.append((LIB / "imp-readback.v").read_text())
            self.names.update(zero="O", s="S", eqb="Nat.eqb", put="update", aval="aeval", bval="beval",
                              skip="CSkip", asgn="CAsgn", seq="CSeq", cond="CIf", loop="CWhile",
                              exec="ceval", num="ANum", var="AVar", plus="APlus", triple="hoare",
                              true="true", false="false")
        if self.nd:
            self.names.update(imp="Imp", bot="Bot", member="In", incl="incl",
                              nil="nil", cons="cons", there="in_cons", here="in_eq")
            self.blocks.append("Definition use_incl (G D:list form) (a:form) (H:incl G D) (p:In a G) : In a D := H a p.")
            if source.startswith("ICL13"):
                self.blocks.append("Definition truth (v:nat->bool) a := eval v a = true. "
                    "Definition use_models v G a (H:models v G) (p:In a G) : truth v a := H a p.")

        self.names.update((n, "native_" + ident(n)) for n in self.c.theorems)

    def term(self, t):
        if isinstance(t, str):
            return self.names.get(t, ident(t))
        op, *args = t
        if op == "eigen":
            return ident("?~field:" + ":".join(args))
        if op == "exists":
            return f"(exists {ident(args[0])}, {self.term(args[1])})"
        if op in ("eq", "different"):
            return f"({self.term(args[0])} {'=' if op == 'eq' else '<>'} {self.term(args[1])})"
        return "(" + " ".join(self.term(x) for x in t) + ")"

    def free(self, t):
        if isinstance(t, tuple):
            if t and t[0] == "exists":
                return self.free(t[2]) - {t[1]}
            return set().union(*(self.free(x) for x in t))
        return variables(t)

    def binder(self, vars):
        types = {"Ty": "ty", "Name": "nat", "Tm": "tm", "Ctx": "list form" if self.nd else "context",
                 "Form": "form", "Val": "nat -> bool", "Opt": "option ty", "N":"nat", "Bit":"bool", "State":"state", "Cmd":"com",
                 "Exp":"aexp", "Test":"bexp", "Assertion":"assertion"}
        names = [f"({ident(x)} : {types[self.c.sorts[x]]})" if x in self.c.sorts else ident(x) for x in sorted(vars)]
        return "forall " + " ".join(names) + ", " if vars else ""

    def local_ih(self, sc, major, j):
        env = match_pattern(sc.premises[major][1], j)
        if env is None:
            raise ValueError("the recursive premise does not instantiate the major judgment")
        parts = [replace(v, env) for i, (_, v) in enumerate(sc.premises) if i != major]
        parts.append(replace(sc.conclusion, env))
        generalized = variables(tuple(parts)) - variables(j)
        return self.binder(generalized) + " -> ".join(map(self.term, parts))

    def apply(self, name, children):
        cmd = "eapply " + self.names.get(name, ident(name))
        return cmd + ("; [" + " | ".join(children) + "]" if children else "")

    def leaf(self, br, p):
        expected = self.term(self.c.evidence[p])
        return f"(refine (_ : {expected}); {self.step(br, p)})"

    def step(self, br, p):
        t, children = self.c.expressions[p]
        if isinstance(t, str):
            return "exact h_" + ident(t)
        if t[0] == "refl":
            return "reflexivity"
        if t[0] == "map":
            q = replace(t[1], br.aliases)
            key = "freshkey" if q[0] == "incl" else self.term(
                replace(t[2], br.aliases) if q == "falsehood" or q[0] == "eq" else q[2])
            intro = "unfold included; intros freshkey fresht Hentry; " if q[0] == "incl" else ""
            return "(" + intro + "try unfold lookup in *; unfold entry in *; at_key " + key + ")"
        op = t[0]
        if op == "ih":
            # Use the same recursive premise that Transform recorded.
            args = t[2:] if len(t)>1 and isinstance(t[1],tuple) and t[1][0]=="at" else t[1:]
            major = self.current_major
            op = "ih_" + ident(args[major])
            children = children[:major] + children[major + 1:]
        methods = [self.leaf(br, x) for x in children]
        return "(" + self.apply(op, methods) + ")"

    def subproof(self, c):
        br, goal, *_ = self.c.nodes[c]
        vs = sorted(self.free((goal, tuple(br.local.values()))))
        args = " ".join(map(ident, vs))
        return f"eapply ({c} {args}); eassumption"

    def node(self, s):
        br, goal, how, children, sc, major = self.c.nodes[s]
        structured = isinstance(how, tuple) and how[0] in ("cases", "invert", "names", "witness", "introduce", "have", "absurd")
        if structured:
            for _, c in children:
                self.node(c)
        self.current_major = major
        vs = self.free((goal, tuple(br.local.values())))
        names = [ident(v) for v in sorted(vs)]
        locals_ = list(br.local)
        if s not in self.c.claims and major is not None:
            eliminated = sc.premises[major][0]
            locals_.remove(eliminated)
            locals_.append(eliminated)
        hypotheses = [self.term(br.local[h]) for h in locals_]
        names.extend("h_" + ident(h) for h in locals_)
        for k in sorted(br.smaller):
            hypotheses.append("(" + self.local_ih(sc, major, br.local[k]) + ")")
            names.append("ih_" + ident(k))
        statement = self.binder(vs) + " -> ".join([*hypotheses, self.term(goal)])
        lines = [f"Lemma {s} : {statement}.", "Proof."]
        if names:
            lines.append("intros " + " ".join(names) + ".")
        if not structured:
            p = children[0][1]
            if p not in self.c.evidence:
                raise ValueError(f"missing Transform evidence for {s}")
            lines.append(self.leaf(br, p) + ".")
        elif how[0] == "absurd":
            lines.append("exfalso. " + self.subproof(children[0][1]) + ".")
        elif how[0] == "have":
            (h, first), (_, rest) = children
            j = self.term(replace(how[1][1], br.aliases))
            lines.append(f"assert (h_{ident(h)} : {j}) by ({self.subproof(first)}).")
            lines.append(self.subproof(rest) + ".")
        elif how[0] == "introduce":
            fields, c = children[0]
            args = [*(ident(x) for x in fields), *("h_" + ident(h) for h in how[2])]
            lines.append("intros " + " ".join(args) + f". {self.subproof(c)}.")
        elif how[0] == "witness":
            lines.append(f"exists {self.term(replace(how[1], br.aliases))}. {self.subproof(children[0][1])}.")
        else:
            ctors = []
            if how[0] == "names":
                x, y = [self.term(replace(k, br.aliases)) for k in how[1:3]]
                lines.append(f"destruct (Nat.eq_dec {x} {y}); subst.")
            else:
                h = how[1]
                ctors = list(self.c.families[br.local[h][0]])
                if s in self.c.claims and major is not None:
                    rest = ["h_" + ident(k) for k in br.local if k != h]
                    other = vs - self.free(br.local[h])
                    if rest:
                        lines.append("revert " + " ".join(rest) + ".")
                    if other:
                        lines.append("revert " + " ".join(map(ident, sorted(other))) + ".")
                    fixed = [t for t in br.local[h][1:] if not self.free(t)]
                    eqs = []
                    for i, t in enumerate(fixed):
                        v, e = f"fixedIndex{i}", f"indexEquation{i}"
                        lines.append(f"remember {self.term(t)} as {v} eqn:{e} in h_{ident(h)}.")
                        eqs.append(e)
                    if eqs:
                        lines.append("revert " + " ".join(eqs) + ".")
                    lines.append("induction h_" + ident(h) + "; intros" + ("; subst" if eqs else "") + ".")
                elif br.local[h][0] == "contains":
                    lines.append(f"destruct h_{ident(h)} as [? ?].")
                elif br.local[h][0] == "ready":
                    lines.append(f"destruct h_{ident(h)} as [? | [? ?]].")
                elif self.nd and br.local[h][0] == "member":
                    lines.append(f"simpl in h_{ident(h)}; destruct h_{ident(h)}; subst.")
                else:
                    lines.append("inversion h_" + ident(h) + "; subst.")
            if children:
                using = " using " + ", ".join(self.names.get(c, ident(c)) for c in ctors) if ctors else ""
                choices = []
                indexed = s in self.c.claims and major is not None and [ctor for ctor,_ in children] == ctors
                arms = []
                for ctor, c in children:
                    if indexed:
                        using = " using " + self.names.get(ctor,ident(ctor))
                        choices = []
                    sub_br, sub_goal, *_ = self.c.nodes[c]
                    sub_vars = sorted(self.free((sub_goal, tuple(sub_br.local.values()))))
                    # Refinement renames constructor fields. Reuse an incoming
                    # variable when both branches give the same author name to it.
                    inherited = {value: br.aliases[k] for k, value in sub_br.aliases.items()
                                 if k in br.aliases and br.aliases[k] in vs and isinstance(value, str)}
                    specific = " ".join(ident(x) if x in vs else ident(inherited[x]) if x in inherited else "_"
                                        for x in sub_vars)
                    choices.append(f"solve [eapply ({c} {specific}); eauto 6{using}]")
                    args = " ".join(ident(x) if x in vs else "_" for x in sub_vars)
                    choices.append(f"solve [eapply ({c} {args}); eauto 6{using}]")
                    choices.append(f"solve [eapply {c}; eauto 6{using}]")
                    if indexed:
                        arms.append("first [" + " | ".join(choices) + "]")
                if indexed:
                    lines.extend("{ " + arm + ". }" for arm in arms)
                else:
                    lines.append("all: first [" + " | ".join(choices) + "].")
        self.blocks.append("\n".join([*lines, "Qed."]))
        if s in self.c.claims:
            self.blocks.append(f"Definition {self.names[self.c.claims[s][0]]} := {s}.")

    def check(self, work, originals=None):
        for root in self.c.theorems.values():
            self.node(root)
        if originals and not self.nd:
            actual = set(re.findall(r"^(?:Theorem|Lemma|Example) ([\w']+)", self.original, re.M))
            if actual != set(originals.values()):
                raise ValueError(f"source/native theorem inventory disagrees: {actual ^ set(originals.values())}")
        for local, original in (originals or {}).items():
            declaration = re.search(r"^(?:Theorem|Lemma|Example) " + re.escape(original) + r"\s*:(.*?)\.\s*Proof\.", self.original, re.M | re.S)
            if not declaration:
                raise ValueError(f"source statement missing for {original}")
            finish = "eauto using formed" if self.imp else "eassumption"
            self.blocks.append(f"Lemma {original} : {declaration[1]}.\nProof. intros. eapply {self.names[local]}; {finish}. Qed.")
        file = work / "Returned.v"
        file.write_text("\n\n".join(self.blocks) + "\n")
        audits = "\n".join(f"Print Assumptions {self.names[name]}." for name in self.c.theorems)
        with file.open("a") as out:
            out.write(audits + "\n")
        result = run(["rocq", "c", file], work)
        if result.count("Closed under the global context") != len(self.c.theorems):
            raise ValueError("an expected closed Rocq proof has external assumptions: " + result[-500:])
        return "\n\n".join(self.blocks)
