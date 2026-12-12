from judgment_check import Course
from judgment_readback import Readback, ident
from lesson import HERE, source_forms


from equational_chapter import Algebra


class ComputingCourse(Course):
    def __init__(self, sig, lists=False):
        super().__init__(sig)
        defs = source_forms(HERE / "chapters/elementary-equations.tcalc")
        if lists:
            defs = [x for x in defs if x[:2] not in (("def", "map-cons"), ("def", "map-nil"))]
            defs.extend(
                [
                    ("head", "consB", "2"),
                    (
                        "def",
                        "map-cons",
                        ("map", "?f", ("cons", "?x", "?xs")),
                        ("consB", ("ap", "?f", "?x"), ("map", "?f", "?xs")),
                    ),
                    ("def", "map-nil", ("map", "?f", "nil"), "nilB"),
                ]
            )
        self.algebra = Algebra(defs, typed=False)
        self.atoms.extend(source_forms(HERE / "algebra.tcalc"))
        self.atoms.extend(self.algebra.forms)
        self.algebra.forms = self.atoms
        self.atoms.extend(source_forms(HERE / "chapters/conversion-replay.tcalc"))
        self.atoms.extend(
            ("equality-family", k) for k in ("sameN", "sameA", "sameB") if k in self.symbols
        )

    def expression(self, s, br, t):
        if isinstance(t, tuple) and t[0] == "conversion":
            p = self.fresh("conversion")
            a, b = self.resolve(t[-2:], br)
            rel = t[1] if len(t) == 4 else "sameN"
            from judgment_sorts import check_sorts

            check_sorts([(rel, a, b)], self.symbols, self.sorts)
            self.algebra.leaf(p, ("=", a, b), [])
            self.atoms.append(("request-conversion", s, p, rel, a, b))
            self.expressions[p] = (t, [])
            return p
        return super().expression(s, br, t)


class FamilyReader(Readback):
    def __init__(self, c, n):
        self.c = c
        self.nd = self.bool = self.imp = False
        self.blocks = []
        self.names = dict(
            zero="O",
            s="S",
            falsehood="False",
            sameBit="(@eq bool)",
            sameN="(@eq nat)",
            plus="Nat.add",
            **{"bit-refl": "eq_refl", "nat-refl": "eq_refl"},
        )
        self.names.update((n, "checked_" + ident(n)) for n in c.theorems)

    def binder(self, vs):
        types = {
            "Predicate": "nat -> Prop",
            "N": "nat",
            "Bit": "bool",
            "EA": "A",
            "EB": "B",
            "LA": "list A",
            "LB": "list B",
            "Fn": "A -> B",
        }
        names = [
            f"({ident(x)} : {types[self.c.sorts[x]]})" if x in self.c.sorts else ident(x)
            for x in sorted(vs)
        ]
        return "forall " + " ".join(names) + ", " if names else ""

    def step(self, br, p):
        if self.c.expressions[p][0][0] == "conversion":
            return "reflexivity"
        return super().step(br, p)


def families(ch, forms, n, work):
    sig = list(source_forms(HERE / "chapters/identities.tcalc"))
    if n == "04":
        sig += list(source_forms(HERE / "chapters/bounded-induction.tcalc"))
    if n == "07":
        sig += list(source_forms(HERE / "chapters/even-order.tcalc"))
    if n == "08":
        sig += list(source_forms(HERE / "chapters/member-signature.tcalc"))
    course = ComputingCourse(sig, n == "08")
    for f in forms:
        course.theorem(f)
    if set(course.run(work)) != {f[1] for f in forms}:
        raise ValueError("unclosed derivation induction")
    rd = FamilyReader(course, n)
    if n == "08":
        rd.names.update(
            nil="(@nil A)",
            nilB="(@nil B)",
            cons="(@cons A)",
            consB="(@cons B)",
            map="(@map A B)",
            ap="(fun (f:A->B) x => f x)",
            append="(@app A)",
            mem="(@member A)",
            memB="(@member B)",
            here="m_here",
            hereB="m_here",
            there="m_there",
            thereB="m_there",
            sameA="(@eq (list A))",
            sameB="(@eq (list B))",
            castA="cast_member",
            castB="cast_member",
            **{"in-left": "in_left", "in-right": "in_right"},
        )
        prefix = (HERE / "chapters/member-readback.v").read_text()
        # The source states membership using In. The adapters give its usual
        # two-constructor evidence to the native induction and recover In.
        for f in forms:
            rd.node(course.theorems[f[1]])
            if f[1] == "in-append-split":
                prefix += (
                    "Section AppendProof. Context (A : Type).\n"
                    + "\n".join(rd.blocks)
                    + "\nEnd AppendProof.\n"
                )
                rd.blocks = []
                ch.helpers += prefix
                proof = """intros A x l k. split.
                - intro H. destruct (checked_in_append_split A _ _ _ (allL l) (to_member _ _ H));
                    [left|right]; eapply from_member; eassumption.
                - intros [H|H]; eapply from_member. eapply checked_in_append_left, to_member, H.
                  eapply checked_in_append_right; [apply allL|apply to_member, H]."""
                stmt = r"forall A (x:A) (l k:list A), In x (l++k) <-> In x l \/ In x k"
                ch.add("in_app'", stmt, proof)
            elif f[1] == "map-member":
                ch.helpers += (
                    "Section MapProof. Context (A B : Type).\n"
                    + "\n".join(rd.blocks)
                    + "\nEnd MapProof.\n"
                )
                ch.add(
                    "in_map'",
                    "forall A B (f:A->B) (l:list A) x, In x l -> In (f x) (map f l)",
                    "intros A B f l x H. apply from_member. eapply checked_map_member, to_member, H.",
                )
        return
    if n == "04":
        rd.names.update(
            less="lt",
            holds="(fun (p:nat->Prop) n => p n)",
            **{"next-index": "lt_next", "earlier-index": "lt_step"},
        )
        ch.helpers += """Inductive wf : nat -> Prop := WZ : wf 0 | WS : forall n, wf n -> wf (S n).
Lemma allN n : wf n. Proof. induction n; constructor; assumption. Qed.
Definition prefix (p:nat->Prop) n := forall m, m<n -> p m.
Definition advances (p:nat->Prop) := forall n, prefix p n -> p n.
Definition use_prefix p n m (h:prefix p n) (l:m<n) := h m l.
Definition use_advances p n (s:advances p) (h:prefix p n) := s n h.
Lemma lt_next n : n<S n. Proof. apply le_n. Qed.
Lemma lt_step n m : n<m -> n<S m. Proof. apply le_S. Qed.
"""
    for f in forms:
        name = f[1]
        rd.blocks = []
        rd.node(course.theorems[name])
        import re

        m = re.search(r"^Lemma " + name + r"\s*:(.*?)\.\s*Proof\.", ch.clean, re.M | re.S)
        pre = "\n".join(rd.blocks)
        if not m:
            ch.helpers += pre + "\n"
            continue
        if n == "07" and f is forms[0]:
            pre = (
                """Inductive wf : nat -> Prop := WZ : wf 0 | WS : forall n, wf n -> wf (S n).
Lemma allN n : wf n. Proof. induction n; constructor; assumption. Qed.
Lemma cast_even x y : even x -> x = y -> even y. Proof. intros h ->; exact h. Qed.
"""
                + pre
            )
        ch.helpers += pre + "\n"
        ch.add(
            name,
            m[1],
            "try unfold not; intros; eapply "
            + rd.names[name]
            + "; eauto"
            + (" using allN" if n in ("04", "07") else "")
            + ".",
        )
