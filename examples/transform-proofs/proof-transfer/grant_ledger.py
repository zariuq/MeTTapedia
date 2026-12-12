"""Write the original relative cases and their checked, receiver-specific assumption frontiers."""

import argparse
import hashlib
import json
import re
from pathlib import Path
from common import COURSE
from sources import MEG
from summary import read, write


def fact_key(namespace, text):
    return namespace + ":" + hashlib.sha256(text.encode()).hexdigest()[:20]


FOUNDATION = {
    "rocq:XM": (
        "forall P : Prop, P \\/ ~ P",
        "The source declares XM. Lean supplies its classical excluded-middle theorem.",
    ),
    "rocq:propositional_extensionality": (
        "forall P Q : Prop, (P <-> Q) -> P = Q",
        "The constructive receiver uses a proof of equivalence at each observed rewrite.",
    ),
    "rocq:functional_extensionality_dep": (
        "forall (A : Type) (B : A -> Type) (f g : forall x, B x), (forall x, f x = g x) -> f = g",
        "The constructive receiver proves the required pointwise property for this recursive step.",
    ),
    "rocq:classic": (
        "forall P : Prop, P \\/ ~ P",
        "Rocq's classical library declares excluded middle for arbitrary propositions.",
    ),
    "lean:Classical.choice": (
        "{α : Sort u} → Nonempty α → α",
        "Lean's classical library declares choice. The receiver reported it in this proof's transitive support.",
    ),
    "lean:Quot.sound": (
        "∀ {α : Sort u} {r : α → α → Prop} {a b : α}, r a b → Quot.mk r a = Quot.mk r b",
        "Lean's primitive quotient interface supplies soundness. A quotient construction or a derived principle in this proof uses it.",
    ),
    "lean:propext": (
        "∀ {a b : Prop}, (a ↔ b) → a = b",
        "Lean declares propositional extensionality. The receiver's axiom report includes it.",
    ),
    "hotg:enclosures": (
        "∀ α : Ordinal.{0}, ∃ κ : Cardinal.{0}, κ.IsInaccessible ∧ α < κ.ord",
        "The receiving theorem for the least closed universe takes cofinal inaccessible cardinals as a hypothesis.",
    ),
    "dk:axMem": (
        "axMem : prf (In a b)",
        "The signature permits an empty membership relation. That interpretation refutes In a b.",
    ),
    "dk:axSym": (
        "axSym : prf (imp (In a b) (In b a))",
        "The signature permits a relation on two elements containing (a,b) alone. Then In a b holds and In b a fails.",
    ),
}


def display_hol(source):
    """Render the typed Holide import while keeping its full wire form separately."""

    def term(text):
        tokens = iter(re.findall(r"\(|\)|[^\s()]+", text))

        def get(token):
            if token != "(":
                return token
            parts = []
            while (token := next(tokens)) != ")":
                parts.append(get(token))
            return tuple(parts)

        def show(t, typed=False):
            if isinstance(t, str):
                return t.removeprefix("HOL4.")
            if len(t) == 3 and t[1] == ":":
                return show(t[0]) + (":" + show(t[2]) if typed else "")
            if t[0] == "lambda":
                return "(λ " + show(t[1], True) + ". " + show(t[2]) + ")"
            head, *args = t
            while isinstance(head, tuple) and len(head) == 2:
                head, arg = head
                args.insert(0, arg)
            op = show(head)
            if op in ("bool.!", "bool.?") and len(args) == 1 and args[0][0] == "lambda":
                _, x, body = args[0]
                return (
                    "("
                    + ("∀ " if op == "bool.!" else "∃ ")
                    + show(x, True)
                    + ". "
                    + show(body)
                    + ")"
                )
            infix = {
                "=": "=",
                "->": "→",
                "min.==>": "⇒",
                "bool./\\": "∧",
                "bool.\\/": "∨",
                "arithmetic.+": "+",
                "arithmetic.*": "×",
            }
            if op in infix and len(args) == 2:
                return "(" + show(args[0]) + " " + infix[op] + " " + show(args[1]) + ")"
            return op + "(" + ", ".join(show(x) for x in args) + ")"

        root = get(next(tokens))
        if next(tokens, None) is not None:
            raise ValueError("unparsed HOL sequent")
        return show(root)

    hyps, conclusion = source.split(" |- ", 1)
    return ", ".join(term(x) for x in hyps.split(", ") if x) + " ⊢ " + term(conclusion)


def hol_explanation(kind, text):
    if kind == "defineTypeOp":
        return "Holide emits an abstract carrier and its two representation laws. Stock OpenTheory checks the type definition against its witness."
    if "HOL4.ind_type." in text or "HOL4.bool.TYPE_DEFINITION" in text:
        return "This sequent uses HOL4's representation of inductive types. Its representation predicate and recursor need a checked interpretation."
    if any(
        s in text
        for s in (
            "Unwanted.id",
            "HOL4.numeral.",
            "HOL4.arithmetic.BIT",
            "HOL4.arithmetic.ZERO",
        )
    ):
        return "The statement uses HOL4's internal numeral representation or a bundle of its equations. The standard library exports its own numeral operations."
    if "HOL4.list." in text:
        return "The list operators have a standard interpretation. The remaining import needs the precise HOL4 constructor order, conjunction of clauses, or specialization shown here."
    if any(s in text for s in ("HOL4.arithmetic.", "HOL4.num.", "HOL4.prim_rec.")):
        return "The source quantifies over HOL4 arithmetic. A matching instance or composition of receiver arithmetic lemmas is needed for this exact sequent."
    if "HOL4.min.@" in text:
        return "The statement constrains Hilbert selection. The Dedukti basis declares the operator; its choice behavior requires evidence."
    if "HOL4.bool.COND" in text:
        return "This sequent constrains HOL4's conditional at a polymorphic type and needs its branch equations."
    return "The exact quantified Boolean or higher-order sequent needs a derivation in the receiving theory."


def source_law(path, name):
    text = (COURSE / path).read_text()
    pre = (COURSE / path).with_suffix(".mg.pre")
    if pre.exists():
        text += (
            "\n"
            + (MEG.parents[1] / "examples/egal" / pre.read_text().strip()).read_text()
        )
    m = re.search(
        r"(?ms)^Axiom\s+" + re.escape(name) + r"\s*:\s*(.*?)\.\s*(?=\n|$)", text
    )
    if not m:
        raise ValueError(f"source grant {name} has no matching declaration in {path}")
    return " ".join(m[1].split())


def inventory(previous, current, clocks):
    now = {(r["source"], r["name"]): r for r in current}
    facts = {}
    unmatched = {}
    audit = []

    def store(id_, language, statement, reason):
        data = dict(
            id=id_,
            language=language,
            statement=display_hol(statement) if language == "HOL4" else statement,
            typed_sequent=statement if language == "HOL4" else "",
            explanation=reason,
        )
        if id_ in facts and facts[id_] != data:
            raise ValueError(f"inconsistent grant identity {id_}")
        facts[id_] = data
        return id_

    def base(id_):
        statement, why = FOUNDATION[id_]
        return store(id_, id_.partition(":")[0], statement, why)

    def entry(p, n, target, provided, needs, explanation, replaced=()):
        required = sorted(set(needs))
        audit.append(
            dict(
                source=p,
                name=n,
                status=now[p, n]["status"],
                receiver=target,
                receiver_verdict="relative" if required else "closed",
                supplied=" ".join(sorted(set(provided))),
                avoided=" ".join(sorted(set(replaced))),
                required=" ".join(required),
                explanation=explanation,
            )
        )

    seen = set()
    for old in previous:
        p, n = old["source"], old["name"]
        if (p, n) in seen or ("receiver" not in old and old["status"] != "relative"):
            continue
        seen.add((p, n))
        data = clocks[p + "#" + n]
        if p.endswith("Script.sml"):
            closed = data["supplied_imports"]
            open_ = data["outstanding"]

            def hol(k):
                kind, seq, *_ = closed[k] if k in closed else open_[k]
                return store(
                    fact_key("hol", kind + "\n" + seq),
                    "HOL4",
                    seq,
                    hol_explanation(kind, seq),
                )

            entry(
                p,
                n,
                "Transform + Dedukti",
                map(hol, closed),
                map(hol, open_),
                "Each supplied port has a checked term in the receiver instance of the source proof.",
            )
            std = data.get("standard_library")
            if std:
                supplied = [
                    hol(k) for k in std["supplied"] if k in closed or k in open_
                ]

                conservative = [
                    hol(k) for k, (kind, _) in open_.items() if kind == "defineTypeOp"
                ]

                for k, (kind, _) in open_.items():
                    if kind == "axiom" and k not in std["supplied"]:
                        unmatched.setdefault(hol(k), []).append(p + "#" + n)

                def stock(kind, seq):
                    why = (
                        "A foundational axiom of the stock OpenTheory library."
                        if kind == "foundation"
                        else "Stock OpenTheory retained this exact sequent after loading its Boolean, natural-number and list packages under the published interpretation."
                    )
                    return store(fact_key("ot", seq), "OpenTheory", seq, why)

                entry(
                    p,
                    n,
                    "stock OpenTheory",
                    supplied,
                    [stock(k, s) for k, s in std["requires"]],
                    "The receiver checked the article and reported the transitive assumptions of its exported theorem. A type definition discharges its representation laws by checking the existence witness.",
                    conservative,
                )
        elif "required_source_facts" in data:
            ids = {}
            for grant, body in data["required_source_facts"].items():
                name, _, identity = grant.partition("@")
                ids[grant] = store(
                    "mg:" + identity,
                    "HOTG",
                    source_law(p, name),
                    f"{name} has the checked Megalodon statement identity shown in the identifier. The abstract Rocq model assumes it unless a receiver supplies a proof.",
                )
            supplied = set(data["rocq_supplies"])
            entry(
                p,
                n,
                "Rocq",
                [ids[k] for k in supplied],
                [ids[k] for k in ids.keys() - supplied],
                "Zero, successor and Church induction have closed proofs over any carrier with zero and successor.",
            )
            if "material_axioms" in data:
                assumptions = [base("lean:" + k) for k in data["material_axioms"]]
                if data["material_enclosure_hypothesis"]:
                    assumptions.append(base("hotg:enclosures"))
                entry(
                    p,
                    n,
                    "Lean ZFSet",
                    ids.values(),
                    assumptions,
                    "Mathlib's material set model checks the translated original body. Impredicative connectives retain their source definitions.",
                )
            if data["safe_material_receiver"]:
                entry(
                    p,
                    n,
                    "safe Cubical Agda V",
                    ids.values(),
                    [],
                    "The cumulative hierarchy supplies the membership and set-operation lemmas. Agda checked the source-derived term with --safe.",
                )
        elif p.startswith("Dedukti"):
            entry(
                p,
                n,
                "Rocq",
                [],
                [base("dk:" + s.strip()) for s in now[p, n]["detail"].split(",")],
                "Both the carrier and its membership relation are parameters.",
            )
        elif n == "em'":
            entry(
                p,
                n,
                "Rocq",
                [],
                [base("rocq:classic")],
                "The source cites classical excluded middle at arbitrary P.",
            )
        elif n == "not_not_classical":
            entry(
                p,
                n,
                "Lean",
                [base("rocq:XM")],
                [
                    base("lean:" + s)
                    for s in ("Classical.choice", "Quot.sound", "propext")
                ],
                "Lean derives Classical.em; #print axioms reports the three foundations used in that derivation.",
            )
        else:
            if now[p, n]["status"] != "accepted":
                raise ValueError(f"unclassified relative transfer {p}#{n}")
            entry(
                p,
                n,
                "Rocq",
                [],
                [],
                "Closed under the global context. "
                + (
                    "Fix_eq uses a proof of extensionality for the actual recursive step; proposition rewriting uses iff."
                    if n == "log2_one"
                    else "The receiver composes the source's propositional rewrites as equivalences."
                ),
                [base("rocq:propositional_extensionality")]
                + (
                    [base("rocq:functional_extensionality_dep")]
                    if n == "log2_one"
                    else []
                ),
            )
    for case in seen:
        alternatives = [r for r in audit if (r["source"], r["name"]) == case]
        if not alternatives:
            raise ValueError(f"missing assumption audit for {case}")
        for row in alternatives:
            mentioned = set(
                (row["required"] + " " + row["supplied"] + " " + row["avoided"]).split()
            )
            if mentioned - facts.keys():
                raise ValueError(
                    f"unidentified fact in {case}: {mentioned - facts.keys()}"
                )
        closed = any(not row["required"] for row in alternatives)
        if closed != (now[case]["status"] == "accepted"):
            raise ValueError(
                f"published verdict and receiver support disagree for {case}"
            )
    for fact, details in facts.items():
        for label in ("supplied", "avoided", "required"):
            details[label + "_by"] = " | ".join(
                sorted({row["receiver"] for row in audit if fact in row[label].split()})
            )
        details["unmatched_HOL_import_for"] = " | ".join(
            sorted(unmatched.get(fact, ()))
        )
    return audit, sorted(facts.values(), key=lambda x: x["id"])


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--prior", type=Path, required=True)
    parser.add_argument("--results", type=Path, required=True)
    parser.add_argument("--timings", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    audit, facts = inventory(
        read(args.prior), read(args.results), json.loads(args.timings.read_text())
    )
    write(audit, args.out / "grant-audit.tsv")
    write(facts, args.out / "grant-facts.tsv")


if __name__ == "__main__":
    main()
