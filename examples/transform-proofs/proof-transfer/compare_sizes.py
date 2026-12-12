"""Join an original qualification run to a new one by source declaration; update the measured curriculum index."""

import argparse
import json
from pathlib import Path
from common import HERE
from summary import read, write, validate, SUCCESS

RANKED = "largest source-proof expansions (rank, ratio, proposed checked abstraction)"
MEASURED = "measured proof expansion and replay time (original top twenty)"
TRUST = "proof transfer rule names and evidence"


def rows(before, after, old_times, new_times):
    validate(before)
    validate(after)
    by_key = {(r["source"], r["line"], r["name"]): r for r in before}
    out = []
    chapters = {}
    for r in after:
        path, n = r["source"], r["name"]
        b = by_key.pop((path, r["line"], n))
        if b["body_id"] != r["body_id"]:
            raise ValueError(f"source body changed: {path} {n}")
        if b["status"] in SUCCESS and r["status"] not in SUCCESS:
            raise ValueError(f"lost {path} {n}")
        if b["natural_chars"] != r["natural_chars"]:
            raise ValueError(f"authored spelling changed: {path} {n}")
        k = path + "#" + n
        old = old_times.get(k, {})
        new = new_times.get(k, {})

        def ms(x):
            return round(float(x) * 1000, 2) if x != "" else ""

        replay = (
            (new["expand_s"] + new["native_s"] + new["receiver_s"])
            if "expand_s" in new
            else ""
        )
        q = dict(
            source=path,
            line=r["line"],
            name=n,
            natural_chars=r["natural_chars"],
            before_status=b["status"],
            before_support=b["detail"] if b["status"] == "relative" else "",
            after_support=r["detail"]
            if b["status"] == "relative" or r["status"] == "relative"
            else "",
            after_status=r["status"],
            before_chars=b["transform_chars"],
            after_chars=r["transform_chars"],
            before_ratio=b["length_ratio"],
            after_ratio=r["length_ratio"],
            after_item_ms=ms(new.get("item_s", "")),
            before_ms=ms(old.get("total_s", "")),
            after_replay_ms=ms(replay),
            after_encoding_ms=ms(new.get("encode_s", "")),
            after_grant_ms=ms(new.get("grant_s", "")),
            exact_body_chars=new.get("exact_chars", ""),
            supply_chars=new.get("grant_chars", ""),
            stored_body_bytes=new.get("full_receipt_bytes", ""),
            interface_bytes=new.get("interface_bytes", ""),
            grants_before=new.get("grants_before", ""),
            grants_after=new.get("grants_after", ""),
            alternative=new.get("alternative", ""),
            alternative_chars=new.get("alt_chars", ""),
            alternative_justification_chars=new.get("alt_justification_chars", ""),
            alternative_ratio="",
            alternative_ms=ms(new.get("alt_s", "")),
            alternative_target_chars=new.get("alt_readback", ""),
            alternative_steps=new.get("alt_steps", ""),
        )
        if q["alternative_chars"] != "":
            q["alternative_ratio"] = round(
                int(q["alternative_chars"]) / int(q["natural_chars"]), 2
            )
        out.append(q)
        chapters[path] = dict(
            source=path,
            before_s=round(float(old_times[path]["total_s"]), 4),
            after_s=round(new_times[path]["total_s"], 4),
        )
    if by_key:
        raise ValueError("unvisited declarations")
    return out, list(chapters.values())


def number(s):
    return f"{float(s):,.2f}".rstrip("0").rstrip(".")


def update_coverage(data, coverage):
    allrows = read(coverage)
    costs = {(r["source"], r["name"]): r for r in data}
    for l in allrows:
        entries = []
        for original in filter(None, l[RANKED].split(" | ")):
            rank, p, n = original.split()[:3]
            r = costs[p, n]
            if not r["before_ms"] or not r["after_replay_ms"]:
                raise ValueError("missing root timing " + n)
            alt = (
                ""
                if not r["alternative"]
                else f"; {r['alternative']} {number(r['alternative_ratio'])}×"
            )
            entries.append(
                f"{rank} {p} {n} {number(r['before_ratio'])}× → {number(r['after_ratio'])}×, {r['before_ms']} → {r['after_replay_ms']} ms{alt}"
            )
        l[MEASURED] = " | ".join(entries)
        l[TRUST] = ""
        resolved = {
            "02": "linear-arithmetic-certificate — The six original signed arithmetic imports now check.",
            "17": "universe-instance — The original two-level constraint survives in the cumulative Agda receiver.",
            "19": "monad-dictionary — The source fields, inherited operations and selected projections now transfer.",
            "32": "well-founded-recursion — The decrease witness and the cited unfolding theorem now transfer.",
        }
        if l["rung"] in resolved:
            l["automatic proof transfer capability"] = resolved[l["rung"]]
    from lesson import source_forms

    lib = HERE / "compression"

    def names(p, heads):
        return ", ".join(f[1] for f in source_forms(p) if f[0] in heads)

    # List logical operations, syntax-checking operations and their validation boundaries.
    groups = {
        "01": (
            ["hol-forms.tcalc", "telescope.tcalc"],
            "Lossless proof expansion. Every reconstructed source body is compared structurally and checked by both Dedukti kernels. The OpenTheory readback checks its original library imports and records the actual transitive support. The control checks the schematic lift and atPoint definitions in hol-proof-library.dk.",
        ),
        "02": (
            ["affine.tcalc", "omega-leaf.tcalc", "interval.tcalc"],
            "The native signed certificate checker validates the actual coefficients, cited comparison and endpoints. Affine.v proves the denotation laws; the Euclidean receiver lemmas justify the division bound and decrease.",
        ),
        "04": (
            ["nd.tcalc", "hol-signature.tcalc"],
            "HOLBasis.dk interprets truth, falsity, conjunction, disjunction, implication, negation, universal, choice, existential, conditional and type definition only at the declared HOL4 types. Section.dk preserves the original body abstracted over those symbols and imports. Each supplied sequent is checked again.",
        ),
        "05": (
            ["rewriting.tcalc", "normalize.tcalc", "hol-sums.tcalc"],
            "The clause-specific apply-cN rules are generated from the source theorem objects. HOL4 replays the same positions and clause numbers; both Dedukti checkers validate the resulting article.",
        ),
        "08": (
            ["horn.tcalc"],
            "The per-clause use-cN rules are generated from actual HOL4 premises/constructors. Scoped rule witnesses are replayed by matching the original HOL theorem and discharging its ordered premises.",
        ),
        "10": (
            ["definition.tcalc"],
            "Datatype coverage and direct structural descent are checked by Transform. Fresh HOL4 admission, existence, and uniqueness proofs are replayed in both Dedukti checkers.",
        ),
        "16": (
            ["boolean.tcalc", "lesson-decision.tcalc"],
            "The decision is the original curriculum valuations.tcalc finish-table and its actual case tree. BoolProof.dk checks neg, dneLaw, dne, emLaw, dneFromEM, cases, trueP, falseN, andPP, andN1, andN2, orP1, orP2, orNN, impP1, impP2, impPN, notP, notN, eqPP, eqNN, eqPN and eqNP as derived HOL terms. Classical splitting requires a source-reachable double-negation law.",
        ),
        "17": (
            ["levels.tcalc"],
            "Cumulative application uses the inequalities exported by Rocq. The separate Agda receiver enables cumulativity explicitly.",
        ),
        "19": (
            ["monad.tcalc"],
            "The dictionary constructors store all source fields; projection equations are licensed by the actual Rocq record projections in Monad.v.",
        ),
        "23": (
            [],
            "Additional Cubical declarations remainderBoundTwo, extF, smallProp, carrier, codeIff, codeExt, proofPath, subset, withProof, subsetPath have checked implementations in safe Cubical Agda.",
        ),
        "28": (
            [],
            "MaterialSets.lean checks the original HOTG proof in ZFSet. ChurchNat.v proves the natural-number introduction and induction ports over arbitrary zero and successor.",
        ),
        "29": (
            [],
            "MaterialUniverses.lean supplies the least-universe laws under an explicit cofinal-inaccessibles hypothesis.",
        ),
        "30": (
            [],
            "MaterialHierarchy.agda supplies singleton, union, successor and image membership in safe Cubical Agda.",
        ),
        "32": (
            [
                "recursion.tcalc",
                "constructive-simp.tcalc",
                "constructive-recursion.tcalc",
            ],
            "The measured fixpoint requires a decrease argument at each call. Rocq proves extensionality for the actual recursive step and checks proposition rewrites as equivalences. ConstructiveSimp.v and ConstructiveRecursion.v supply the receiver terms.",
        ),
        "37": (
            ["zify.tcalc", "micromega-leaf.tcalc"],
            "The empty Micromega certificate is admitted for a reflexive polynomial on the original valuation; Zify.lean proves the source-to-normal-form equality.",
        ),
    }
    for l in allrows:
        if l["rung"] in groups:
            files, explanation = groups[l["rung"]]
            l[TRUST] = " ".join(
                [
                    *(
                        f"{p} — {names(lib / p, {'rule', 'compute', 'symbol', 'transparent'})}."
                        for p in files
                    ),
                    explanation,
                ]
            )
    write(allrows, coverage)


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--before", type=Path, required=True)
    p.add_argument("--after", type=Path, required=True)
    p.add_argument("--before-times", type=Path, required=True)
    p.add_argument("--after-times", type=Path, required=True)
    p.add_argument("--out", type=Path, required=True)
    p.add_argument("--coverage", type=Path)
    a = p.parse_args()
    original = {r["unit"]: r for r in read(a.before_times)}
    data, chapters = rows(
        read(a.before), read(a.after), original, json.loads(a.after_times.read_text())
    )
    a.out.mkdir(exist_ok=True, parents=True)
    write(data, a.out / "measurements.tsv")
    write(chapters, a.out / "chapter-times.tsv")
    if a.coverage:
        update_coverage(data, a.coverage)


if __name__ == "__main__":
    main()
