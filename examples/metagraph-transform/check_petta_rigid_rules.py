"""Check original directional PeTTa attempts against the portable fixtures."""

import argparse
import json
import os
from pathlib import Path
import subprocess
import tempfile

from build_checked_equation_application import manifest, match
from build_petta_ordinary_checked import ROUTE
from check_equation_emission_vectors import parse
from check_petta_open_origin_observer import require
from check_petta_ordinary_checked import alpha_term, report

HERE = Path(__file__).resolve().parent
MIXED = """(=% (rigid-mixed literal literal) forbidden)
(= (rigid-mixed literal literal) (ordinary literal))
(=% (rigid-mixed $x $x) (witness $x $private $private))
(=% (rigid-mixed $x $x) (witness $x $private $private))
!(mixed (collapse (let $body (rigid-mixed $open $open) (quote (picked $open $body)))))
!(split (collapse (rigid-mixed $left $right)))
"""
BODY = """(=% (bind-after-head $x) (unify $x settled (quote (done $x)) fail))
!(observed (collapse (let $body (bind-after-head $caller) (quote (reported $caller $body)))))
(=% (print-rigid $x) (println! (rigid-effect $x)))
!(print-rigid once)
"""
ALIAS = """(=e rigid-alias rigid-peer)
(=% (rigid-peer $x) (quote (aliased $x)))
!(seen (collapse (rigid-alias token)))
"""


def run(exe, file, env, *, checked=None, linked=False, fault=None, profile="extended"):
    opts = env.copy()
    if checked is not None:
        opts.update(CETTA_CHECK=f"{ROUTE}=checked", CETTA_CHECK_REPORT=str(checked))
    if fault:
        opts["CETTA_PETTA_ORDINARY_CHECK_FAULT"] = fault
    flags = [] if profile is None else ["--profile", profile]
    if linked:
        flags.append("--petta-linked-import")
    p = subprocess.run([exe, "--lang", "petta", *flags, file], env=opts,
                       text=True, capture_output=True, timeout=60)
    require(p.returncode == 0 and not p.stderr, (file.name, p.returncode, p.stderr))
    return p.stdout.splitlines(), report(checked, "checked") if checked is not None else None


def quiet(counts):
    return not any(n > 0 for key, n in counts.items() if key[1] == "disagree")


def vectors(control, candidate, directory, env):
    rows = json.loads((HERE / "he-admitted-vectors.json").read_text())["cases"]
    caller = ("$caller0", "$caller1", "$caller2")
    expected = [tuple(("observed", *caller, value) for value in parse(r["expected"][1:-1]))
                if r["matches"] else () for r in rows]
    offers = sum(r["matches"] for r in rows)
    require(len(rows) == 144 and 0 < offers < len(rows), ("insensitive vectors", len(rows), offers))
    file = directory / "vectors.metta"
    commands = []
    for r in rows:
        call = r["call"].removeprefix("!(collapse ").removesuffix(")")
        # Compare the caller anchors and output in one observation. Alpha
        # equality of the returned value alone would miss exchanging two
        # caller identities.
        commands.append(f"!(collapse (let $value {call} (quote (observed {' '.join(caller)} $value))))")
    file.write_text("\n".join([*(r["rule"] for r in rows), *commands]) + "\n")
    heads = []
    for force in ("0", "1"):
        opts = dict(env, CETTA_OPEN_EQUATIONS_REFERENCE=force)
        stock, _ = run(control, file, opts)
        got, proof = run(candidate, file, opts, checked=directory / f"vectors-{force}.sexp")
        for i, (actual, original, want) in enumerate(zip(got, stock, expected, strict=True)):
            require(actual == original and alpha_term(parse(actual)) == alpha_term(want),
                    ("directional family", force, i, actual, original, want))
        require(quiet(proof) and proof["rigid-image", "agree"] == offers and
                offers <= proof["rigid-head", "agree"] <= len(rows) and
                not any(n > 0 for key, n in proof.items()
                        if key[0].startswith("rigid-") and key[1] == "not-covered"),
                ("portable corpus did not reach the rigid check", force, proof))
        heads.append(proof["rigid-head", "agree"])
    print(f"Portable oracle: {len(rows)} PeTTa calls per mode, {offers} rigid images; reached heads {heads}.")


def mixed(control, candidate, fault, directory, env):
    file = directory / "mixed.metta"
    file.write_text(MIXED)
    baseline, _ = run(control, file, env)
    got, checked = run(candidate, file, env, checked=directory / "mixed.sexp")
    require(got == baseline and len(got) == 2 and quiet(checked), (got, baseline, checked))
    observed = parse(got[0])
    require(observed[0] == "mixed" and len(observed[1]) == 3 and
            observed[1][0] == ("picked", "literal", ("ordinary", "literal")), observed)
    for entry in observed[1][1:]:
        marker, caller, subtree = entry
        name, returned, local1, local2 = subtree
        require(marker == "picked" and name == "witness" and caller.startswith("$") and
                returned == caller and local1 == local2 and local1 != caller, observed)
    require(got[1] == "(split ((ordinary literal)))" and checked["rigid-image", "agree"] == 2 and
            checked["image", "agree"] == 2 and checked["word", "agree"] > 0 and
            checked["source", "agree"] >= 4, (got, checked))
    for mutation in ("rigid-move-caller", "rigid-wrong-frame"):
        seen, verdicts = run(fault, file, env, checked=directory / (mutation + ".sexp"), fault=mutation)
        require(seen == baseline and verdicts["rigid-image", "disagree"] == 2 and
                verdicts["rigid-image", "agree"] == 0 and
                all(n == checked[key] for key, n in verdicts.items() if key[0] != "rigid-image"),
                (mutation, seen, verdicts))
    file.write_text("(=% (extended-only a) inapplicable)\n!(extended-only a)\n")
    baseline, _ = run(control, file, env, profile=None)
    got, checked = run(candidate, file, env, checked=directory / "ordinary-profile.sexp", profile=None)
    require(got == baseline == ["(extended-only a)"] and
            not any(n for key, n in checked.items() if key[0].startswith("rigid-")), (got, checked))
    print("Mixed live calls: ordinary binding, rigid identities, separate duplicates; two false images refused.")


def retained(control, candidate, fault, directory, env):
    for member in ("member-a", "member-b"):
        (directory / (member + ".metta")).write_text(
            "(padding retained)\n(=% (keep-sourced $x) (quote (same $x)))\n")
    (directory / "late-module.metta").write_text(
        "(=% (keep-sourced $x) (quote (later $x)))\n")
    file = directory / "retained.metta"
    for cut in (False, True):
        source = "(keep-sourced token)"
        old = f"(once {source})" if cut else source
        file.write_text("""!(import! &self member-a)
!(import! &self member-b)
(=% (keep-sourced $x) (let $_ (import! &self late-module) (quote edited)))
""" + f"!(old (collapse {old}))\n!(fresh (collapse {source}))\n")
        baseline, _ = run(control, file, env, linked=True)
        got, proof = run(candidate, file, env, checked=directory / f"retained-{cut}.sexp", linked=True)
        want = ["true", "true", "(old (edited))" if cut else "(old (edited (same token) (same token)))",
                "(fresh (edited (same token) (same token) (later token)))"]
        require(got == baseline == want and quiet(proof) and proof["linked", "agree"] > 0 and
                proof["rigid-image", "agree"] == (3 if cut else 5) and
                proof["rigid-image", "not-covered", "unsupported-shape"] == 2 and
                proof["linked-retained", "agree"] == (0 if cut else 2),
                ("retained direction", cut, got, baseline, proof))
        if not cut:
            mutation = "same-slot-other-member"
            seen, bad = run(fault, file, env, checked=directory / "wrong-member.sexp",
                            linked=True, fault=mutation)
            require(seen == want and bad["linked-retained", "disagree"] == 2 and
                    bad["linked-retained", "agree"] == 0 and
                    bad["rigid-image", "agree"] == proof["rigid-image", "agree"],
                    ("same clause text from another instance accepted", seen, bad))
    print("Two linked same-rank occurrences retain their old origins after import; a cut does not visit them.")


def body_boundary(control, candidate, directory, env):
    source = directory / "body-boundary.metta"
    source.write_text(BODY)
    original, _ = run(control, source, env)
    result, proof = run(candidate, source, env, checked=directory / "body-boundary.sexp")
    require(result == original == ["(rigid-effect once)",
        "(observed ((reported settled (done settled))))", "true"] and quiet(proof) and
        proof["rigid-head", "agree"] == proof["rigid-image", "agree"] == 2,
        ("the observer changed a guest binding or effect", result, original, proof))
    print("Both heads preserve their entry binding image; the body binds the caller and prints once.")


def alias_boundary(control, candidate, directory, env):
    source = directory / "alias-boundary.metta"
    source.write_text(ALIAS)
    original, _ = run(control, source, env)
    result, proof = run(candidate, source, env, checked=directory / "alias-boundary.sexp")
    require(result == original == ["(seen ((aliased token)))"] and quiet(proof) and
            proof["alias-origin", "agree"] == 1 and
            proof["head", "not-covered", "unsupported-shape"] == 1 and
            not any(n > 0 for key, n in proof.items() if key[0].startswith("rigid-")),
            ("alias receipt was confused with checked directional matching", result, original, proof))
    print("Aliased directional call: original answer and alias occurrence, no rigid-opening claim.")


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("build", type=Path)
    a = p.parse_args()
    build = a.build.resolve(strict=True)
    pins = manifest(build)
    files = ("image/reference/cetta", "image/candidate/cetta", "fault")
    for file, pin in zip(files, ("stock-control", "checked", "fault"), strict=True):
        match(build / file, pins[pin])
    env = {k: v for k, v in os.environ.items()
           if not k.startswith(("CETTA_CHECK", "CETTA_PETTA_", "CETTA_OPEN_EQUATIONS",
                                "CETTA_PREPARED_PURE", "CETTA_TCALC_"))}
    with tempfile.TemporaryDirectory(prefix="petta-rigid-rules-", dir=build) as temp:
        directory = Path(temp)
        control, candidate, fault = (build / f for f in files)
        vectors(control, candidate, directory, env)
        exact = dict(env, CETTA_OPEN_EQUATIONS_REFERENCE="1", CETTA_PETTA_MATCH_DECISION="off")
        mixed(control, candidate, fault, directory, exact)
        retained(control, candidate, fault, directory, exact)
        body_boundary(control, candidate, directory, exact)
        alias_boundary(control, candidate, directory, exact)


if __name__ == "__main__":
    main()
