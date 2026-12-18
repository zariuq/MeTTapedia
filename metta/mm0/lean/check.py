#!/usr/bin/env python3
"""Regenerate the Lean proofs and compare every checker with a fixed specification."""

import argparse
from collections import Counter
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from verdict_check import assert_arena_verdict

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[2] / "lean/mettapedia"
CORE = set("var symm trans sortEq constEq appEq lamEq piEq conv beta eta proofIrrel extra".split())


def run(*cmd, cwd=HERE, stdin=None, rejection=None):
    proc = subprocess.run(cmd, cwd=cwd, input=stdin, text=True, capture_output=True)
    assert_arena_verdict(cmd, proc)
    if rejection:
        if proc.returncode <= 0 or rejection not in proc.stdout + proc.stderr:
            raise RuntimeError(f"expected rejection {rejection!r} from {cmd}\n{proc.stdout}{proc.stderr}")
        print(f"rejected as expected   {rejection}")
    elif proc.returncode:
        raise RuntimeError(f"{cmd}\n{proc.stdout}{proc.stderr}")
    return proc.stdout


def inventory(mmu):
    """Read the scoped proof DAG from the compiler's S-expressions.

    Only theorem applications, ordered hypothesis references and local
    let-bindings occur here. Reject any other proof constructor.
    """
    stack = [[]]
    for token in re.findall(r"[()]|[^\s()]+", mmu):
        if token == "(":
            stack.append([])
        elif token == ")":
            node = stack.pop()
            stack[-1].append(node)
        else:
            stack[-1].append(token)
    [decls] = stack
    primitives, coverage = set(), set()
    lines = ["theorem\thypotheses\tprimitive rules"]
    for decl in decls:
        if decl[0] in ("sort", "term"):
            continue
        if decl[0] == "axiom":
            primitives.add(decl[1])
            continue
        tag, name, _, hypotheses, _, locals_, proof = decl
        if tag != "theorem" or locals_:
            raise ValueError(f"unexpected declaration {name}")
        refs = Counter()

        def uses(p, bound):
            if isinstance(p, str):
                refs[p] += 1
                return bound[p]
            if p[0] == ":let":
                _, key, value, body = p
                if key in bound:
                    raise ValueError(f"shadowed reference {key}")
                return uses(body, {**bound, key: uses(value, bound)})
            rule, _, *children = p
            if rule not in primitives:
                raise ValueError(f"unexpected proof rule {rule}")
            return {rule}.union(*(uses(child, bound) for child in children))

        facts = {h: {h} for h, _ in hypotheses}
        deps = uses(proof, facts)
        if not facts.keys() <= deps:
            raise ValueError(f"unused environment assumption in {name}")
        if name == "byTrans":
            # The same beta proof must feed the left child and the symmetry on the right.
            bindings = {}
            body = proof
            while body[0] == ":let":
                _, key, value, body = body
                bindings[key] = value
            trans, _, left, right = body
            if (trans != "trans" or right[0] != "symm" or right[2:] != [left] or
                    not isinstance(left, str) or bindings[left][0] != "beta" or refs[left] != 2):
                raise ValueError("lost shared beta subproof or reversed transitivity")
        coverage.update(deps)
        names = ",".join(h + "=" + claim[0] for h, claim in hypotheses) or "-"
        lines.append(f"{name}\t{names}\t{','.join(sorted(deps - facts.keys()))}")
    if not CORE <= coverage:
        raise ValueError(f"missing core rules {CORE - coverage}")
    if not primitives <= coverage:
        raise ValueError(f"untested primitive rules {primitives - coverage}")
    print(f"exercised {len(primitives)} primitive rules including all {len(CORE)} equality rules")
    return "\n".join(lines) + "\n"


def verify(work, transform, update):
    core = (HERE / "core.mm0").read_text()
    (work / "core.mm0").write_text(core)
    (work / "base.mm1").write_text(core)
    base = work / "base.mmb"
    run("mm0-rs", "compile", "-W", work / "base.mm1", base)
    run("mm0-c", base, stdin=core)
    emit = ("lean", "--run", "scripts/export_lean_mm0.lean")
    source = work / "examples.mm1"
    references = {}
    for line in run(*emit, base, source, cwd=LEAN).splitlines():
        if line.startswith("rules\t"):
            _, label, rules = line.split("\t")
            if label in references:
                raise ValueError(f"duplicate result {label}")
            references[label] = set(rules.split(","))
        else:
            print(line)
    # The independent input has exactly one local import. Inline its text
    # without invoking the proof compiler on the public statements.
    statements = (HERE / "examples.mm0").read_text()
    include = 'import "core.mm0";'
    if statements.count(include) != 1:
        raise ValueError("unexpected import structure")
    specification = statements.replace(include, core)
    witnesses = dict(re.findall(r"pub theorem (\w+) (.*?);", source.read_text(), re.S))
    if witnesses["implicitId"] != witnesses["polyId"]:
        raise ValueError("the two identity translations diverged")
    spec = work / "joined.mm0"
    spec.write_text(specification)
    mmb, mmu = work / "examples.mmb", work / "examples.mmu"
    for artifact in (mmb, mmu):
        run("mm0-rs", "compile", "-W", source, artifact)
    run("mm0-c", mmb, stdin=specification)
    print("stock mm0-c accepted the binary against examples.mm0")
    print(run(*emit, "--spec", mmb, spec, cwd=LEAN), end="")
    if transform:
        for tool, artifact in [("mmb_tcalc", mmb), ("mm0_tcalc", mmu)]:
            print(tool, run(transform / tool, artifact, spec).strip())
    deps = work / "dependencies.tsv"
    deps.write_text(inventory(mmu.read_text()))
    actual = {}
    for row in deps.read_text().splitlines()[1:]:
        label, _, names = row.split("\t")
        actual[label] = set(names.split(","))
    if actual != references:
        raise ValueError("the MM0 DAG and Lean proof witnesses use different primitive rules")

    for old, new, error in [
        ("$ eq E zero empty (univ base) (univ base)",
         "$ eq E zero empty (univ base) (univ (succ base))", "byConv: expression mismatch"),
        ("$ has E anon (next zero) (univ (succ (param zero))) $ >", "",
         "byConst: hypothesis number mismatch"),
        ("(univ (imax (succ (param zero)) base)) (univ base)",
         "(univ (imax (succ (param zero)) base)) (univ (succ base))",
         "levelMask: expression mismatch"),
    ]:
        if specification.count(old) != 1:
            raise ValueError(f"control site missing or ambiguous {old}")
        changed = work / "altered.mm0"
        changed.write_text(specification.replace(old, new))
        run("mm0-c", mmb, stdin=changed.read_text(), rejection=error)
        run(*emit, "--spec", mmb, changed, cwd=LEAN, rejection="MM0 specification or proof mismatch")
    bad = work / "capture.mm1"
    bad.write_text('import "core.mm0";\n'
                   "pub theorem capture {x: expr}: $ subst x (univ base) x x $ = "
                   "'(! substFresh x $ (univ base) $ x);\n")
    run("mm0-rs", "compile", "-W", bad, work / "capture.mmb",
        rejection="disjoint variable violation at substFresh")
    forged = work / "forged.mm1"
    forged.write_text(core + "\naxiom injected (E: world): $ has E anon zero (univ base) $;\n")
    binary = work / "forged.mmb"
    run("mm0-rs", "compile", "-W", forged, binary)
    run(*emit, binary, work / "forged-output.mm1", cwd=LEAN, rejection="world-producing assertion")
    for result in (source, deps):
        target = HERE / result.name
        if update:
            shutil.copyfile(result, target)
        elif result.read_bytes() != target.read_bytes():
            raise ValueError(f"stale {result.name}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--transform", type=Path, help="directory with mmb_tcalc and mm0_tcalc")
    parser.add_argument("--update", action="store_true", help="refresh checked proofs and inventory")
    options = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        verify(Path(directory), options.transform.resolve() if options.transform else None, options.update)
