"""Check the real source verdicts, replay the successful source objects on Transform, and expand their runs."""

import argparse
import json
from pathlib import Path
import tempfile
from native import (
    HERE,
    PROJECT,
    OWNER,
    RESULT,
    EVIDENCE,
    execute,
    forms,
    library,
    play,
    rules,
    sexpr,
)
from oracles import capture


def local(scope, index):
    if not isinstance(index, str) or not index.isdecimal() or int(index) >= len(scope):
        raise ValueError(f"unbound source port {index}")
    return scope[-1 - int(index)]


def read_refl(wire, scope):
    match wire:
        case (("=", p, q), ("refl", a)):
            return ("=", local(scope, p), local(scope, q)), ("refl", local(scope, a))
        case _:
            raise ValueError(f"unexpected source object {wire}")


def case_scope(name, world, wire):
    # The receiver knows the two source telescopes; the actual equality indices,
    # motive ports, constructor and returned branch are supplied by reflection.
    is_loop = name == "loopCase"
    scope = {
        "loopCase": ("A", "x", "F", "branch", "p"),
        "pathCase": ("A", "x", "F", "branch", "y", "p"),
        "libraryJ": ("level-a", "level-b", "A", "x", "F", "y", "p", "branch"),
    }[name]
    match wire:
        case (("indices", i, j), ("fiber", f, *ports), ("case-refl", scrutinee, branch)):
            x, y = local(scope, i), local(scope, j)
            motive = local(scope, f)
            args = tuple(local(scope, n) for n in ports)
            p = local(scope, scrutinee)
            b = local(scope, branch)
        case _:
            raise ValueError(f"unexpected Agda clause: {wire}")
    if (x, y, args) != (("x", "x", ("p",)) if is_loop else ("x", "y", ("y", "p"))):
        raise ValueError("the equality or motive does not match the receiving telescope")
    ctx = world + "-" + name
    owner = [
        ("context", ctx, world),
        ("typed", ctx, "x", "A"),
        ("path", ctx, "p", "A", x, y),
        ("motive", ctx, "F", "A", x, y, "p"),
        ("typed", ctx, "branch", ("fiber", "F", x, "reflexivity")),
    ]
    owner += (
        [("fixed-index", ctx, "x")]
        if is_loop
        else [("typed", ctx, "y", "A"), ("independent-index", ctx, "y", "x")]
    )
    goal = ("fiber", motive, y, args[-1])
    return owner, ("request", ctx, name, goal, ("case-refl", p, b))


def profile_runs(lib, work, source, export):
    lean, rocq, agda, no_k, _ = source
    program = rules(HERE / "profile-rules.tcalc")
    manifest = list(forms((HERE / "theories.tcalc").read_text()))
    owner, requests = [], []

    def add_refl(world, n, wire, scope, sort):
        ctx = world + "-" + n
        typ, *vars_ = scope
        owner.extend([("context", ctx, world), ("sorted", ctx, typ, sort)])
        owner.extend(("typed", ctx, var, typ) for var in vars_)
        goal, witness = read_refl(wire, scope)
        requests.append(("request", ctx, n, goal, witness))

    for world in ("lean-prop", "rocq-prop"):
        add_refl(world, "proofCase", lean["proofCase"], ("P", "p", "q"), "prop")
        add_refl(
            world,
            "selfCase",
            (rocq if world == "rocq-prop" else lean)["selfCase"],
            ("A", "a"),
            "data",
        )
        add_refl(world, "dataCase", lean["proofCase"], ("A", "a", "b"), "data")
    for world in ("lean-prop", "rocq-prop"):
        add_refl(world, "eq_Reflexive", rocq["eq_Reflexive"], ("A", "a"), "data")
    # The installed Lean core proof is read directly from the environment.
    for world in ("lean-prop", "rocq-prop"):
        add_refl(world, "proof_irrel", lean["proof_irrel"], ("P", "p", "q"), "prop")
    # A hypothesis of exactly the desired type authorizes citation, not conversion.
    ctx = "rocq-prop-proofCase"
    owner.append(("typed", ctx, "h", ("=", "p", "q")))
    requests.append(("request", ctx, "byHyp", ("=", "p", "q"), ("use", "h")))
    for world in ("agda-default", "agda-without-K"):
        for n in ("pathCase", "loopCase"):
            wire = (no_k if world == "agda-without-K" and n == "pathCase" else agda)[n]
            facts, request = case_scope(n, world, wire)
            owner.extend(facts)
            requests.append(request)
    # The library eliminator puts its branch after its scrutinee; its actual
    # source ports differ from our local example. It uses the same firing.
    for world in ("agda-default", "agda-without-K"):
        facts, req = case_scope("libraryJ", world, no_k["libraryJ"])
        owner.extend(facts)
        requests.append(req)
    # K is an elimination licence. Neither K setting makes a neutral path
    # judgementally identical to its constructor by reflexivity.
    for world in ("agda-default", "agda-without-K"):
        ctx = world + "-neutral"
        equality = ("identity-type", "A", "x", "x")
        owner.extend(
            [
                ("context", ctx, world),
                ("sorted", ctx, equality, "data"),
                ("typed", ctx, "p", equality),
                ("typed", ctx, "reflexivity", equality),
            ]
        )
        requests.append(("request", ctx, "neutral", ("=", "p", "reflexivity"), ("refl", "p")))

    def replay(decls):
        board, results, count = play(lib, program, [*decls, *owner], requests, work)
        for _, world, ctx, name, goal, witness, _ in results:
            if ("context", ctx, world) not in owner or (
                "request",
                ctx,
                name,
                goal,
                witness,
            ) not in requests:
                raise ValueError(f"unrequested publication {world} {ctx} {name}")
        if decls == manifest:
            for world, claim in [
                ("lean-prop", "proof_irrel"),
                ("agda-default", "loopCase"),
                ("agda-without-K", "libraryJ"),
                ("rocq-prop", "eq_Reflexive"),
            ]:
                sizes = sorted(
                    {board.proof_size(t) for t in results if t[1] == world and t[3] == claim}
                )
                print(
                    f"  {world} {claim}: {sizes} distinct proof-producing firings per accepted root"
                )
        observed = {(t[1], t[3]) for t in results}
        expected = {
            ("lean-prop", "selfCase"),
            ("rocq-prop", "selfCase"),
            ("rocq-prop", "byHyp"),
            ("agda-default", "pathCase"),
            ("agda-without-K", "pathCase"),
            ("agda-default", "libraryJ"),
            ("agda-without-K", "libraryJ"),
            ("lean-prop", "eq_Reflexive"),
            ("rocq-prop", "eq_Reflexive"),
        }
        if ("allows", "lean-prop", ("proof-irrelevance", "prop")) in decls:
            expected.update({("lean-prop", "proofCase"), ("lean-prop", "proof_irrel")})
        if ("allows", "agda-default", "delete-reflexive-index") in decls:
            expected.add(("agda-default", "loopCase"))
        if observed != expected:
            raise ValueError(f"unexpected source-root map: {observed ^ expected}")
        if export and decls == manifest:
            json_file(
                export / "profile-verdicts.json",
                {
                    "requests": requests,
                    "licensed": [d for d in decls if d[0] == "allows"],
                    "issued": sorted(results, key=sexpr),
                    "rules": list(program),
                },
            )
        if board.lib.tc_post(
            OWNER, board.term(("allows", "rocq-prop", ("proof-irrelevance", "prop")))
        ):
            raise ValueError("public writer modified the sealed theory")
        if board.lib.tc_post(RESULT, board.term(next(iter(results)))):
            raise ValueError("public writer modified the sealed result")
        return observed, count

    baseline, count = replay(manifest)
    for law in [entry for entry in manifest if entry[0] == "allows"]:
        stripped, n = replay([entry for entry in manifest if entry != law])
        lost = baseline - stripped
        assert lost and not stripped - baseline and all(w == law[1] for w, _ in lost)
        print(f"remove {sexpr(law)}: loses {sorted(lost)}, {n} recorded firings")
    # Change receiver names as well as flipping individual grants. Both laws
    # can be selected independently in one previously unseen world.
    a = "probe"
    key = a + "-prop"
    ctx_owner = [
        ("context", key, a),
        ("sorted", key, "P", "prop"),
        ("typed", key, "p", "P"),
        ("typed", key, "q", "P"),
    ]
    goal, witness = read_refl(lean["proofCase"], ("P", "p", "q"))
    k_context, k_req = case_scope("loopCase", a, agda["loopCase"])
    for irrel in (False, True):
        for delete in (False, True):
            grants = ([("allows", a, ("proof-irrelevance", "prop"))] if irrel else []) + (
                [("allows", a, "delete-reflexive-index")] if delete else []
            )
            _, selected, _ = play(
                lib,
                program,
                [("theory", a), *grants, *ctx_owner, *k_context],
                [("request", key, "proofCase", goal, witness), k_req],
                work,
            )
            assert {t[3] for t in selected} == ({"proofCase"} if irrel else set()) | (
                {"loopCase"} if delete else set()
            )
    # A grant cannot repair a missing typed branch or convert inhabitants of two different propositions.
    bad_owner = [
        v
        for v in ctx_owner + k_context
        if v
        not in [
            ("typed", key, "q", "P"),
            ("typed", k_req[1], "branch", ("fiber", "F", "x", "reflexivity")),
        ]
    ]
    bad_owner += [
        ("sorted", key, "Q", "prop"),
        ("typed", key, "q", "Q"),
        ("allows", a, ("proof-irrelevance", "prop")),
        ("allows", a, "delete-reflexive-index"),
    ]
    _, bad, _ = play(
        lib, program, bad_owner, [("request", key, "proofCase", goal, witness), k_req], work
    )
    assert not bad
    return baseline, count


def nat(n):
    v = "z"
    for _ in range(n):
        v = ("s", v)
    return v


def term(e):
    if e in ("true", "false"):
        return e
    match e:
        case ("flipN", k, b) if k.isdecimal() and b in ("true", "false"):
            return ("flipN", nat(int(k)), b)
    raise ValueError(f"outside the literal fragment: {e}")


def request(wire, label):
    match wire:
        case (("=", a, b), ("refl", w)):
            return ("prove", label, ("=", term(a), term(b)), ("refl", term(w)))
        case _:
            raise ValueError(f"invalid source proof {wire!r}")


def ledger(leaf):
    tags = []
    while leaf != "end":
        tag, leaf = leaf
        tags.append(tag)
    return tags[::-1]


def json_file(path, data):
    path.write_text(json.dumps(data, separators=(",", ":")) + "\n")
    return path


def recursive_runs(lib, work, wires, export):
    program = rules(HERE / "recursion.tcalc")
    owner = [("bit", "true"), ("bit", "false")]
    (authored,) = forms((HERE / "odd.tcalc").read_text())
    _, label, authored_goal, authored_witness = authored
    if authored_witness != "refl":
        raise ValueError("expected an authored reflexivity proof")
    project = PROJECT / "lean/mettapedia"
    emitted = set()
    for (lang, n), wire in wires.items():
        req = request(wire, label)
        if n == 5 and wire[0] != authored_goal:
            raise ValueError("source changed the authored goal")
        board, roots, count = play(lib, program, owner, [req], work)
        (root,) = roots
        if root[1:4] != req[1:]:
            raise ValueError("native root differs from the submitted proof")
        if board.lib.tc_post(EVIDENCE, board.term(("run", req[2][1], req[2][2], "end"))):
            raise ValueError("public writer created reduction evidence")
        if board.lib.tc_post(RESULT, board.term(root)):
            raise ValueError("ordinary post created a theorem")
        tag, z, left, right, witness = root[4]
        if tag != "via":
            raise ValueError("missing common-reduct witness")
        steps = ledger(left)
        if ledger(right) or len(steps) != n + 1:
            raise ValueError("different source computation")
        actual = json_file(work / (lang + "-result.json"), root)
        target = json_file(work / (lang + "-request.json"), req)
        # Each damaged copy still names the original root. A source change is
        # also tested against the independent requested claim, below.
        bad = []
        for field, replacement in [(2, "end"), (3, ("zero", "end")), (4, ("succ-true", "end"))]:
            parts = list(root[4])
            parts[field] = replacement
            bad.append(json_file(work / f"bad-{field}.json", (*root[:4], tuple(parts))))
        bad.append(json_file(work / "other-name.json", ("checked", "another", *root[2:])))
        output = work / (lang + "-steps.json")
        reply = execute(
            [
                "lake",
                "env",
                "lean",
                "--run",
                HERE / "ReplayFlip.lean",
                target,
                actual,
                output,
                *bad,
            ],
            project,
        )
        dump = json.loads(output.read_text())
        size = 2 * (n + 1) - 1
        if len(dump["nodes"]) != size or f"expanded {size}" not in reply:
            raise ValueError(reply)
        damaged = {**dump, "root": len(dump["nodes"])}
        changed = json_file(work / "wrong-root.json", damaged)
        wrong_op = {
            **dump,
            "nodes": [["fire", [["flipN", n, False], "succ-true", "root"], []], *dump["nodes"][1:]],
        }
        altered = json_file(work / "wrong-first-firing.json", wrong_op)
        execute(
            [
                "lake",
                "env",
                "lean",
                "--run",
                HERE / "ReplayFlip.lean",
                "--walk",
                target,
                output,
                changed,
                altered,
            ],
            project,
        )
        emitted.add((n, actual.read_bytes()))
        if export:
            for filename, data in [
                (lang + "-request.json", target),
                (lang + "-receipt.json", actual),
                (lang + "-steps.json", output),
            ]:
                (export / (filename if n == 5 else f"n{n}-{filename}")).write_bytes(
                    data.read_bytes()
                )
        print(
            f"{lang} n={n} → protected Transform → Tier 0: {len(steps)} reductions, {count} recorded firings, "
            f"{len(dump['nodes'])} explicit nodes; {len(actual.read_bytes())} vs {len(output.read_bytes())} JSON bytes"
        )
    for n in sorted({i for _, i in wires}):
        different = sum(1 for i, _ in emitted if i == n)
        print(f"n={n}: {different} distinct serialized receipt(s) for the three source proofs.")
    base = request(wires["lean", 5], label)
    wrong = ("prove", label, ("=", base[2][1], "false"), base[3])
    _, negative, _ = play(lib, program, owner, [wrong], work)
    if negative:
        raise ValueError("issued a false literal equation")
    print(
        f"Author: {len(sexpr(authored))} characters including the claim, {len(authored_witness)} for the proof."
    )


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--export", type=Path, help="write native receipts and expanded proofs to this directory"
    )
    parser.add_argument(
        "--scale",
        action="store_true",
        help="also extract and expand the literals 0 and 16 in all three provers",
    )
    args = parser.parse_args()
    if args.export:
        args.export.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        execute(["lake", "env", "lean", HERE / "Profiles.lean"], PROJECT / "lean/mettapedia")
        source = capture(work, scale=args.scale)
        lib = library(work)
        if args.export:
            json_file(
                args.export / "source-objects.json",
                dict(
                    zip(
                        [
                            "lean-profile",
                            "rocq-profile",
                            "agda-default",
                            "agda-without-K",
                            "recursion",
                        ],
                        [*source[:4], {f"{lang}-{n}": v for (lang, n), v in source[-1].items()}],
                    )
                ),
            )
        roots, count = profile_runs(lib, work, source, args.export)
        print(f"Profiles: {len(roots)} authorized world/claim pairs; {count} recorded firings.")
        for w, n in [
            ("lean-prop", "proofCase"),
            ("rocq-prop", "proofCase"),
            ("agda-default", "loopCase"),
            ("agda-without-K", "loopCase"),
            ("agda-default", "pathCase"),
            ("agda-without-K", "pathCase"),
            ("lean-prop", "proof_irrel"),
            ("agda-without-K", "libraryJ"),
            ("rocq-prop", "eq_Reflexive"),
        ]:
            print(f"  {w} {n}: {'accepted' if (w, n) in roots else 'refused'}")
        for file, needle in [
            ("Profiles.lean", "theorem proofCase"),
            ("KCases.agda", "loopCase x F b refl"),
            ("KBase.agda", "pathCase x F b .x refl"),
        ]:
            line = next(
                text.strip()
                for text in (HERE / "source" / file).read_text().splitlines()
                if text.startswith(needle)
            )
            spelling = line.split(" := ")[-1] if file.endswith("lean") else line
            print(f"  source author spelling: {len(spelling)} characters: {spelling}")
        recursive_runs(lib, work, source[-1], args.export)


if __name__ == "__main__":
    main()
