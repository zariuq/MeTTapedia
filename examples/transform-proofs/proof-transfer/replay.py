"""Import the checked teaching sources. The hand-written chapters are read only when measuring size."""

import argparse, hashlib, json, re, tempfile
from collections import Counter, defaultdict
from pathlib import Path
from common import Missing, declarations, lean_export, LeanChapter
from lesson import display
from lean_terms import LeanTerms
from transfer import Transfer
import rocq_terms


def source_groups():
    groups = defaultdict(list)
    for path, line, kind, name, *_ in declarations():
        groups[path].append((line, kind, name))
    return groups


def stem(path):
    return re.sub(r"[^A-Za-z0-9]+", "_", path).strip("_")


def planned(paths):
    heads = ["Lean/0" + str(n) + "_" for n in range(1, 7)]
    heads += [
        "Lean/",
        "ProgramVerification/Lean/",
        "Coq/",
        "ProgramVerification/CoqPLF/",
        "HOL/",
        "ProgramVerification/HOL4CakeML/",
        "Megalodon/",
        "MM0/",
        "PLFA/",
        "DeduktiLambdapi/",
        "Micromath/",
        "CrossSmoke/",
    ]
    return sorted(
        paths,
        key=lambda p: (next(i for i, k in enumerate(heads) if p.startswith(k)), p),
    )


def record(path, line, kind, name, status, key, reason, size=0, target="", body_id=""):
    detail = re.sub(r"\x1b\[[0-9;]*m", "", str(reason))
    detail = re.sub(r"(?<![\w.])/(?:[\w.+-]+/)+([\w.+-]+)", r"\1", detail)
    detail = " ".join(detail.split())
    return dict(
        source=path,
        line=line,
        kind=kind,
        name=name,
        status=status,
        capability=key,
        detail=detail[:380],
        transform_chars=size or "",
        target=target,
        body_id=body_id,
    )


def fingerprint(nodes, index):
    # A proof identity covers all referenced expression nodes, independently of other declarations.
    seen = {}

    def sig(i):
        if i not in seen:
            t = nodes[int(i)]
            h, *args = t
            if h in ("app", "apply", "lambda", "pi", "let", "cast"):
                args = list(map(sig, args))
            elif h == "projection":
                args = [*args[:-1], sig(args[-1])]
            elif h == "case":
                ind, ps, (n, r), iv, v, bs = args[:6]
                args = [
                    ind,
                    list(map(sig, ps)),
                    (n, sig(r)),
                    list(map(sig, iv)),
                    sig(v),
                    [(k, sig(b)) for k, b in bs],
                ]
            elif h in ("fix", "cofix"):
                args = [*args[:-2], list(map(sig, args[-2])), list(map(sig, args[-1]))]
            seen[i] = hashlib.sha256(
                json.dumps([h, *args], ensure_ascii=False).encode()
            ).hexdigest()
        return seen[i]

    return sig(index)


def capability_for(error, message):
    """Classify a stopped import by the actual dependency of the source proof."""
    if "Lean.Omega." in message or "Stdlib.micromega." in message:
        return "linear-arithmetic-certificate"
    if "WellFounded.Nat.fix" in message:
        return "well-founded-recursion"
    if error == "library-interpretation" and message in ("Monad", "Bind.bind"):
        return "monad-dictionary"
    return error


def ast_file(path, group, work, shared):
    lean = path.endswith(".lean")
    names = [r[2] for r in group]
    if lean:
        nodes, entries, helpers, families, source_levels = lean_export(
            path, names, work
        )
        from vector_matchers import certified_matchers

        vector_views = certified_matchers(path, nodes, helpers, families, work)
        ns = LeanChapter(path).namespace
        qualify = lambda n: ((ns + ".") if ns else "") + (
            ("pinned_" + n.replace("#", "_")) if "#" in n else n
        )
    else:
        if "rocq" not in shared:
            shared["rocq"] = rocq_terms.build_plugin(shared["work"])
        nodes, entries, families, levels, helpers = rocq_terms.export(
            path, names, work, shared["rocq"]
        )
        qualify = lambda n: "CourseOriginal." + n
    targets = ["rocq", "agda"] if lean else ["lean"]
    if lean and any(n[0] == "constant" and n[1] in ("Quot", "funext") for n in nodes):
        targets.append("agda-cubical")
    lanes = []
    for target in targets:
        folder = work / target
        folder.mkdir()
        checker = Transfer(
            ["agda" if target == "agda-cubical" else target],
            folder,
            cubical=target == "agda-cubical",
            symbolic=lean
            and any(source_levels.values())
            or not lean
            and any(levels.values()),
        )
        if lean:
            checker.lean_source()
        reader = (
            LeanTerms(nodes, helpers, checker, families, source_levels)
            if lean
            else rocq_terms.RocqTerms(nodes, checker, families, helpers)
        )
        if lean and vector_views:
            reader.known.update(vector_views)
            for family in families:
                if family in ("ICL06.Vec", "PVLean.Vec"):
                    reader.known.update(
                        {family + ".below": "vecBelow", family + ".brecOn": "vecBrec"}
                    )
            from lesson import source_forms
            from common import HERE

            for f in source_forms(HERE / "vector.tcalc"):
                if f[0] == "compute":
                    checker.m.setup([f])
                else:
                    tag, k, ty, *rest = f
                    checker.m.checker.declare(
                        k, ty, rest[0] if tag == "transparent" else None
                    )
                    checker.words["agda" if target == "agda-cubical" else target][k] = (
                        rest[-1]
                    )
        lanes.append((target, checker, reader))
    results = []
    from common import timed_items

    for line, kind, n in timed_items(group, shared, path, lambda r: r[2]):
        ty, b = entries[n]
        identity = fingerprint(nodes, b)
        accepted = []
        fail = []
        sizes = {}
        dependencies = {}
        for target, checker, reader in lanes:
            checker.side_evidence.clear()
            try:
                if lean:
                    reader.begin(qualify(n))
                else:
                    reader.begin(qualify(n), levels[n])
                T = reader.term(ty)
                body = reader.term(b)
                sizes[target] = len(display(body))
                alias, _, _ = checker.add(n, T, body)
                sizes[target] = len(display(checker.last_wire)) + checker.evidence_size
                reader.known[qualify(n)] = alias
                if not lean and levels[n] == 1:
                    reader.scheme_bodies[qualify(n)] = (T, body)
                accepted.append(target)
                dependencies[target] = checker.receiver_assumptions
            except Missing as e:
                capability = capability_for(e.capability, str(e))
                reader.blocked[qualify(n)] = (capability, str(e))
                fail.append((target, capability, str(e)))
        if (
            lean
            and not any(target.startswith("agda") for target in accepted)
            and any(
                x[0] == "constant" and x[1] in ("propext", "Subtype", "rfl", "Eq.refl")
                for x in nodes
            )
        ):
            # A different receiver world requires evidence that every proposition is a subsingleton.
            # Only try the explicit-proposition interface when the declaration binds one.
            from hprop_import import interpret as hprop

            def prop_parameter(t):
                if not isinstance(t, tuple) or t[0] != "forall":
                    return False
                return any(
                    x == "Prop"
                    or isinstance(x, tuple)
                    and x[0] == "forall"
                    and x[-1] == "Prop"
                    for _, x in t[1]
                ) or prop_parameter(t[2])

            d = work / "hprop"
            d.mkdir(exist_ok=True)
            cp = Transfer(["agda"], d, cubical=True)
            cp.receiver_label = "agda-hprop"
            cp.lean_source()
            hr = LeanTerms(nodes, helpers, cp, families, source_levels)
            hr.known["propext"] = "extP"
            original = None
            try:
                hr.begin(qualify(n))
                original = hr.term(ty)
                if prop_parameter(original):
                    ht, hb = hprop(original), hprop(hr.term(b), as_type=False)
                    cp.add(n, ht, hb)
                    accepted.append("agda-hprop")
                    sizes["agda-hprop"] = len(display(cp.last_wire))
                    dependencies["agda-hprop"] = set()
            except Missing as error:
                if prop_parameter(original):
                    fail.append(("agda-hprop", error.capability, str(error)))
        if not lean and levels[n] > 1:
            from cumulative_import import check as cumulative

            d = work / "cumulative"
            d.mkdir(exist_ok=True)
            try:
                sizes["agda-cumulative"] = cumulative(nodes, entries, levels, n, d)
                accepted.append("agda-cumulative")
                dependencies["agda-cumulative"] = set()
            except (Missing, ValueError, KeyError, StopIteration) as error:
                fail.append(("agda-cumulative", "universe-instance", str(error)))
        if accepted:
            status = (
                "relative" if all(dependencies[t] for t in accepted) else "accepted"
            )
            key = ""
            details = []
            details += [
                t + " receiver assumptions " + ", ".join(sorted(a))
                for t, a in dependencies.items()
                if a
            ]
            details.extend(f"{target} open: {cap}: {msg}" for target, cap, msg in fail)
            size = sizes[accepted[0]]
        else:
            status = "open"
            # A receiver with a declared quotient theory can get beyond ordinary Agda.
            ordered = sorted(fail, key=lambda x: x[0] != "agda-cubical")
            key = ordered[0][1]
            details = list(dict.fromkeys(f"{cap}: {msg}" for _, cap, msg in ordered))
            size = next(iter(sizes.values()), 0)
        results.append(
            record(
                path,
                line,
                kind,
                n,
                status,
                key,
                "; ".join(details),
                size,
                "+".join(accepted) if accepted else "+".join(targets),
                identity,
            )
        )
    return results


def run_course(
    out, filters, save=None, name=None, timings=None, rulec=None, rulec_runtime=None
):
    from time import perf_counter

    groups = source_groups()
    all_results = []
    from live_tools import tool_session

    with tempfile.TemporaryDirectory() as root, tool_session(root):
        base = Path(root)
        shared = {"work": base}
        if rulec is not None:
            from compiled_normalization import CETTA_SOURCE

            shared["rulec"] = rulec.resolve()
            shared["rulec_runtime"] = (
                rulec_runtime.resolve() if rulec_runtime else CETTA_SOURCE
            )
            shared["rulec_images"] = {}
        if timings is not None:
            shared["timings"] = timings
        for lang in ("rocq", "lean", "agda"):
            Transfer([lang], base).compile(lang, [])
        for path in planned(groups):
            if filters and not any(path.startswith(k) for k in filters):
                continue
            started = perf_counter()
            work = base / stem(path)
            work.mkdir()
            import common

            common.selection = (name, save, path) if save else None
            if path.endswith((".lean", ".v")):
                results = ast_file(path, groups[path], work, shared)
            else:
                from other_sources import external

                results = external(path, groups[path], work, shared)
            from measure import baseline

            expected = [n for _, _, n in groups[path]]
            if Counter(r["name"] for r in results) != Counter(expected):
                raise ValueError(f"{path}: lost source declarations")
            for r in results:
                chars, ref = baseline(path, r["name"])
                r["natural_chars"] = chars
                r["natural_reference"] = ref
                r["length_ratio"] = (
                    round(r["transform_chars"] / chars, 2)
                    if chars
                    and r["transform_chars"]
                    and r["status"] in ("accepted", "relative", "specialized")
                    else ""
                )
            if timings is not None:
                timings[path] = {"total_s": perf_counter() - started}
            all_results += results
            print(path, dict(Counter(r["status"] for r in results)), flush=True)
    return all_results


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("source", nargs="*")
    p.add_argument("--out", type=Path, required=True)
    p.add_argument(
        "--save",
        type=Path,
        help="retain the selected native program and receiver files",
    )
    p.add_argument("--name", help="exact source declaration to retain")
    p.add_argument(
        "--rulec", type=Path, help="compile the ground HOL evaluation witnesses"
    )
    p.add_argument(
        "--rulec-runtime", type=Path, help="root containing the rulec binder runtime"
    )
    p.add_argument(
        "--timings",
        type=Path,
        help="write chapter times and HOL proof-stage measurements",
    )
    a = p.parse_args()
    if bool(a.save) != bool(a.name):
        p.error("--save and --name must be used together")
    timings = {}
    if a.rulec_runtime and not a.rulec:
        p.error("--rulec-runtime requires --rulec")
    rows = run_course(
        a.out, a.source, a.save, a.name, timings, a.rulec, a.rulec_runtime
    )
    if not rows:
        p.error("no source rows")
    a.out.parent.mkdir(parents=True, exist_ok=True)
    if a.name and not any(r["name"] == a.name for r in rows):
        p.error("no source declaration matched --name")
    from summary import write

    write(rows, a.out)
    if a.timings:
        a.timings.write_text(json.dumps(timings, indent=2) + "\n")
    print(dict(Counter(r["status"] for r in rows)))


if __name__ == "__main__":
    main()
