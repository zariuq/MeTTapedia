"""Measure selected calls and exercise declarations in their own formal environments."""

from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
import csv
import json
import os
from pathlib import Path
import tempfile
from gslt_negative_selectors import NO_SOURCE


# These are deliberately malformed declarations. Reaching an unrelated
# valid selector in the same file cannot discharge the negative control.
INVALID_CONTEXTS = {
    ("fixtures/modules/gslt/refused_exports.module", "Machine"): "undeclared context sort",
    ("fixtures/rule_origins.module", "Duplicate"): "a join of declarations that collide",
    ("fixtures/stage_transport.module", "Colliding"): "a join of declarations that collide",
}


# The generic argument of a parameterized declaration can be too weak
# for a particular use. Require the exact failed obligation as well as
# a successful application. Sharing every argument is also a test, not
# a default semantics for joining theories.
def context_obstacle(source, theory, sharing):
    """Return a native diagnostic, a Lean diagnostic and the required supply."""
    collision = 'a join of declarations that collide" (collision (lbl '
    unknown = 'an export renaming a sort the theory does not declare" '
    formation = f'(lowering (gslt:refused "{NO_SOURCE}" '
    unresolved = "unresolved dependent movement or inference"
    if source.startswith("library/"):
        source = "library/" + Path(source).name
    match source, theory, sharing:
        case "fixtures/modules/gslt/refused_exports.module", "Machine", "independent":
            return ('undeclared context sort" ("Open" "x" "Elem")', unresolved,
                    "Open expects Elem after that sort has been renamed.")
        case "fixtures/rule_origins.module", "Duplicate", "independent":
            return (collision + 'rewrite "Pick@2"', "collide at Pick",
                    "One theory declares two conflicting rules named Pick.")
        case "fixtures/stage_transport.module", "Colliding", "independent":
            return (collision + 'sort "Term"', "two distinct declarations introduce the same name",
                    "Initial is instantiated twice with the same sort names.")
        case "fixtures/stage_transport.module", "Final", "independent":
            return (unknown + '"Expr"', "unknown declaration Expr", "Later supplies Expr before Final.")
        case "fixtures/logical_framework/dependent.module", "RenameProofs", "independent":
            return (unknown + '"Term"', "unknown declaration Term", "RelocateProofs supplies Term first.")
        case "fixtures/modules/gslt/GenericInstance.module", "Processes", "independent":
            return (formation + '"Emit"', unresolved, "Built supplies Zero as well as the channel.")
        case "library/UnivAlg.module", ("AbelianGroup" | "Rig" | "Ring"), "independent":
            return (collision + 'sort "Elem"', "two distinct declarations" if theory == "Rig" else "join collision",
                    "The two algebra structures need the same carrier.")
        case "library/UnivAlg.module", ("Rig" | "Ring"), "shared":
            # The equation elaborator can encounter the lost operation
            # before the module evaluator reports the conflicting label.
            return (collision + 'term "Zero"', "CommutativeMonoid:equation" if theory == "Rig" else "join collision",
                    "FreeRing shares the carrier while keeping the additive and multiplicative monoids distinct.")
        case "module/OrientedRho.module", "OrientedRho", "shared":
            return (collision + 'sort "Proc"', "join collision",
                    "The Proc and Data carriers require distinct instances.")
        case "module/MeTTaToMegalodon.module", "ComposeOver", ("independent" | "shared"):
            return (collision + 'sort "LSExpr"', "join collision",
                    "Translation shares the intermediate signature through the two arguments.")
        case "module/MeTTaToLean.module", "RulesOver", "independent":
            return (formation + '"M2L-NM-NAT"', unresolved, "Bridge supplies the name constructors.")
        case "module/LeanToLeanExport.module", "RulesOver", "independent":
            return ('undeclared context sort" ("L2LE-WO-BVAR-PROJ" "pk" "LProjKind")', unresolved,
                    "Bridge supplies the projection kind used in the exported syntax.")
        case "module/LeanExportToMegalodon.module", "ReadingOver", "independent":
            return ('("LeanExport.AST" "p" "KernelPrim.Prim")', "not an instance of KernelPrim.Prim",
                    "Reading supplies the kernel's primitive declarations.")
    return None


def verify_contexts(options, tested, concrete):
    rows = []
    for key, name, mode, _, status, note, native in tested:
        owner = key, name
        expected = context_obstacle(key, name, mode)
        if expected is None and status == "checked":
            continue
        supplied = ",".join(sorted(concrete[owner]))
        matches = bool(expected and status == "review-refusal" and expected[0] in native and
                       expected[1] in note and bool(supplied) == (owner not in INVALID_CONTEXTS))
        rows.append((key, name, mode, status, expected[2] if expected else "unexplained",
                     supplied, native, note, matches))
    write_table(options.work / "context-refusals.tsv",
                ["file", "theory", "sharing", "status", "requirement", "verified_by", "native", "lean",
                 "matched"], sorted(rows))
    matched = sum(r[-1] for r in rows)
    print(f"Generated context refusals {matched}/{len(rows)}")
    return matched == len(rows)


def inventory(options, runtime, paths, text, append=False):
    """The compiled grammar reader supplies expression trees and source spans."""
    env = dict(os.environ, CETTA_ROOT=str(runtime), CETTA_BIN=str(options.cetta))
    def batch(keys):
        try:
            rows = text([options.checker, "--declarations", *(paths[k] for k in keys)], options.timeout, env)
            return list(zip(keys, map(json.loads, rows), strict=True))
        except (ValueError, OSError) as exc:
            if len(keys) == 1:
                return [(keys[0], {"error": str(exc)})]
            return sum((batch([key]) for key in keys), [])

    # Short jobs first for a prompt inventory, then isolate larger files.
    ordered = sorted(paths, key=lambda x: paths[x].stat().st_size)
    with ThreadPoolExecutor(options.jobs) as pool, (options.work / "declarations.jsonl").open("a" if append else "w") as out:
        waiting = []
        small = []
        for key in ordered:
            if paths[key].stat().st_size > 8192:
                waiting.append(pool.submit(batch, [key]))
            else:
                small.append(key)
                if len(small) == 5:
                    waiting.append(pool.submit(batch, small))
                    small = []
        if small:
            waiting.append(pool.submit(batch, small))
        data = {}
        for task in as_completed(waiting):
            for key, value in task.result():
                data[key] = value
                out.write(json.dumps([key, value], ensure_ascii=False) + "\n")
            out.flush()
    return data



def imported(options, runtime, paths, data, text):
    """Include the dependency signatures used by formal arguments.
    A file supplied alongside a repaired import has no standalone
    selector in the corpus, but can participate in a checked application.
    """
    search = (options.gslt_source / "module", options.gslt_source / "examples", *options.library)
    known = {p.resolve() for p in paths.values()}
    while True:
        extra = {}
        for key, info in sorted(data.items()):
            for _, name in info.get("imports", []):
                hit = next(((p / name).resolve() for p in (paths[key].parent, *search)
                            if (p / name).is_file()), None)
                if hit is None or hit in known:
                    continue
                known.add(hit)
                extra[f"library/{len(known)}/{hit.name}"] = hit
        if not extra:
            return
        paths.update(extra)
        data.update(inventory(options, runtime, extra, text, append=True))


def write_table(path, columns, rows):
    with path.open("w", newline="") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(columns)
        report.writerows(rows)


def supplied_requests(cases):
    """A repaired module can supply several independently selected theories.

    Keep each occurrence so the inventory can detect a repeated request.
    """
    return [(key, app.name, name, notation)
            for key, _, app, pick, notation in cases if pick is not None
            for name in (sorted(pick) if isinstance(pick, set) else [pick])]


def declarations(options, runtime, corpus, changes, inputs, text, run_file):
    with tempfile.TemporaryDirectory(dir=options.work) as temporary:
        temp = Path(temporary)
        cases = list(inputs(options, runtime, corpus, temp, changes))
        files = {k: file for k, file, _, pick, _ in cases if pick is None}
        supplied = supplied_requests(cases)
        data = inventory(options, runtime, files, text)
        imported(options, runtime, files, data, text)
        return measure(options, runtime, corpus, temp, Index(options, files, data, supplied), run_file)


def occurrences(expr):
    """Report each application in syntax order, including nested and unused arguments."""
    match expr:
        case ["ref", _] | ["extend", None]:
            return
        case ["apply", path, args]:
            yield path, len(args)
            for x in args:
                yield from occurrences(x)
        case ["join", x, y] | ["let", _, x, y]:
            yield from occurrences(x)
            yield from occurrences(y)
        case ["extend", x]:
            yield from occurrences(x)
        case _:
            raise ValueError(f"unknown application expression {expr}")


class Index:
    def __init__(self, options, paths, data, supplied):
        self.paths = paths
        self.data = data
        self.supplied = supplied
        self.where = {file.resolve(): name for name, file in paths.items()}
        self.theories = {(key, t["name"]): t for key, d in data.items() for t in d.get("theories", [])}
        self.roots = [options.gslt_source / "module", options.gslt_source / "examples", *options.library]

    def resolve(self, owner, path, extra=()):
        for qualifier in path[:-1]:
            source = dict(self.data[owner]["imports"]).get(qualifier)
            if source is None:
                raise ValueError(f"unknown qualifier {qualifier} in {owner}")
            found = next(((p / source).resolve() for p in (self.paths[owner].parent, *extra, *self.roots)
                          if (p / source).is_file()), None)
            if found not in self.where:
                raise ValueError(f"missing imported declaration file {source} in {owner}")
            owner = self.where[found]
        ref = owner, path[-1]
        if ref not in self.theories:
            raise ValueError(f"unknown theory {ref}")
        return ref

    def qualify(self, root, target):
        if root == target[0]:
            return target[1]
        for alias, _ in self.data[root]["imports"]:
            try:
                if self.resolve(root, (alias, target[1])) == target:
                    return f"{alias}.{target[1]}"
            except ValueError:
                continue
        raise ValueError(f"no direct import of {target[0]} in {root}")

    def example(self, root, shared):
        """Recursively open each formal in the lexical scope of its declaring interface."""
        lets = {}
        def invoke(target, prior):
            if target in prior:
                raise ValueError(f"cyclic formal context {target}")
            if shared and target in lets:
                return lets[target][0]
            args = [invoke(self.resolve(target[0], path), [*prior, target])
                    for _, path in self.theories[target]["params"]]
            call = f"{self.qualify(root[0], target)}({','.join(args)})"
            if shared and prior:
                local = "witness" + str(len(lets))
                lets[target] = (local, call)
                return local
            return call
        conclusion = invoke(root, [])
        return "".join(f"let {x} = {body} in " for x, body in lets.values()) + conclusion

    def generate(self, key, work):
        original = self.paths[key].read_text()
        # The grammar records both character and byte coordinates. All
        # preceding Unicode is preserved verbatim in the copied prefix.
        candidates = [i for i in self.data[key]["end"] if i and original[:i].endswith("}")]
        if not candidates:
            raise ValueError(f"no theory boundary in {key}: {self.data[key]['end']}")
        stop = candidates[0]
        if len(original[:stop].encode("utf-8")) != self.data[key]["end"][1]:
            raise ValueError(f"the character and byte offsets disagree in {key}")
        fresh = "ContextProbe"
        while fresh in original:
            fresh += "X"
        probes = {}
        for t in self.data[key]["theories"]:
            if not t["params"]:
                continue
            root = (key, t["name"])
            for shared in (False, True):
                if shared and len(t["params"]) < 2:
                    continue
                call = self.example(root, shared)
                label = fresh + str(len(probes))
                probes[label] = (t["name"], "shared" if shared else "independent", call)
        appendix = "".join(f"\n  Theory {name}() {{ {call} }}\n" for name, (_, _, call) in probes.items())
        generated = work / self.paths[key].name
        generated.write_text(original[:stop] + appendix + original[stop:])
        return probes, generated


def run_contexts(options, runtime, corpus, folder, index, run_file):
    candidates = [k for k, shape in index.data.items()
                  if any(row["params"] for row in shape.get("theories", []))]
    def run(key):
        try:
            with tempfile.TemporaryDirectory(dir=folder) as location:
                work = Path(location)
                probes, app = index.generate(key, work)
                rows = run_file(options, runtime, corpus, work, key, index.paths[key], app, set(probes), "()")
                return [(key, *probes[row["selector"]], row["status"], row["detail"], row["message"])
                        for row in rows]
        except (ValueError, KeyError, OSError) as exc:
            return [(key, "", "", "", "error", str(exc), "")]
    results = []
    with ThreadPoolExecutor(options.jobs) as pool, (options.work / "contexts.tsv").open("w") as out:
        report = csv.writer(out, delimiter="\t", lineterminator="\n")
        report.writerow(["file", "theory", "sharing", "expression", "status", "lean", "native"])
        jobs = [pool.submit(run, k) for k in sorted(candidates, key=lambda x: index.paths[x].stat().st_size)]
        for job in as_completed(jobs):
            rows = job.result()
            results.extend(rows)
            report.writerows(rows)
            out.flush()
    return results


def dependency_ledger(options, runtime, corpus, folder, index, run_file):
    """Check all selectors in files discovered transitively by the grammar."""
    fields = ("file", "application", "selector", "parameters", "notation",
              "status", "native", "result", "detail", "message")
    rows = []
    for key, file in sorted(index.paths.items()):
        if not key.startswith("library/"):
            continue
        with tempfile.TemporaryDirectory(dir=folder) as temp:
            for row in run_file(options, runtime, corpus, Path(temp), key, file, file, None, "()"):
                rows.append({field: "" if v is None else str(v) for field, v in row.items()})
    write_table(options.work / "dependencies.tsv", fields, [[row[k] for k in fields] for row in rows])
    return rows


def measure(options, runtime, corpus, folder, index, run_file):
    data = index.data
    broken = [(key, info["error"]) for key, info in data.items() if "error" in info]
    write_table(options.work / "unread.tsv", ["file", "reason"], broken)
    print(f"Parsed {len(data) - len(broken)} of {len(data)} files", flush=True)
    imports = dependency_ledger(options, runtime, corpus, folder, index, run_file)
    tested = run_contexts(options, runtime, corpus, folder, index, run_file)
    return summarize(options, index, tested, broken, imports)


def inventory_delta(index, observed, tested):
    """Compare occurrences before indexing by name can erase duplicates.

    Every file has a default request, even if it is a library or one of
    its imports is missing. Each concrete supply and each generated
    context must be checked with exactly the requested operands.
    """
    expected = Counter()
    for key, doc in index.data.items():
        expected[key, "", "", "0", "()", "", ""] += 1
        for theory in doc.get("theories", []):
            name, arity = theory["name"], len(theory["params"])
            expected[key, "", name, str(arity), "()", "", ""] += 1
            if not arity:
                continue
            for mode in (["independent", "shared"] if arity > 1 else ["independent"]):
                call = index.example((key, name), mode == "shared")
                expected[key, "", name, "0", "()", mode, call] += 1
    for key, app, name, notation in index.supplied:
        expected[key, app, name, "0", notation, "", ""] += 1
    actual = Counter((r["file"], r.get("application", ""), r["selector"], r["parameters"],
                      r.get("notation", "()"), "", "") for r in observed)
    actual.update((key, "", name, "0", "()", mode, call) for key, name, mode, call, *_ in tested)
    return [(*k, expected[k], actual[k]) for k in sorted(expected.keys() | actual.keys())
            if expected[k] != 1 or actual[k] != 1]


def summarize(options, index, tested, broken, imports):
    with options.contexts.open() as ledger:
        observed = list(csv.DictReader(ledger, delimiter="\t"))
    observed.extend(imports)
    differences = inventory_delta(index, observed, tested)
    write_table(options.work / "differences.tsv",
                ["file", "application", "selector", "arity", "notation", "sharing", "expression",
                 "expected", "observed"], differences)
    if differences:
        print(f"{len(differences)} declaration or application count differences", differences[:3])
        return 1
    raw = {(r["file"], r["selector"]): r for r in observed if not r["application"]}
    statuses = {k: v["status"] for k, v in raw.items()}
    concrete = defaultdict(set)
    relations = defaultdict(list)
    calls = []
    for key, entry in index.data.items():
        if "error" in entry:
            continue
        owners = [(row["name"], row["body"]) for row in entry["theories"]]
        owners += [("", entry["entry"])] if entry["entry"] else []
        for name, expr in owners:
            owner = key, name
            # An interface states what a caller must supply. Only a
            # checked installation supplies evidence for its dependencies.
            if statuses.get(owner) == "checked":
                concrete[owner].add("authored")
            for seq, (path, count) in enumerate(occurrences(expr)):
                issue = ""
                try:
                    target = index.resolve(key, path)
                    if len(index.theories[target]["params"]) != count:
                        issue = "wrong argument count"
                    else:
                        relations[owner].append(target)
                except ValueError as exc:
                    issue = str(exc)
                calls.append((owner, seq, ".".join(path), count, issue))

    for key, name, sharing, _, status, _, _ in tested:
        if status == "checked":
            concrete[(key, name)].add("formal-" + sharing)
    pending = list(concrete)
    while pending:
        owner = pending.pop()
        for target in relations[owner]:
            if concrete[owner] - concrete[target]:
                concrete[target].update(concrete[owner])
                pending.append(target)
    # Match the caller's library precedence, including the directory
    # of a supplied source. The same application can import a different
    # file with the same basename when reading a second source tree.
    for row in observed:
        if not row["application"] or row["status"] != "checked" or row["file"] not in index.paths:
            continue
        matching = [k for k in index.paths if index.paths[k].name == row["application"]]
        if len(matching) != 1:
            continue
        roots = (index.paths[row["file"]].parent,)
        pending = [(matching[0], row["selector"])]
        seen = set()
        while pending:
            owner = pending.pop()
            if owner in seen:
                continue
            seen.add(owner)
            concrete[owner].add("supplied")
            for path, _ in occurrences(index.theories[owner]["body"]):
                pending.append(index.resolve(owner[0], path, roots))
    # A default entry consisting of just T() can be opened through
    # a checked use of T with supplied operations or notation. Joining
    # additional theories here would require checking that join itself.
    for key, entry in index.data.items():
        match entry.get("entry"):
            case ["apply", [name], []] if statuses.get((key, "")) == "review-refusal":
                if "supplied" in concrete[key, name]:
                    concrete[key, ""].add("supplied-entry")
    measures = []
    for owner, seq, name, count, issue in calls:
        hosts = ",".join(sorted(concrete[owner]))
        status = statuses.get(owner, "")
        decision = ("unresolved" if issue else "checked" if hosts else
                    "negative-owner" if status == "both-refused" or owner in INVALID_CONTEXTS else
                    "unverified")
        measures.append((*owner, seq, name, count, hosts, status, issue, decision))
    write_table(options.work / "occurrences.tsv",
                ["file", "owner", "position", "application", "arity", "checked_in", "selector",
                 "resolution", "decision"], sorted(measures))
    controls = {(k, name): status for k, name, mode, _, status, _, _ in tested if mode == "independent"}
    parameters = []
    errors = []
    for (key, name), t in index.theories.items():
        if not t["params"]:
            continue
        what = key, name
        generic = controls.get(what, "missing")
        reached = ",".join(sorted(concrete[what]))
        reason = INVALID_CONTEXTS.get(what)
        if reason is not None:
            decision = "expected-refusal"
            if reached or not any(k == key and n == name and m == "independent" and status == "review-refusal"
                                  and note and reason in native
                                  for k, n, m, _, status, note, native in tested):
                errors.append(what)
        elif generic == "checked":
            decision = "checked-independent"
        elif generic == "review-refusal" and reached:
            decision = "checked-with-supply"
        else:
            decision = "unverified"
            errors.append(what)
        named = raw.get(what, {})
        if (named.get("status") != "needs-arguments" or
                named.get("parameters") != str(len(t["params"])) or
                "wrong number of arguments" not in named.get("detail", "") or
                "another number of arguments than it takes" not in named.get("message", "")):
            errors.append(what)
        parameters.append((key, name, len(t["params"]), generic, reached, decision, reason or ""))
    write_table(options.work / "parameters.tsv",
                ["file", "theory", "arity", "independent", "checked_in", "decision", "refusal"],
                sorted(parameters))
    totals = Counter(row[4] for row in tested)
    print(f"{len(parameters)} parameterized declarations, {len(measures)} calls. "
          f"{sum(bool(row[4]) for row in parameters)} declarations reached in checked contexts.")
    print(" ".join(f"{key}={totals[key]}" for key in sorted(totals)))
    print("Application sites", dict(Counter(r[-1] for r in measures)))
    if not verify_contexts(options, tested, concrete):
        return 1
    if broken or any(r["status"] not in {"checked", "open-interface", "needs-arguments", "needs-selector"}
                     for r in imports):
        return 1
    if any(row[-1] not in {"checked", "negative-owner"} for row in measures):
        return 1
    if errors or not parameters:
        print("Unverified parameters", sorted(set(errors)))
        return 1
    return int(bool(set(totals) - {"checked", "review-refusal"}))
