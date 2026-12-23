#!/usr/bin/env python3
"""Check independent legacy-to-module proposals without writing to the package cache."""

import argparse
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import difflib
from graphlib import TopologicalSorter
from hashlib import file_digest, sha256
import json
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory
from threading import Lock

from freeze_lean_imports import observes_source_location, reads_elaboration_files
from lean_module_paths import module_file
from lean_lake_trace import recorded_dependency_hash, stamp
from lean_script_runner import script_command


TOOLS = Path(__file__).resolve().parent
ADDED_IMPORT_FLAGS = (
    "--add-meta-import=", "--add-all-import=", "--add-meta-all-import=",
    "--add-import=", "--add-public-import=", "--add-public-meta-import=",
)
PRIVATE_PROMOTION_FLAGS = (
    "--promote-private-type=", "--promote-private-value=", "--promote-private-theorem=",
)


def write_source(path, data, guard_source_copy=None):
    with guard_source_copy(data) if guard_source_copy else nullcontext():
        path.write_bytes(data)


def artifact_parts(obj, available=Path.exists):
    groups = ((".olean", ".olean.server", ".olean.private"), (".ir.sig", ".ir"))
    return [[str(p) for suffix in group if available(p := obj.with_suffix(suffix))] for group in groups]


class SharedArtifactObserver:
    """Observe common artifact bundles once, then seal the batch before publishing."""

    def __init__(self):
        self.lock = Lock()
        self.bundles = {}
        self.identities = {}
        self.dependencies = defaultdict(set)
        self.sealed = False

    def observe(self, module, obj):
        with self.lock:
            if self.sealed:
                raise ValueError("the artifact batch has already been sealed")
            if obj not in self.bundles:
                identities = {}

                def available(path):
                    identities[path] = stamp(path)
                    return identities[path] is not None

                self.bundles[obj] = artifact_parts(obj, available)
                self.identities[obj] = identities
            self.dependencies[module].add(obj)
            return self.bundles[obj]

    def seal(self):
        with self.lock:
            self.sealed = True
            changed = {obj for obj, identities in self.identities.items()
                       if any(stamp(path) != saved for path, saved in identities.items())}
            return {module for module, dependencies in self.dependencies.items() if changed & dependencies}


def transitive_imports(graph, root):
    seen = set()
    todo = list(graph[root]["imports"])
    while todo:
        n = todo.pop()
        if n not in seen:
            if n not in graph:
                raise ValueError(f"{root}: missing compiled import {n}")
            seen.add(n)
            todo.extend(graph[n]["imports"])
    return seen


def added_imports(options):
    return [option.split("=", 1)[1] for option in options if option.startswith(ADDED_IMPORT_FLAGS)]


def stacked_order(graph, names, policies):
    """Include additional imports when computing the transitive lifetime of a proposal."""
    plan = dict(graph)
    for name, options in policies.items():
        extra = added_imports(options)
        if extra:
            plan[name] = dict(plan[name], imports=[*plan[name]["imports"], *extra])
    selected = set(names)
    needs = {n: sorted(transitive_imports(plan, n) & selected) for n in names}
    order = list(TopologicalSorter(needs).static_order())
    last = {provider: i for i, reader in enumerate(order) for provider in needs[reader]}
    return order, needs, last


def extract_contract(package, temp, module, parts, import_map, label, tools=TOOLS, commands=None,
                     run_command=subprocess.run):
    req = temp / "extract.json"
    files = parts[0]
    spec = {"name": module, "olean": files[0]}
    if len(files) == 3:
        spec.update(oleanServer=files[1], oleanPrivate=files[2])
    req.write_text(json.dumps(dict(modules=[spec], importMap=str(import_map), checkAxioms=True)))
    output = temp / (label + ".jsonl")
    extractor = commands["extract_lean_index.lean"] if commands else ["lean", "--run", tools/"extract_lean_index.lean"]
    run_command([*extractor, "--request", req, "--output", output],
                cwd=package, stdout=subprocess.DEVNULL, check=True)
    data = json.loads(output.read_bytes())
    # Implementation-generated declarations are checked by the strict interface checker.
    public = [d for d in data["decls"] if d["inPublicOlean"] and not d["isPrivate"] and not d["isGenerated"]]
    if any(d["checkedAxioms"] is None or d["defeqTags"] is None for d in public):
        raise ValueError(f"{module}: missing checked axiom footprint or reduction tags")
    # Ordinary callers may reduce exposed data. Elaborators execute meta code through IR.
    return {d["name"]: (d["declKind"], d["visibility"], d["checkedAxioms"], d["isMeta"],
                        d["isExposed"] if not d["isMeta"] else None, d["defeqTags"]) for d in public}


def observe_public_congruences(checker, import_map, module, baseline, names, package, log,
                               run_command=subprocess.run):
    observed = run_command([*checker, "--import-map", import_map, "--observe-congruences",
                            module, baseline, *names], cwd=package, capture_output=True,
                           text=True, errors="replace")
    log.write(observed.stdout)
    log.write(observed.stderr)
    if observed.returncode:
        return {}
    rows = [json.loads(line) for line in observed.stdout.splitlines()]
    if sorted(row["name"] for row in rows) != sorted(names):
        raise ValueError(f"{module}: unexpected realized congruence declarations")
    return {row["name"]: (row["kind"], row["visibility"], sorted(row["axioms"]),
                          row["meta"], row["exposed"], row["defeqTags"]) for row in rows}


def comparison_failure(output):
    """Distinguish a reported declaration difference from an interrupted check."""
    kinds = set()
    for line in output.splitlines():
        if line.startswith("excessive memory consumption detected at "):
            return "checker_resource_limit"
        if not line.startswith("{"):
            continue
        try:
            diagnostic = json.loads(line)
        except json.JSONDecodeError:
            continue
        if isinstance(diagnostic, dict) and isinstance(diagnostic.get("kind"), str):
            kinds.add(diagnostic["kind"])
    if "resource_limit" in kinds:
        return "checker_resource_limit"
    if "comparison_failure" in kinds:
        return "interface_differences"
    return "checker_failed"


def trial(package, repository, graph, name, release, output, tools, options, candidate_graph=None, releases=None,
          proposal_dir=None, commands=None, retain=None, *, proposal_source=None,
          guard_source_copy=None, stream_proposals=False,
          relocated_private_scopes=(), artifact_observer=None, setup_store=None,
          run_command=subprocess.run):
    if proposal_dir is not None and proposal_source is not None:
        raise ValueError("provide a proposal directory or proposal bytes")
    rel = module_file(name, ".lean")
    source = package / rel.with_suffix(".lean")
    source_stamp = stamp(source)
    original = source.read_bytes()
    if sha256(original).hexdigest() != release[1]:
        return {"status": "source_changed"}
    text = original.decode()
    if reads_elaboration_files(text) or observes_source_location(text):
        return {"status": "requires_source_location"}
    proposed_graph = candidate_graph if candidate_graph is not None else graph
    if name not in proposed_graph or proposed_graph[name]["imports"] != graph[name]["imports"]:
        return {"status": "changed_target_imports"}
    candidate_deps = transitive_imports(proposed_graph, name)
    additional_imports = added_imports(options)
    for dependency in additional_imports:
        if dependency not in proposed_graph or not proposed_graph[dependency]["moduleSystem"]:
            raise ValueError(f"{name}: no modular provider for additional import {dependency}")
        candidate_deps.add(dependency)
        candidate_deps.update(transitive_imports(proposed_graph, dependency))
    if (graph[name]["moduleSystem"] or proposed_graph[name]["moduleSystem"]
            or any(not proposed_graph[d]["moduleSystem"] for d in proposed_graph[name]["imports"])):
        return {"status": "outside_ready_wave"}
    obj = Path(graph[name]["object"])
    marker = obj.with_suffix(".olean.hash")
    marker_stamp = stamp(marker)
    if marker_stamp is None or marker.read_text().strip() != release[2]:
        return {"status": "baseline_artifact_displaced"}
    same_graph = candidate_graph is None and not additional_imports
    original_deps = candidate_deps if same_graph else transitive_imports(graph, name)
    def dependency_parts(path):
        if artifact_observer is None:
            return artifact_parts(path)
        return artifact_observer.observe(name, path)
    original_imports = {n: dependency_parts(Path(graph[n]["object"])) for n in original_deps}
    imports = original_imports if same_graph else {
        n: dependency_parts(Path(proposed_graph[n]["object"])) for n in candidate_deps
    }
    baseline = artifact_parts(obj)
    # A shared observation must be sealed before accepting any resulting
    # proposal. Keep the candidate's immediate source and baseline local.
    bundles = [baseline] if artifact_observer is not None else [
        baseline, *original_imports.values(), *imports.values()
    ]
    watched = {Path(p) for bundle in bundles
               for group in bundle for p in group}
    build = package / ".lake/build"
    setup_name = (Path("ir") / rel.with_suffix(".setup.json")).as_posix()
    setup_file = build / setup_name
    archived = not setup_file.is_file()
    if archived:
        if setup_store is None or setup_file.is_symlink():
            return {"status": "missing_lake_setup"}
        import lean_setup_store
        watched.add(setup_store)
        watched.update(build / p for p in lean_setup_store.markers(setup_name))
    watched.update([source, marker, setup_file])
    dep_hash = release[3] if len(release) > 3 and isinstance(release[3], str) else None
    trace = obj.with_suffix(".trace")
    if dep_hash is not None:
        watched.add(trace)
    observed = {p: stamp(p) for p in watched}
    if observed[source] != source_stamp or observed[marker] != marker_stamp:
        return {"status": "displaced_during_check"}
    if dep_hash is not None and recorded_dependency_hash(trace, release[2]) != dep_hash:
        return {"status": "baseline_inputs_changed"}
    if archived:
        try:
            recorded = lean_setup_store.recorded_setup(setup_store, build, setup_name)
            setup = json.loads(recorded)
        except ValueError:
            return {"status": "unavailable_archived_setup"}
        if not isinstance(setup, dict) or setup.get("name") != name:
            return {"status": "wrong_archived_module"}
    if candidate_graph is not None and releases is not None:
        for n in original_deps & candidate_deps & releases.keys():
            if original_imports[n] == imports[n]:
                continue
            provider = Path(graph[n]["object"])
            row = releases[n]
            provider_marker = provider.with_suffix(".olean.hash")
            observed[provider_marker] = stamp(provider_marker)
            if observed[provider_marker] is None or provider_marker.read_text().strip() != row[2]:
                return {"status": "baseline_artifact_displaced", "provider": n}
            if len(row) > 5 and isinstance(row[5], dict):
                for suffix, (_, identity) in row[5].items():
                    if stamp(provider.with_suffix("." + suffix)) != tuple(identity):
                        return {"status": "baseline_artifact_displaced", "provider": n}
    promotions = [flag for flag in options if flag.startswith(PRIVATE_PROMOTION_FLAGS)]
    header_options = [flag for flag in options if not flag.startswith(PRIVATE_PROMOTION_FLAGS)]
    promotion_check = list(promotions)
    if promotions and (not relocated_private_scopes or
                       any(flag.startswith("--promote-private-type=") for flag in promotions)):
        promotion_check[:0] = ["--local-exports", "--exported-imports"]
    log = output / (name + ".log")
    with TemporaryDirectory() as directory, log.open("w") as stream:
        tmp = Path(directory)
        proposed = tmp / rel.with_suffix(".lean")
        proposed.parent.mkdir(parents=True, exist_ok=True)
        planner = commands["plan_lean_module.lean"] if commands else ["lean", "--run", tools/"plan_lean_module.lean"]
        plan_result = run_command([*planner, *header_options, source], cwd=package, stdout=subprocess.PIPE, check=True)
        content = plan_result.stdout
        if not stream_proposals:
            write_source(proposed, content, guard_source_copy)

        def read_header():
            if stream_proposals:
                result = run_command(["lean", "--run", TOOLS/"lean_import_graph.lean", "--stdin-header"],
                                     cwd=package, input=content, stdout=subprocess.PIPE, check=True)
                return {"result": json.loads(result.stdout), "errors": []}
            header, = json.loads(subprocess.check_output(
                ["lean", "--deps-json", proposed], cwd=package))["imports"]
            return header

        if proposal_dir is not None or proposal_source is not None:
            planned_header = read_header()
            content = ((proposal_dir / rel).read_bytes() if proposal_dir is not None else proposal_source)
            if not stream_proposals:
                proposed.unlink()
                write_source(proposed, content, guard_source_copy)
            headers = [planned_header, read_header()]
            if any(h["errors"] for h in headers) or headers[0]["result"] != headers[1]["result"]:
                return {"status": "changed_proposal_header"}
        else:
            headers = None
        candidate_text = content.decode()
        if stream_proposals and (reads_elaboration_files(candidate_text) or observes_source_location(candidate_text)):
            return {"status": "requires_source_location"}
        if not archived:
            setup = json.loads(setup_file.read_bytes())
        setup.update(name=name, isModule=True, importArts=imports)
        setup_path = tmp/"setup.json"
        setup_path.write_text(json.dumps(setup))
        compiled = proposed.with_suffix(".olean")
        cmd = ["lean", "-j1", "--root", tmp, "--setup", setup_path, "-o", compiled]
        if stream_proposals:
            proc = run_command([*cmd, "--stdin"], cwd=package, input=content, stdout=stream, stderr=subprocess.STDOUT)
        else:
            proc = run_command([*cmd, proposed], cwd=package, stdout=stream, stderr=subprocess.STDOUT)
        status = "elaboration_failed"
        checker_exit = None
        reductions = {}
        congruences = {}
        reexports = {}
        if not proc.returncode:
            candidate = artifact_parts(compiled)
            mapped = tmp/"map.json"
            mapped.write_text(json.dumps(dict(imports, **{name: candidate})))
            original_map = tmp/"original-map.json"
            original_map.write_text(json.dumps(dict(original_imports, **{name: baseline})))
            theorem_transport = any(flag.startswith("--promote-private-theorem=") for flag in promotions)
            original_flag = ["--baseline-import-map", original_map] if theorem_transport else []
            checker = commands["check_lean_export_types.lean"] if commands else ["lean", "--run", tools/"check_lean_export_types.lean"]
            proc = run_command([*checker, "--import-map", mapped, *original_flag,
                                name, obj, "--values", "--binders", "--exact-private",
                                "--omit-proof-matchers", "--all-findings", *promotion_check,
                                *("--relocated-private-scope=" + scope for scope in relocated_private_scopes)],
                               cwd=package, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               text=True, errors="replace")
            stream.write(proc.stdout)
            if proc.returncode:
                status = comparison_failure(proc.stdout)
                checker_exit = proc.returncode
            else:
                after = extract_contract(package, tmp, name, candidate, mapped, "candidate", tools, commands,
                                         run_command)
                before = extract_contract(package, tmp, name, baseline, original_map, "baseline", tools, commands,
                                          run_command)
                missing = before.keys() - after.keys()
                if missing and headers is not None:
                    for edge in headers[1]["result"]["imports"]:
                        provider = edge["module"]
                        if provider not in additional_imports or not edge["isExported"] or edge["isMeta"]:
                            continue
                        exports = extract_contract(package, tmp, provider, imports[provider], mapped,
                                                   "reexport", tools, commands, run_command)
                        for declaration in missing & exports.keys():
                            if declaration in reexports and reexports[declaration] != provider:
                                raise ValueError(f"{name}: ambiguous re-export of {declaration}")
                            reexports[declaration] = provider
                            after[declaration] = exports[declaration]
                missing_congruences = [n for n, value in before.items()
                                       if n not in after and n.endswith(".congr_simp") and value[0] == "theorem"]
                if missing_congruences:
                    congruences = observe_public_congruences(checker, mapped, name, obj,
                                                             missing_congruences, package, stream, run_command)
                    after.update(congruences)
                differences = [n for n, value in before.items() if after.get(n) != value]
                status = "footprint_or_visibility_changed" if differences else "api_checked"
                if differences:
                    fields = ("kind", "visibility", "axioms", "meta", "exposed", "defeq_tags")
                    changes = {}
                    for n in differences:
                        if n not in after:
                            changes[n] = {"public_declaration": [True, False]}
                        else:
                            changes[n] = {field: [a, b] for field, a, b in zip(fields, before[n], after[n], strict=True)
                                          if a != b}
                    print(json.dumps({"contract_differences": differences, "field_changes": changes}), file=stream)
                    if all(set(change) == {"axioms"} and set(change["axioms"][1]) < set(change["axioms"][0])
                           for change in changes.values()):
                        reductions = {n: sorted(set(change["axioms"][0]) - set(change["axioms"][1]))
                                      for n, change in changes.items()}
                        status = "axioms_reduced"
                old_decls = {d["name"]: d for d in json.loads((tmp/"baseline.jsonl").read_bytes())["decls"]}
                candidate_artifact = json.loads((tmp/"candidate.jsonl").read_bytes())
                for d in candidate_artifact["decls"]:
                    old = old_decls.get(d["name"], {})
                    if ((d["isSorry"] and not old.get("isSorry"))
                            or (d["kernelKind"] == "axiom" and old.get("kernelKind") != "axiom")):
                        print(json.dumps({"new_proof_obligation": d["name"]}), file=stream)
                        status = "new_axiom_or_placeholder"
                    # Generated equation and matcher names can also be used by dsimp.
                    if ((d["isGenerated"] or old.get("isGenerated")) and d["inPublicOlean"] and not d["isPrivate"]
                            and old.get("inPublicOlean") and not old["isPrivate"]
                            and old["defeqTags"] != d["defeqTags"]):
                        print(json.dumps({"changed_generated_reduction_tags": d["name"]}), file=stream)
                        status = "public_reduction_tags_changed"
        if any(stamp(p) != old for p, old in observed.items()):
            return {"status": "displaced_during_check"}
        row = {"status": status, "source_sha256": release[1], "olean_lake_hash": release[2]}
        if archived:
            row["archived_setup_sha256"] = sha256(recorded).hexdigest()
        if checker_exit is not None:
            row["checker_exit"] = checker_exit
        if dep_hash is not None:
            row["lake_dep_hash"] = dep_hash
        if status in ("api_checked", "axioms_reduced"):
            if relocated_private_scopes:
                row["relocated_private_scopes"] = list(relocated_private_scopes)
            if promotions:
                row["private_promotions"] = promotions
            if reductions:
                row["removed_axioms"] = reductions
            if congruences:
                row["observed_congruences"] = sorted(congruences)
            if reexports:
                row["observed_reexports"] = reexports
            filename = source.relative_to(repository).as_posix()
            patch = "".join(difflib.unified_diff(text.splitlines(True), candidate_text.splitlines(True),
                                                 "a/" + filename, "b/" + filename)).encode()
            (output/(name+".diff")).write_bytes(patch)
            row.update(candidate_sha256=sha256(content).hexdigest(), patch_sha256=sha256(patch).hexdigest())
            if retain is not None:
                if candidate_artifact["name"] != name or not candidate_artifact["moduleSystem"]:
                    raise ValueError(f"{name}: expected the named modular artifact")
                row["candidate_imports"] = candidate_artifact["imports"]
                retain.mkdir()
                checked_artifacts = {}
                for group in candidate:
                    for part in map(Path, group):
                        target = retain / part.name
                        shutil.move(part, target)
                        if target.is_relative_to(output):
                            with target.open("rb") as stream:
                                digest = file_digest(stream, "sha256").hexdigest()
                            checked_artifacts[target.relative_to(output).as_posix()] = digest
                if checked_artifacts:
                    row["checked_artifacts"] = checked_artifacts
        return row


def main(argv=None, *, guard_source_copy=None, run_command=subprocess.run, streamed_sources=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", type=Path, required=True)
    parser.add_argument("--graph", type=Path, required=True)
    parser.add_argument("--candidate-graph", type=Path, help="compiled header graph with trial provider artifacts")
    parser.add_argument("--provider-index", type=Path,
                        help="checked source digests and object paths for earlier proposals used by this batch")
    parser.add_argument("--names", type=Path, required=True, help="one qualified module per line")
    parser.add_argument("--output", type=Path, required=True, help="a new report directory")
    parser.add_argument("--setup-store", type=Path,
                        help="read missing setups from a trusted snapshot matching this build")
    parser.add_argument("--checker-snapshot", type=Path,
                        help="reuse the checked Lean tool sources from another report")
    parser.add_argument("--policy", type=Path, help="JSON object mapping module names to header and private promotion options")
    parser.add_argument("--proposal-dir", type=Path,
                        help="check edited sources at their module paths, retaining the planned import headers")
    parser.add_argument("--survey", action="store_true", help="complete a survey even when some candidates are rejected")
    parser.add_argument("--stacked", action="store_true",
                        help="check selected consumers against earlier accepted proposals in this batch")
    parser.add_argument("--retain-artifacts", action="store_true",
                        help="keep checked candidate artifacts for a downstream replay")
    parser.add_argument("--jobs", type=int, default=1,
                        help="check independent candidates concurrently, retaining their checked artifacts")
    parser.add_argument("--stream-proposals", action="store_true",
                        help="check candidate source through stdin using the recorded module setup")
    parser.add_argument("--allow-fewer-axioms", action="store_true",
                        help="also accept strict decreases in axiom use when every other checked field agrees")
    parser.add_argument("--package", type=Path, default=TOOLS.parent/"lean/mettapedia")
    args = parser.parse_args(argv)
    if args.jobs < 1 or (args.jobs > 1 and not args.retain_artifacts):
        parser.error("--jobs must be positive, and concurrent checks require --retain-artifacts")
    baseline = json.loads(args.baseline.read_bytes())
    if baseline["fields"][:3] != ["module", "source_sha256", "olean_lake_hash"]:
        parser.error("unsupported baseline")
    releases = {row[0]: row for row in baseline["modules"]}
    graph = {r["name"]: r for r in json.loads(args.graph.read_bytes())}
    candidate_raw = args.candidate_graph.read_bytes() if args.candidate_graph else None
    candidate_graph = {r["name"]: r for r in json.loads(candidate_raw)} if candidate_raw is not None else None
    names = list(dict.fromkeys(args.names.read_text().splitlines()))
    if not names or any(n not in releases or n not in graph for n in names):
        parser.error("expected a nonempty selection of qualified modules")
    streamed_sources = streamed_sources or {}
    if streamed_sources and (not args.stream_proposals or args.proposal_dir or set(streamed_sources) - set(names)):
        parser.error("streamed sources must belong to this selection and use --stream-proposals alone")
    external_providers = {}
    provider_raw = None
    if args.provider_index is not None:
        if candidate_graph is None:
            parser.error("--provider-index requires --candidate-graph")
        provider_raw = args.provider_index.read_bytes()
        providers = json.loads(provider_raw)
        for name, row in providers.items():
            resolved = candidate_graph.get(name)
            digest = row["candidate_sha256"]
            if (name in names or not resolved or not resolved["moduleSystem"] or
                    Path(resolved["object"]).resolve() != Path(row["object"]).resolve() or
                    len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest)):
                parser.error(f"{name}: earlier proposal does not identify a checked provider")
            external_providers[name] = digest
    package = args.package.resolve()
    repository = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=package, text=True).strip())
    policies = json.loads(args.policy.read_bytes()) if args.policy else {}
    if not isinstance(policies, dict) or set(policies) - set(names):
        parser.error("policy keys must belong to this selection")
    for options in policies.values():
        if not isinstance(options, list) or not all(isinstance(s, str) and
                (s == "--expose" or s.startswith(("--internal-import=", "--meta-import=", "--all-import=",
                                                  *ADDED_IMPORT_FLAGS, *PRIVATE_PROMOTION_FLAGS)))
                for s in options):
            parser.error("policy entries must be lists of header or private promotion options")
    filenames = ("plan_lean_module.lean", "check_lean_export_types.lean", "extract_lean_index.lean")
    sources = {filename: (TOOLS/filename).read_bytes() for filename in filenames}
    hashes = {filename: sha256(data).hexdigest() for filename, data in sources.items()}
    args.output = args.output.resolve()
    inputs = args.output/"checkers"
    if args.checker_snapshot:
        snapshot = args.checker_snapshot.resolve()
        try:
            recorded = json.loads((snapshot/"inputs.json").read_bytes())["checkers"]
            inputs = snapshot/"checkers"
            actual = {filename: sha256((inputs/filename).read_bytes()).hexdigest() for filename in filenames}
        except (OSError, ValueError, KeyError) as error:
            parser.error(f"invalid checker snapshot: {error}")
        if recorded != hashes or actual != hashes:
            parser.error("checker snapshot differs from the recorded or current tools")
    args.output.mkdir(parents=True, exist_ok=False)
    if not args.checker_snapshot:
        inputs.mkdir()
        for filename, data in sources.items():
            write_source(inputs/filename, data, guard_source_copy)
    receipt = {"baseline_sha256": sha256(args.baseline.read_bytes()).hexdigest(),
               "graph_sha256": sha256(args.graph.read_bytes()).hexdigest(), "checkers": hashes, "policy": policies,
               "lean_version": subprocess.check_output(["lean", "--version"], cwd=package, text=True).strip()}
    if candidate_raw is not None:
        receipt["candidate_graph_sha256"] = sha256(candidate_raw).hexdigest()
    if provider_raw is not None:
        receipt["provider_index_sha256"] = sha256(provider_raw).hexdigest()
    if args.stacked:
        receipt["stacked"] = True
    if args.stream_proposals:
        receipt["streamed_proposals"] = True
    if streamed_sources:
        receipt["streamed_source_sha256"] = {name: sha256(source).hexdigest()
                                            for name, source in streamed_sources.items()}
    if args.checker_snapshot:
        receipt["shared_checker_snapshot"] = True
    (args.output/"inputs.json").write_text(json.dumps(receipt, indent=2) + "\n")
    counts = Counter()
    retained_outputs = args.output / "artifacts" if args.retain_artifacts else None
    with TemporaryDirectory() as drivers, (args.output/"results.jsonl").open("w") as ledger:
        compiled_tools = drivers if len(names) >= 3 or args.checker_snapshot else None
        commands = {f: script_command("lean", inputs/f, compiled_tools, cwd=package,
                                      guard_source_copy=guard_source_copy, run_command=run_command)
                    for f in hashes}
        if args.checker_snapshot and any(sha256((inputs/f).read_bytes()).hexdigest() != h for f, h in hashes.items()):
            raise ValueError("checker snapshot changed during compilation")
        trial_graph = candidate_graph
        needs = {n: [] for n in names}
        last_use = {}
        if args.stacked:
            trial_graph = dict(graph if candidate_graph is None else candidate_graph)
            names, needs, last_use = stacked_order(trial_graph, names, policies)
        accepted = {}
        artifacts = {}
        allowed = {"api_checked", "axioms_reduced"} if args.allow_fewer_axioms else {"api_checked"}
        layers = defaultdict(list)
        depth = {}
        for i, name in enumerate(names):
            depth[name] = 1 + max((depth[provider] for provider in needs[name]), default=-1)
            layers[i if args.jobs == 1 else depth[name]].append((i, name))

        def verify(item, batch_graph, batch_accepted):
            i, name = item
            if retained_outputs is not None:
                retain = retained_outputs / str(i) / module_file(name, ".olean").parent
                retain.parent.mkdir(parents=True, exist_ok=True)
            else:
                retain = Path(drivers) / f"provider-{i}" if name in last_use else None
            try:
                missing = [d for d in needs[name] if d not in batch_accepted]
                if missing:
                    row = {"status": "unavailable_proposed_provider", "providers": missing}
                else:
                    row = trial(package, repository, graph, name, releases[name], args.output, inputs.resolve(),
                                policies.get(name, ["--expose"]), batch_graph, releases, args.proposal_dir,
                                commands, retain, guard_source_copy=guard_source_copy, run_command=run_command,
                                proposal_source=streamed_sources.get(name), stream_proposals=args.stream_proposals,
                                setup_store=args.setup_store)
                if row["status"] in allowed:
                    dependencies = {d: batch_accepted[d] for d in needs[name]}
                    if external_providers:
                        extra = added_imports(policies.get(name, []))
                        reachable = transitive_imports(batch_graph, name)
                        reachable.update(extra)
                        for imported in extra:
                            reachable.update(transitive_imports(batch_graph, imported))
                        dependencies.update((d, external_providers[d])
                                            for d in sorted(reachable & external_providers.keys()))
                    if dependencies:
                        row["proposed_providers"] = dependencies
                    if retain is not None and not (retain / module_file(name, ".olean").name).is_file():
                        raise ValueError(f"{name}: checked provider artifact is unavailable")
            except (OSError, ValueError, subprocess.SubprocessError) as err:
                row = {"status": "check_failed", "diagnostic": str(err)}
            return i, name, row, retain

        with (ThreadPoolExecutor(max_workers=args.jobs) if args.jobs > 1 else nullcontext()) as pool:
            for layer in sorted(layers):
                batch_graph = dict(trial_graph) if pool is not None and trial_graph is not None else trial_graph
                batch_accepted = dict(accepted) if pool is not None else accepted
                def verify_in_layer(item):
                    return verify(item, batch_graph, batch_accepted)
                check = pool.map if pool is not None else map
                for i, name, row, retain in check(verify_in_layer, layers[layer]):
                    if row["status"] in allowed:
                        if retain is not None:
                            if args.stacked:
                                obj = retain / module_file(name, ".olean").name
                                trial_graph[name] = dict(trial_graph[name], moduleSystem=True, object=str(obj),
                                                         imports=row["candidate_imports"])
                            if retained_outputs is None:
                                row.pop("candidate_imports")
                            artifacts[name] = retain
                        accepted[name] = row["candidate_sha256"]
                    if retain is not None and retain.is_dir() and name not in artifacts:
                        shutil.rmtree(retain)
                    counts[row["status"]] += 1
                    print(json.dumps({"module": name, **row}), file=ledger, flush=True)
                    for provider in needs[name]:
                        if retained_outputs is None and last_use[provider] == i and provider in artifacts:
                            shutil.rmtree(artifacts.pop(provider))
    print(json.dumps(dict(sorted(counts.items()))))
    accepted = counts["api_checked"] + (counts["axioms_reduced"] if args.allow_fewer_axioms else 0)
    return 0 if args.survey or accepted == len(names) else 1


if __name__ == "__main__":
    raise SystemExit(main())
