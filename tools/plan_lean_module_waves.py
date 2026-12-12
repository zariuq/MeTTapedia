#!/usr/bin/env python3
"""Rank bottom-up module conversion waves in a qualified Lake build."""

import argparse
from collections import Counter, defaultdict
from graphlib import TopologicalSorter
from hashlib import sha256
import json
from pathlib import Path
import re
from statistics import median
import subprocess
from tempfile import TemporaryDirectory

from freeze_lean_imports import (
    dependency_cut_packet, export_forwarder_fingerprints, import_only_fingerprints,
)
from lean_module_paths import module_file
from plan_lean_source_coverage import saved_headers


def reader_times(logs):
    samples = defaultdict(list)
    built = re.compile(r"^\S+ \[\d+/\d+\] Built (.+?) \(([\d.]+)(ms|s)\)$")
    for path in logs:
        with path.open() as stream:
            for line in stream:
                match = built.match(line.rstrip())
                if match:
                    samples[match[1]].append(float(match[2]) / (1000 if match[3] == "ms" else 1))
    return {name: median(times) for name, times in samples.items()}


def package_name(row):
    path = Path(row["object"])
    build = next((p for p in path.parents if p.name == ".lake"), None)
    return build.parent.name if build else module_file(row["name"], "").parts[0]


def rank(rows, owned, times, *, local=()):
    by_name = {r["name"]: r for r in rows}
    if len(by_name) != len(rows):
        raise ValueError("duplicate module in resolved graph")
    local = owned | set(local)
    # Keep occurrences in the source graph. The prerequisite relation for a build is a set.
    prerequisites = {name: set(row["imports"]) for name, row in by_name.items()}
    missing = (set().union(*prerequisites.values()) | local) - by_name.keys()
    if missing:
        raise ValueError("incomplete resolved graph: " + ", ".join(sorted(missing)[:10]))
    ordered = list(TopologicalSorter(prerequisites).static_order())
    readers = defaultdict(set)
    barriers = {}
    wave = {}
    for name in ordered:
        deps = prerequisites[name]
        for dep in deps:
            readers[dep].add(name)
        external = set().union(*(barriers[d] for d in deps))
        if name not in local and not by_name[name]["moduleSystem"]:
            external.add(package_name(by_name[name]))
        barriers[name] = external
        if not external:
            wave[name] = (1 + max((wave[d] for d in deps), default=-1)
                          if name in local and not by_name[name]["moduleSystem"] else -1)
    duration = {}
    for name in reversed(ordered):
        duration[name] = times.get(name, 0) + max((duration[c] for c in readers[name] if c in owned), default=0)

    ranks = {}
    for name in sorted(owned):
        if name not in wave or wave[name] < 0:
            continue
        def last_prerequisite(consumer):
            return (consumer in wave and wave[consumer] > wave[name]
                    and all(d == name or wave[d] < wave[name] for d in prerequisites[consumer]))
        ranks[name] = dict(module=name, wave=wave[name], direct_readers=len(readers[name] & owned),
                           direct_unlocks=sum(last_prerequisite(c) for c in readers[name] & owned),
                           measured_path_seconds=round(duration[name], 3))
    return ranks, barriers


def select_stacked(graph, ranking, sizes, excluded, *, wave, limit, max_object_bytes=None,
                   max_source_bytes=None, max_prerequisites=None):
    """Choose modules together with every legacy provider needed to check them."""
    nodes = {row["name"]: row for row in graph}
    dependencies = {name: set(row["imports"]) for name, row in nodes.items()}
    order = list(TopologicalSorter(dependencies).static_order())
    required = {}
    for name in order:
        if name not in ranking or name in excluded or ranking[name]["wave"] > wave:
            continue
        if max_source_bytes is not None and sizes[name][0] > max_source_bytes:
            continue
        providers = {d for d in dependencies[name] if not nodes[d]["moduleSystem"]}
        if not providers.issubset(required):
            continue
        group = {name}.union(*(required[d] for d in providers))
        if len(group) <= limit and (max_prerequisites is None or len(group) - 1 <= max_prerequisites):
            required[name] = group

    priority = sorted(required, key=lambda n: (-ranking[n]["direct_unlocks"], -ranking[n]["measured_path_seconds"],
                                               -ranking[n]["direct_readers"], -ranking[n]["wave"], n))
    selected = set()
    total = 0
    for name in priority:
        extra = required[name] - selected
        cost = sum(sizes[n][1] for n in extra)
        if len(selected) + len(extra) > limit or (max_object_bytes is not None and total + cost > max_object_bytes):
            continue
        selected.update(extra)
        total += cost
    return [ranking[n] for n in order if n in selected], total



def reader_groups(dependencies, providers, aggregate_readers=(), export_forwarders=()):
    """Group proposed providers that must be checked together by a proof reader."""
    providers = set(providers)
    if providers - dependencies.keys():
        raise ValueError("proposed provider missing from the source graph")
    direct = {name: imports & providers for name, imports in dependencies.items()
              if name not in providers and imports & providers}
    aggregates = set(aggregate_readers)
    forwarders = set(export_forwarders)
    if aggregates - direct.keys():
        raise ValueError("import-only reader outside the direct reader scope")
    if forwarders - direct.keys() or forwarders & aggregates:
        raise ValueError("export forwarders must be distinct direct readers")
    ordinary = aggregates | forwarders
    coupled = providers | (direct.keys() - ordinary)
    ordered_providers = sorted(providers)
    provider_bits = {name: 1 << index for index, name in enumerate(ordered_providers)}
    footprints = {}
    # Each bit records one reachable proposed provider. Propagate all providers
    # in one pass so readers of a shared dependency do not traverse it again.
    for name in TopologicalSorter(dependencies).static_order():
        footprint = provider_bits.get(name, 0)
        for imported in dependencies.get(name, ()):
            footprint |= footprints[imported]
        footprints[name] = footprint

    def providers_in(footprint):
        while footprint:
            bit = footprint & -footprint
            yield ordered_providers[bit.bit_length() - 1]
            footprint ^= bit

    group = {provider: {provider} for provider in providers}
    for footprint in {footprints[name] for name in coupled}:
        combined = set().union(*(group[provider] for provider in providers_in(footprint)))
        for provider in combined:
            group[provider] = combined
    affected_forwarders = defaultdict(set)
    for forwarder in forwarders:
        for provider in providers_in(footprints[forwarder]):
            affected_forwarders[provider].add(forwarder)
    result = []
    for names in sorted({tuple(sorted(members)) for members in group.values()}):
        readers = {reader for reader, imports in direct.items() if imports.intersection(names)}
        row = dict(providers=list(names), proof_readers=sorted(readers - ordinary),
                   ordinary_aggregate_readers=sorted(readers & aggregates))
        if forwarded := set().union(*(affected_forwarders[provider] for provider in names)):
            row["ordinary_export_forwarders"] = sorted(forwarded)
        result.append(row)
    return result


def retention_cut(dependencies, required_readers, checked):
    """Keep the largest checked provider set closed under imports and reader gates.

    An import makes a reader depend on its provider. Retention also makes a
    proposed provider depend on its required reader checks. This graph can have
    cycles, so a failed gate excludes exactly the nodes that reach it.
    """
    graph = {name: set(imports) for name, imports in dependencies.items()}
    obligations = {provider: set(readers) for provider, readers in required_readers.items()}
    targets = set(obligations)
    for provider, readers in obligations.items():
        if provider not in graph or not readers <= graph.keys():
            raise ValueError("provider or required reader missing from the source graph")
        graph[provider].update(readers)
        targets.update(readers)
    # External imports are observed by the caller's freshness gate, but have no
    # local conversion to retain or roll back.
    for name in set().union(*graph.values()) - graph.keys():
        graph[name] = set()
    ranks, certificate = dependency_cut_packet(graph, targets - set(checked))
    retained = obligations.keys() - ranks.keys()
    return {
        "retained": sorted(retained),
        "targets": sorted(retained.union(*(obligations[p] for p in retained))),
        "not_checked": sorted(targets - set(checked)),
        "nodes": sorted(graph),
        "certificate": certificate,
    }


def reader_replay_layers(dependencies, readers):
    """Partition source readers so no layer replaces an input of another reader in it."""
    readers = set(readers)
    if readers - dependencies.keys():
        raise ValueError("a requested reader is missing from the source graph")
    reached = set(readers)
    pending = list(readers)
    while pending:
        name = pending.pop()
        new = dependencies.get(name, set()) - reached
        reached.update(new)
        pending.extend(new)
    order = TopologicalSorter({name: dependencies.get(name, set()) for name in reached}).static_order()
    heights = {}
    layers = defaultdict(list)
    for name in order:
        height = max((heights[parent] for parent in dependencies.get(name, ())), default=-1)
        if name in readers:
            height += 1
            layers[height].append(name)
        heights[name] = height
    return [sorted(layers[height]) for height in sorted(layers)]


def reader_schedule_packet(dependencies, readers):
    """Record the selected-reader relation and schedule for Lean validation."""
    layers = reader_replay_layers(dependencies, readers)
    waves = {name: wave for wave, layer in enumerate(layers) for name in layer}
    names = sorted(waves)
    indices = {name: index for index, name in enumerate(names)}
    inputs = []
    for reader in names:
        reached = set()
        pending = list(dependencies[reader])
        while pending:
            target = pending.pop()
            if target not in reached:
                reached.add(target)
                pending.extend(dependencies.get(target, ()))
        inputs.append(sorted(indices[name] for name in reached & indices.keys()))
    return {"readers": names, "inputs": inputs, "waves": [waves[name] for name in names]}



def legacy_provider_edges(source_headers, proposed_modules):
    """Find known legacy source imports of prospective modular files.

    An artifact may still be modular after its source was restored to legacy
    format. Use parsed live source headers and exact proposed import lists here.
    Imports outside the supplied source inventory need a separate package gate.
    """
    modular = {name for name, row in source_headers.items() if row["result"]["isModule"]}
    known_legacy = source_headers.keys() - modular - proposed_modules.keys()
    return {name: blocked for name, imports in proposed_modules.items()
            if (blocked := sorted(known_legacy.intersection(imports)))}


def legacy_blocker_cut(source_headers, roots, proposals=None):
    """Make a check_lean_build_cut certificate for known local legacy edges.

    Only the requested targets and their import closure participate. External
    names without a source header are opaque leaves, not evidence that those
    providers compile. Targets outside the cut still need ordinary freshness.
    """
    proposals = proposals or {}
    roots = set(roots)
    if roots - (source_headers.keys() | proposals.keys()):
        raise ValueError("requested target is outside the source inventory")
    dependencies, modular, outside = {}, {}, set()
    todo = list(roots)
    while todo:
        name = todo.pop()
        if name in dependencies:
            continue
        if name in proposals:
            dependencies[name] = modular[name] = tuple(proposals[name])
        elif name not in source_headers:
            outside.add(name)
            dependencies[name] = ()
        else:
            row = source_headers[name]
            if row["errors"]:
                raise ValueError(f"{name}: invalid source header in the target closure")
            header = row["result"]
            dependencies[name] = tuple(edge["module"] for edge in header["imports"])
            if header["isModule"]:
                modular[name] = dependencies[name]
        todo.extend(dependencies[name])
    blockers = legacy_provider_edges(
        {name: source_headers[name] for name in dependencies.keys() & source_headers.keys()
         if name not in proposals}, modular,
    )
    ranks, certificate = dependency_cut_packet(dependencies, blockers)
    return {
        "names": sorted(dependencies), "legacyImports": blockers,
        "blockedTargets": sorted(roots & ranks.keys()),
        "opaqueProviders": sorted(outside), "certificate": certificate,
    }


def plan_reader_groups(package, providers, candidate_imports=None, *, route_export_forwarders=False,
                       cache_directory=None, header_snapshot=None):
    """Use live Lean-parsed headers to identify readers for each qualification gate."""
    providers = set(providers)
    if not providers:
        return []
    headers = (header_snapshot if header_snapshot is not None else
               saved_headers(package, "Mettapedia", "lean", cache_directory=cache_directory))
    invalid = sorted(name for name, row in headers.items() if row["errors"])
    if invalid:
        raise ValueError("unparsed source headers: " + ", ".join(invalid[:10]))
    dependencies = {name: {edge["module"] for edge in row["result"]["imports"]}
                    for name, row in headers.items()}
    direct_paths = {package / module_file(name, ".lean"): name
                    for name, imports in dependencies.items()
                    if name not in providers and imports & providers}
    aggregates = {direct_paths[path] for path in import_only_fingerprints(direct_paths, require_all=False)}
    forwarders = set()
    if route_export_forwarders:
        remaining = [path for path, name in direct_paths.items() if name not in aggregates]
        forwarders = {direct_paths[path] for path in export_forwarder_fingerprints(remaining, require_all=False)}
    for provider, imports in (candidate_imports or {}).items():
        if provider not in providers:
            raise ValueError("candidate imports have no selected provider")
        dependencies[provider] = set(imports)
    return reader_groups(dependencies, providers, aggregates, forwarders)


def verify_source_headers(baseline, graph, package, revision):
    """Check compiled-header observations against the actual qualified source bytes."""
    package = package.resolve()
    repo = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=package, text=True).strip())
    commit = subprocess.check_output(["git", "rev-parse", "--verify", revision + "^{commit}"],
                                     cwd=package, text=True).strip()
    roots = {r["name"]: r for r in graph}
    cols = baseline["fields"]
    modules = [(row[cols.index("module")], row[cols.index("source_sha256")]) for row in baseline["modules"]]
    historical = 0
    for start in range(0, len(modules), 64):
        batch = modules[start:start+64]
        paths = []
        stamps = []
        with TemporaryDirectory() as work:
            for i, (name, digest) in enumerate(batch):
                rel = module_file(name, ".lean")
                p = package / rel
                before = p.stat() if p.exists() else None
                same = before is not None and sha256(p.read_bytes()).hexdigest() == digest
                if not same:
                    data = subprocess.check_output(["git", "show", commit + ":" + str(p.relative_to(repo))], cwd=repo)
                    if sha256(data).hexdigest() != digest:
                        raise ValueError(f"{name}: source revision differs from the qualified snapshot")
                    p = Path(work) / f"source{i}.lean"
                    p.write_bytes(data)
                    before = p.stat()
                    historical += 1
                paths.append(p)
                stamps.append((before.st_ino, before.st_size, before.st_mtime_ns, before.st_ctime_ns))
            parsed = json.loads(subprocess.check_output(["lean", "--deps-json", *paths], cwd=package))["imports"]
            for (name, _), path, old, header in zip(batch, paths, stamps, parsed, strict=True):
                cur = path.stat()
                if old != (cur.st_ino, cur.st_size, cur.st_mtime_ns, cur.st_ctime_ns):
                    raise ValueError(f"{name}: source changed during header parsing")
                row = roots[name]
                if header["errors"]:
                    raise ValueError(f"{name}: {header['errors']}")
                edges = [dict(e, order=i) for i, e in enumerate(header["result"]["imports"])]
                if header["result"]["isModule"] != row["moduleSystem"] or edges != row["importEdges"]:
                    raise ValueError(f"{name}: compiled and source import flags or order disagree")
    return {"modules": len(modules), "historical_sources": historical, "revision": commit}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, type=Path, help="qualified modules and artifact identities")
    parser.add_argument("--graph", required=True, type=Path, help="compiled header graph from lean_import_graph")
    parser.add_argument("--build-log", type=Path, action="append", default=[])
    parser.add_argument("--verify-source", metavar="REV", help="compare every qualified source header, recovering edited files from REV")
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1]/"lean/mettapedia")
    parser.add_argument("--wave", type=int, default=0)
    parser.add_argument("--module", help="show one module's wave or external barriers")
    parser.add_argument("--limit", type=int, default=20)
    parser.add_argument("--stacked", action="store_true", help="include prerequisites through the requested wave")
    parser.add_argument("--exclude", type=Path, help="modules already attempted on this baseline, one per line")
    parser.add_argument("--max-object-bytes", type=int, help="limit the sum of original artifact sizes in a stacked wave")
    parser.add_argument("--max-source-bytes", type=int, help="maximum individual source size in a stacked wave")
    parser.add_argument("--max-prerequisites", type=int, help="maximum number of legacy prerequisites per candidate")
    parser.add_argument("--reader-groups", action="store_true",
                        help="group the selected candidates by proof-reader dependencies in live sources")
    parser.add_argument("--route-export-forwarders", action="store_true",
                        help="route export-only readers to ordinary builds with alias comparison")
    parser.add_argument("--live-legacy-check", action="store_true",
                        help="report proposed modules whose current source imports would still be legacy")
    args = parser.parse_args()
    bounds = (args.max_object_bytes, args.max_source_bytes, args.max_prerequisites)
    if not args.stacked and any(value is not None for value in (args.exclude, *bounds)):
        parser.error("selection exclusions and size bounds require --stacked")
    if any(n is not None and n < 0 for n in (args.wave, args.limit, *bounds)):
        parser.error("wave and selection bounds must be nonnegative")
    baseline = json.loads(args.baseline.read_bytes())
    column = baseline["fields"].index("module")
    owned = {row[column] for row in baseline["modules"]}
    rows = json.loads(args.graph.read_bytes())
    times = reader_times(args.build_log)
    library = (args.package / ".lake/build/lib/lean").resolve()
    local = {row["name"] for row in rows if Path(row["object"]).is_relative_to(library)}
    ranks, barriers = rank(rows, owned, times, local=local)
    blocked = {name for name in owned if barriers[name]}
    selected = [r for r in ranks.values() if r["wave"] == args.wave]
    selected.sort(key=lambda r: (-r["direct_unlocks"], -r["measured_path_seconds"], -r["direct_readers"], r["module"]))
    summary = dict(active=len(owned), already_modular=len(owned)-len(blocked)-len(ranks),
                   convertible=len(ranks), blocked=len(blocked), timed_modules=len(owned & times.keys()),
                   local_outside_receipt=len(local - owned),
                   by_wave=dict(sorted(Counter(r["wave"] for r in ranks.values()).items())),
                   external_packages=dict(sorted(Counter(p for n in blocked for p in barriers[n]).items())),
                   single_port_unlocks=dict(sorted(Counter(next(iter(barriers[n])) for n in blocked
                                                           if len(barriers[n]) == 1).items())),
                   barrier_combinations=[{"packages": list(group), "modules": count} for group, count in
                                         Counter(tuple(sorted(barriers[n])) for n in blocked).most_common()],
                   candidates=selected[:args.limit])
    if args.stacked:
        stamps = baseline["fields"].index("file_identities_source_olean_trace_hash")
        sizes = {row[column]: (row[stamps][0][2], row[stamps][1][2]) for row in baseline["modules"]}
        excluded = set(args.exclude.read_text().splitlines()) if args.exclude else set()
        summary["candidates"], summary["selected_object_bytes"] = select_stacked(
            rows, ranks, sizes, excluded, wave=args.wave, limit=args.limit, max_object_bytes=args.max_object_bytes,
            max_source_bytes=args.max_source_bytes, max_prerequisites=args.max_prerequisites)
    if args.verify_source:
        summary["source_verification"] = verify_source_headers(baseline, rows, args.package, args.verify_source)
    if args.reader_groups or args.route_export_forwarders:
        summary["reader_groups"] = plan_reader_groups(args.package.resolve(),
            (row["module"] for row in summary["candidates"]),
            route_export_forwarders=args.route_export_forwarders)
    if args.live_legacy_check:
        headers = saved_headers(args.package.resolve(), "Mettapedia", "lean")
        selected_names = {row["module"] for row in summary["candidates"]}
        invalid = sorted(name for name, row in headers.items() if row["errors"])
        if invalid or (selected_names - headers.keys()):
            raise ValueError("the live source inventory does not cover the proposed modules cleanly")
        imports = {name: [edge["module"] for edge in headers[name]["result"]["imports"]]
                   for name in selected_names}
        summary["live_legacy_imports"] = legacy_provider_edges(headers, imports)
    if args.module:
        if args.module not in owned:
            parser.error("module outside the qualified local closure")
        summary["requested"] = dict(module=args.module, barriers=sorted(barriers[args.module]),
                                    conversion=ranks.get(args.module))
    print(json.dumps(summary, indent=2))


if __name__ == "__main__":
    main()
