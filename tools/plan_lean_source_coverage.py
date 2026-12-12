#!/usr/bin/env python3
"""Find the additional source roots needed to extend a qualified module set.

Run in the package's Lean environment. The plan follows every local import.
External imports remain requirements on the package profile used for a build.
"""

import argparse
from collections import Counter, defaultdict
from graphlib import CycleError, TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import subprocess
from tempfile import NamedTemporaryFile

from lean_lake_trace import stamp
from lean_module_paths import module_file, module_package, names_for_files


def sources(package, namespace):
    directory = package / module_file(namespace, "")
    files = []
    umbrella = directory.with_name(directory.name + ".lean")
    if umbrella.is_file():
        files.append(umbrella)
    for parent, children, names in os.walk(directory):
        children[:] = [d for d in children if not d.startswith(".") and
                       d not in {"Archive", "_archive", "MessyWIP"}]
        files.extend(Path(parent) / f for f in names if f.endswith(".lean") and not f.startswith("."))
    return sorted(f.relative_to(package) for f in files)


def header_batches(files):
    """Amortize Lean startup while keeping the path arguments bounded."""
    batch = []
    path_bytes = 0
    for file in files:
        size = len(os.fsencode(file)) + 1
        if batch and (len(batch) == 1024 or path_bytes + size > 128 * 1024):
            yield batch
            batch, path_bytes = [], 0
        batch.append(file)
        path_bytes += size
    if batch:
        yield batch


def read_header_batch(package, lean, files):
    result = subprocess.run([lean, "--deps-json", *files], cwd=package, text=True, capture_output=True)
    # Lean can report errors for one header while still returning the other rows.
    if not result.stdout.strip():
        result.check_returncode()
    return json.loads(result.stdout)["imports"]


def saved_headers(package, namespace, lean, *, cache_directory=None):
    cache = {}
    cached_names = {}
    cache_path = None
    identity = None
    if cache_directory is not None:
        identity = [str(package.resolve()), namespace,
                    subprocess.check_output([lean, "--version"], cwd=package, text=True)]
        cache_path = cache_directory / (sha256(json.dumps(identity).encode()).hexdigest() + ".json")
        try:
            snapshot = json.loads(cache_path.read_bytes())
            if snapshot["identity"] == identity:
                for path, saved, name, header in snapshot["entries"]:
                    file = Path(path)
                    cache[file] = (tuple(saved), header)
                    cached_names[file] = name
        except (OSError, ValueError, TypeError, KeyError):
            cache.clear()
            cached_names.clear()
    for _ in range(4):
        files = sources(package, namespace)
        if not files:
            raise ValueError(f"no active sources under {namespace}")
        observed = {f: stamp(package / f) for f in files}
        pending = [f for f in files if f not in cache or cache[f][0] != observed[f]]
        for batch in header_batches(pending):
            rows = read_header_batch(package, lean, batch)
            for f, row in zip(batch, rows, strict=True):
                if observed[f] is not None and stamp(package / f) == observed[f]:
                    cache[f] = (observed[f], row)
                else:
                    cache.pop(f, None)
        if files == sources(package, namespace) and all(
                f in cache and cache[f][0] == stamp(package / f) for f in files):
            missing_names = [f for f in files if f not in cached_names]
            if missing_names:
                cached_names.update(zip(missing_names, names_for_files(missing_names, lean, os.environ), strict=True))
            names = [cached_names[f] for f in files]
            if len(names) != len(set(names)):
                raise ValueError("two source files have the same module name")
            if cache_path is not None and (pending or missing_names or len(cache) != len(files)):
                cache_path.parent.mkdir(parents=True, exist_ok=True)
                entries = [(str(f), cache[f][0], cached_names[f], cache[f][1]) for f in files]
                with NamedTemporaryFile(mode="w", dir=cache_path.parent, delete=False) as stream:
                    replacement = Path(stream.name)
                    json.dump({"identity": identity, "entries": entries}, stream)
                replacement.replace(cache_path)
            return {n: cache[f][1] for n, f in zip(names, files, strict=True)}
    raise RuntimeError("source inventory continued to change during header capture")


def saved_reachable_headers(package, namespace, lean, roots, replacement_imports=None, *, package_roots=None):
    """Capture only the headers reachable from named sources in the owned packages.

    Follow both the source header and any proposed replacement imports. A
    change to a visited source invalidates the capture, including creation of
    a previously absent source. Unrelated source edits do not affect it.
    """
    roots = frozenset(roots)
    replacements = replacement_imports or {}
    routes = {namespace: package, **(package_roots or {})}
    cache = {}
    for _ in range(4):
        headers, observed = {}, {}
        pending = set(roots)
        while pending:
            names = sorted(pending)
            pending.clear()
            files_by_package = defaultdict(dict)
            for name in names:
                root = module_package(name, None, routes)
                if root is None:
                    continue
                relative = module_file(name, ".lean")
                if name in observed or any(part.startswith(".") or part in {"Archive", "_archive", "MessyWIP"}
                                           for part in relative.parts):
                    continue
                path = root / relative
                identity = stamp(path)
                observed[name] = (path, identity)
                pending.update(replacements.get(name, ()))
                if identity is not None:
                    files_by_package[root][relative] = name
            for root, files in files_by_package.items():
                missing = [file for file, name in files.items() if cache.get(name, (None,))[0] != observed[name]]
                for batch in header_batches(missing):
                    for file, row in zip(batch, read_header_batch(root, lean, batch), strict=True):
                        name = files[file]
                        cache[name] = (observed[name], row)
                for name in files.values():
                    row = cache[name][1]
                    headers[name] = row
                    if not row["errors"]:
                        pending.update(edge["module"] for edge in row["result"]["imports"])
        if all(stamp(path) == identity for path, identity in observed.values()):
            return headers
    raise RuntimeError("reachable source headers continued to change during capture")


def reachable_from(roots, dependencies):
    reached = set(roots)
    pending = list(roots)
    while pending:
        new = dependencies[pending.pop()] - reached
        reached.update(new)
        pending.extend(new)
    return reached


def coverage(headers, qualified, namespace):
    dependencies, missing, errors = {}, {}, {}
    for name, row in headers.items():
        if row["errors"]:
            errors[name] = row["errors"]
        imports = {e["module"] for e in row["result"]["imports"]} if not row["errors"] else set()
        owned = {n for n in imports if n == namespace or n.startswith(namespace + ".")}
        # Inspect the row's imports once. A difference against the entire
        # header dictionary would visit the inventory for every source.
        absent = {n for n in owned if n not in headers}
        if absent:
            missing[name] = sorted(absent)
        dependencies[name] = owned - absent

    topo = TopologicalSorter(dependencies)
    cycle = None
    try:
        topo.prepare()
    except CycleError as error:
        cycle = error.args[1]
    processed, usable = set(), set()
    while topo.is_active():
        wave = topo.get_ready()
        processed.update(wave)
        usable.update(n for n in wave if n not in errors and n not in missing and dependencies[n] <= usable)
        topo.done(*wave)

    imported = {dep for name in usable for dep in dependencies[name]}
    roots = usable - imported
    fixed = qualified & usable
    reached = reachable_from(fixed, dependencies)
    additions = roots - reached
    # Each maximal source has no incoming edge in the usable graph. Omitting
    # any one of these additions leaves that source outside the fixed closure.
    covered = reached | reachable_from(additions, dependencies)
    if covered != usable:
        raise ValueError("proposed roots leave a usable local source unreachable")
    return {
        "activeSources": len(headers), "receiptNamesPresent": len(qualified & headers.keys()),
        "sourcesOutsideReceipt": len(headers.keys() - qualified), "locallyResolvable": len(usable),
        "currentReachFromReceiptNames": len(reached), "fullRootCount": len(roots),
        "additionalRootCount": len(additions), "additionalRoots": sorted(additions),
        "blockedSources": sorted(headers.keys() - usable), "missingLocalImports": missing,
        "headerErrors": errors, "cycleWitness": cycle,
        "cyclicOrDependent": sorted(headers.keys() - processed),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--baseline", required=True, type=Path)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1] / "lean/mettapedia")
    parser.add_argument("--namespace", default="Mettapedia")
    parser.add_argument("--lean", default="lean")
    args = parser.parse_args()
    package = args.package.resolve()
    data = args.baseline.read_bytes()
    baseline = json.loads(data)
    homes = {r[0] for r in baseline["modules"]}
    prefix = subprocess.check_output([args.lean, "--print-prefix"], cwd=package, text=True).strip()
    headers = saved_headers(package, args.namespace, str(Path(prefix) / "bin/lean"))
    answer = coverage(headers, homes, args.namespace)
    external = Counter()
    for row in headers.values():
        if not row["errors"]:
            external.update({e["module"].split(".", 1)[0] for e in row["result"]["imports"]
                             if e["module"] != args.namespace and
                             not e["module"].startswith(args.namespace + ".")})
    answer["externalNamespaceUses"] = dict(sorted(external.items()))
    answer["receiptSha256"] = sha256(data).hexdigest()
    answer["sourceHeaderSha256"] = sha256(json.dumps(headers, sort_keys=True,
                                                       separators=(",", ":")).encode()).hexdigest()
    print(json.dumps(answer, ensure_ascii=False))


if __name__ == "__main__":
    main()
