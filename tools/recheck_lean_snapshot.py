#!/usr/bin/env python3
"""Recheck named Lean sources from freeze_lean_imports.py in dependency order.

Use a new output directory. Rechecked providers are visible to their
consumers and a failed provider blocks its dependent checks. All other
imports and declared elaboration inputs come from the snapshot. The receipt
includes Lake's freshness status at capture. Custom module setups and native
plugins need separate qualification.

Referenced imports are mapped from their recorded cache paths. A change to
those inputs invalidates the check. A paired replay can use
hold_reference_imports to retain the same files across both runs.
The Python replay API can share unchanged source files with a second captured
snapshot when both manifests describe the same sources without file inputs.
Referenced source files are checked in their original directory with explicit
identity and digest checks before and after replay.
An incremental caller can plan independent checks when referenced sources
change. Excluded sources and their consumers still require a fresh capture.
The replay API can stream revised source bytes for referenced modules. Existing
imports keep their captured order and flags. A paired manifest can record
additional ordinary imports for providers rebuilt in the same replay.
The projected mapping mode supplies only the captured imports reachable from
each source's checked header, following rebuilt sources as well as compiled imports.
"""

import argparse
from collections import defaultdict, deque
from collections.abc import Mapping
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import contextmanager, ExitStack, nullcontext
import fcntl
from functools import cache
from graphlib import TopologicalSorter
from hashlib import file_digest, sha256
import json
import os
from pathlib import Path
import stat
import subprocess
import sys
from tempfile import TemporaryFile

from freeze_lean_imports import (contents_digest, copy_artifacts, observes_source_location,
                                 reads_elaboration_files, sealed_identity, stamp)


ARTIFACT_GROUPS = ((".olean", ".olean.server", ".olean.private"), (".ir.sig", ".ir"))


class ReferencedSourceChanged(ValueError):
    """A live source no longer has the recorded identity or contents."""

    def __init__(self, module):
        super().__init__(f"referenced source changed: {module}")
        self.module = module


def source_module(entry):
    relative = Path(entry["copy"]).relative_to(entry["root"])
    return ".".join(relative.with_suffix("").parts)


def changed_active_sources(manifest, requested):
    """Compare live inputs with the recorded reference or copied source."""
    changed = set()
    for entry in manifest["sources"]:
        name = source_module(entry)
        if name not in requested:
            continue
        source = Path(entry["source"])
        reference = entry.get("reference")
        if reference is not None:
            differs = stamp(source) != tuple(reference["identity"])
        else:
            try:
                differs = contents_digest(source) != entry["sha256"]
            except FileNotFoundError:
                differs = True
        if differs:
            changed.add(name)
    return changed


def dependent_modules(dependencies, changed):
    """Include each changed module and all its transitive consumers."""
    consumers = defaultdict(set)
    for module, imports in dependencies.items():
        for provider in imports:
            consumers[provider].add(module)
    affected = set(changed)
    pending = list(affected)
    while pending:
        new = consumers[pending.pop()] - affected
        affected.update(new)
        pending.extend(new)
    return affected


def rebuilt_artifacts(sources):
    return {
        relative.with_suffix(extension)
        for _, _, relative in sources.values()
        for group in ARTIFACT_GROUPS
        for extension in group
    }


def validate_elaboration_inputs(snapshot, manifest):
    for entry in manifest.get("elaboration_inputs", []):
        path = snapshot / entry["copy"]
        link = os.readlink(path) if path.is_symlink() else None
        if (link != entry.get("link") or not path.resolve().is_relative_to(snapshot / "sources")
                or contents_digest(path) != entry["sha256"]):
            raise ValueError(f"captured elaboration input changed: {entry['copy']}")


@contextmanager
def materialize_deferred_source(snapshot, entry, *, copy_guard=None):
    """Use a single verified source copy at its captured relative location."""
    if entry.get("deferred_copy") is not True or "reference" not in entry:
        raise ValueError("source copy was not deferred at capture")
    original = Path(entry["source"])
    identity = tuple(entry["reference"]["identity"])
    source = snapshot / entry["copy"]
    root = snapshot / entry["root"]
    area = snapshot.resolve() / "sources"
    if (not source.resolve().is_relative_to(area) or not root.resolve().is_relative_to(area)
            or not source.resolve().is_relative_to(root.resolve())):
        raise ValueError(f"invalid location for a deferred source: {entry['copy']}")
    data = original.read_bytes()
    if stamp(original) != identity or sha256(data).hexdigest() != entry["sha256"]:
        raise ValueError(f"referenced source changed: {original.name}")
    with (snapshot / ".deferred-reader.lock").open("ab") as lease:
        fcntl.flock(lease, fcntl.LOCK_EX)
        if source.exists():
            materialized = stamp(source)
            if source.is_symlink() or not source.is_file() or source.read_bytes() != data:
                raise ValueError(f"unexpected interrupted source copy: {entry['copy']}")
        else:
            source.parent.mkdir(parents=True, exist_ok=True)
            with (copy_guard(data) if copy_guard is not None else nullcontext()):
                with source.open("xb") as output:
                    output.write(data)
                    output.flush()
                    status = os.fstat(output.fileno())
                    materialized = (status.st_dev, status.st_ino, status.st_size,
                                    status.st_mtime_ns, status.st_ctime_ns)
        try:
            if stamp(source) != materialized:
                raise ValueError(f"deferred source replaced before replay: {entry['copy']}")
            yield source, root
            if stamp(source) != materialized or contents_digest(source) != entry["sha256"]:
                raise ValueError(f"deferred source changed during replay: {entry['copy']}")
            if stamp(original) != identity or contents_digest(original) != entry["sha256"]:
                raise ValueError(f"referenced source changed during replay: {original.name}")
        finally:
            if materialized is not None and stamp(source) == materialized:
                source.unlink()


def check_streamed_header(lean, name, source, content, original, env, added_sources=()):
    text = content.decode()
    if reads_elaboration_files(text) or observes_source_location(text) or observes_source_location(source.read_text()):
        raise ValueError(f"source with location-dependent elaboration cannot be streamed: {name}")
    with TemporaryFile(dir="/dev/shm") as stream:
        stream.write(content)
        stream.flush()
        fd = stream.fileno()
        reply = subprocess.check_output([lean, "--deps-json", f"/proc/self/fd/{fd}"],
                                        pass_fds=(fd,), env=env)
    revised, = json.loads(reply)["imports"]
    if revised["errors"]:
        raise ValueError(f"streamed source changed its import header: {name}")
    expected = original["result"]
    actual = revised["result"]
    if added_sources:
        additions = set(added_sources)
        original_names = {entry["module"] for entry in expected["imports"]}
        if original_names & additions or len(additions) != len(added_sources):
            raise ValueError(f"duplicate approval for a streamed source import: {name}")
        added = [{"module": module, "importAll": False, "isExported": not expected["isModule"],
                  "isMeta": False} for module in added_sources]
        if [entry for entry in actual["imports"] if entry["module"] in additions] != added:
            raise ValueError(f"streamed source changed its import header: {name}")
        actual = {**actual, "imports": [entry for entry in actual["imports"] if entry["module"] not in additions]}
    if actual != expected:
        raise ValueError(f"streamed source changed its import header: {name}")
    return revised


def plan(snapshot, manifest, requested, env, *, link_imports=False, shared_sources=None,
         source_overrides=None, source_imports=None, excluded_sources=()):
    objects = snapshot / "objects"
    validate_elaboration_inputs(snapshot, manifest)
    modules = {entry["name"]: entry for entry in manifest["modules"]}
    excluded_sources = frozenset(excluded_sources)
    if requested & excluded_sources:
        raise ValueError("excluded sources cannot be requested for replay")
    # A partial replay never resolves an excluded source from a compiled cache.
    source_only = set(manifest.get("source_only_modules", [])) | excluded_sources
    allowed_additions = manifest.get("streamed_source_import_additions", {})
    sources = {}
    borrowed_sources, referenced_sources = {}, {}
    for entry in manifest["sources"]:
        source = snapshot / entry["copy"]
        root = snapshot / entry["root"]
        relative = source.relative_to(root)
        name = ".".join(relative.with_suffix("").parts)
        if name in requested:
            if name in sources:
                raise ValueError(f"multiple captured sources for {name}")
            if (reference := entry.get("reference")) is not None:
                source, root = Path(entry["source"]), Path(reference["root"])
                if not root.is_absolute() or source != root / relative or source.resolve() != source:
                    raise ValueError(f"invalid referenced source location: {name}")
                identity = tuple(reference["identity"])
                if stamp(source) != identity:
                    raise ReferencedSourceChanged(name)
                try:
                    data = source.read_bytes()
                except FileNotFoundError:
                    raise ReferencedSourceChanged(name) from None
                if sha256(data).hexdigest() != entry["sha256"] or stamp(source) != identity:
                    raise ReferencedSourceChanged(name)
                if reads_elaboration_files(data.decode()) and entry.get("deferred_copy") is not True:
                    raise ValueError(f"source with elaboration file inputs must be copied: {name}")
                if entry.get("deferred_copy") is True and name in (source_overrides or {}):
                    raise ValueError(f"a deferred source cannot be streamed: {name}")
                referenced_sources[source] = (identity, entry["sha256"])
            elif entry.get("deferred_copy"):
                raise ValueError(f"a deferred source requires a reference: {name}")
            elif shared_sources is not None and not source.exists():
                shared_root, shared_entries = shared_sources
                if shared_entries.get(entry["copy"]) != entry:
                    raise ValueError(f"no matching shared captured source: {name}")
                source, root = shared_root / entry["copy"], shared_root / entry["root"]
                if not source.resolve().is_relative_to(shared_root / "sources"):
                    raise ValueError(f"shared captured source is outside its snapshot: {name}")
                borrowed_sources[source] = entry["sha256"]
            if reference is None and contents_digest(source) != entry["sha256"]:
                raise ValueError(f"captured source changed: {name}")
            sources[name] = (source, root, relative.with_suffix(".olean"))
    if missing := requested.difference(sources):
        raise ValueError(f"missing captured sources: {', '.join(sorted(missing))}")
    if "reference_imports" in manifest:
        artifacts = {Path(entry["path"]): (Path(entry["root"]), entry["identity"])
                     for entry in manifest["files"] if entry["identity"] is not None}
    else:
        artifacts = {Path(entry["path"]): (objects, entry["identity"]) for entry in manifest["files"]}
        rebuilt_parts = rebuilt_artifacts(sources) if link_imports else set()
        for path in artifacts:
            artifact = objects / path
            if not artifact.resolve().is_relative_to(objects):
                raise ValueError(f"recorded artifact is outside the snapshot: {path}")
            try:
                mode = artifact.stat().st_mode
            except FileNotFoundError:
                raise ValueError(f"missing captured artifact: {path}") from None
            if not stat.S_ISREG(mode):
                raise ValueError(f"missing captured artifact: {path}")
            if link_imports and path not in rebuilt_parts and mode & 0o222:
                raise ValueError(f"shared compiled import must be read-only inside the snapshot: {path}")

    @cache
    def rebuilt_imports(name):
        if name in sources or name in source_only:
            return frozenset({name})
        return frozenset().union(*(rebuilt_imports(dep) for dep in modules[name]["imports"]))

    # Parse source imports in one Lean invocation so a requested provider can
    # be checked before its first compiled artifact exists.
    headers = json.loads(subprocess.check_output(
        [manifest["lean"], "--deps-json", *(row[0] for row in sources.values())],
        env=env, text=True,
    ))["imports"] if sources else []
    graph = {}
    for name, header in zip(sources, headers, strict=True):
        if header["errors"]:
            raise ValueError(f"invalid import header of {name}: {header['errors']}")
        if source_overrides and name in source_overrides:
            if sources[name][0] not in referenced_sources:
                raise ValueError(f"streamed source must have been referenced at capture: {name}")
            additions = allowed_additions.get(name, ())
            if any(provider == name or (provider not in sources and
                                       (provider in source_only or provider not in modules))
                   for provider in additions):
                raise ValueError(f"new streamed import must be a captured source or retained compiled import: {name}")
            header = check_streamed_header(manifest["lean"], name, sources[name][0], source_overrides[name],
                                           header, env, additions)
        dependencies = set()
        for entry in header["result"]["imports"]:
            imported = entry["module"]
            if imported in sources:
                dependencies.add(imported)
            elif imported in source_only:
                raise ValueError(f"{name} requires source-only module {imported}. "
                                 f"Include {imported} in the recheck.")
            elif imported not in modules:
                raise ValueError(f"{name} has an unrecorded import: {imported}")
            elif providers := rebuilt_imports(imported):
                raise ValueError(
                    f"{name} imports {imported}, whose captured objects depend on "
                    f"{', '.join(sorted(providers))}. Include {imported} in the recheck."
                )
        graph[name] = sorted(dependencies)
        if source_imports is not None:
            source_imports[name] = tuple(entry["module"] for entry in header["result"]["imports"])
    return sources, graph, artifacts, borrowed_sources, referenced_sources


def plan_unchanged_sources(snapshot, manifest, requested, env, source_dependencies, *,
                           source_overrides=None, source_imports=None):
    """Plan the independent source checks while deferring changed branches.

    The recorded dependency headers select candidates. The ordinary planner
    still parses each retained source and checks every import it will use.
    """
    dependencies = {row["name"]: row["imports"] for row in manifest["modules"]}
    additions = manifest.get("streamed_source_import_additions", {})
    for name in requested:
        dependencies[name] = (*source_dependencies[name], *additions.get(name, ()))
    changed = changed_active_sources(manifest, requested)
    while True:
        excluded = dependent_modules(dependencies, changed) & requested if changed else set()
        try:
            available = plan(snapshot, manifest, requested - excluded, env,
                             source_overrides=source_overrides, source_imports=source_imports,
                             excluded_sources=excluded)
        except ReferencedSourceChanged as error:
            if error.module in changed:
                raise
            changed.add(error.module)
        else:
            return available, excluded


def validate_sealed_imports(snapshot, manifest, artifacts):
    sealed = manifest.get("sealed_artifacts")
    if sealed is None:
        raise ValueError("mapped imports require a sealed snapshot")
    for relative in artifacts:
        status = (snapshot / "objects" / relative).lstat()
        if (not stat.S_ISREG(status.st_mode) or status.st_mode & 0o222
                or sealed_identity(status) != sealed.get(str(relative))):
            raise ValueError(f"captured import changed: {relative}")


def required_source_providers(graph, module):
    """Follow the checked source dependency graph to its rebuilt providers."""
    pending = list(graph[module])
    providers = set()
    while pending:
        name = pending.pop()
        if name not in providers:
            providers.add(name)
            pending.extend(graph[name])
    return sorted(providers)


def project_import_map(retained, dependencies, module):
    """Select the retained artifact bundles reached through the checked import graph."""
    pending = list(dependencies[module])
    seen = set()
    projected = {}
    while pending:
        name = pending.pop()
        if name in seen:
            continue
        seen.add(name)
        if name in retained:
            projected[name] = retained[name]
        pending.extend(dependencies[name])
    return projected


def reference_entries(manifest, rebuilt):
    for entry in manifest["files"]:
        relative = Path(entry["path"])
        root = Path(entry["root"])
        if relative.is_absolute() or ".." in relative.parts or not root.is_absolute():
            raise ValueError(f"invalid referenced artifact: {relative}")
        if relative in rebuilt:
            continue
        expected = tuple(entry["identity"]) if entry["identity"] is not None else None
        yield relative, root / relative, expected


def _compiled_identity_and_digest(path, expected=None):
    def identity(status):
        return (status.st_dev, status.st_ino, status.st_size, status.st_mtime_ns, status.st_ctime_ns)

    descriptor = os.open(path, os.O_RDONLY | os.O_CLOEXEC | os.O_NONBLOCK)
    with os.fdopen(descriptor, "rb") as stream:
        start = os.fstat(stream.fileno())
        before = identity(start)
        if not stat.S_ISREG(start.st_mode) or (expected is not None and before[:4] != expected[:4]):
            raise ValueError(f"compiled import identity changed before hashing: {path.name}")
        digest = file_digest(stream, "sha256").hexdigest()
        if identity(os.fstat(stream.fileno())) != before:
            raise ValueError(f"compiled import changed while hashing: {path.name}")
    return before, digest


def seal_displaced_reference_imports(manifest_bytes, retained):
    """Record displaced cache bytes from handles to the original captured inputs."""
    manifest = json.loads(manifest_bytes)
    artifacts = {}
    for _, path, expected in reference_entries(manifest, frozenset()):
        original = retained.get(path)
        if expected is None or original is None or original == path:
            continue
        current = stamp(path)
        if current is not None and current[:4] == expected[:4]:
            continue
        try:
            _, digest = _compiled_identity_and_digest(original, expected)
        except FileNotFoundError:
            # A donor replay can finish before its retained path is opened.
            continue
        artifacts[str(path)] = {"identity": list(expected), "sha256": digest}
    return {"manifest_sha256": sha256(manifest_bytes).hexdigest(), "artifacts": artifacts}


def equivalent_reference_imports(manifest_bytes, missing, seal):
    """Find current cache identities with the authenticated bytes of a missing input."""
    if seal["manifest_sha256"] != sha256(manifest_bytes).hexdigest():
        raise ValueError("compiled import seal belongs to a different snapshot")
    manifest = json.loads(manifest_bytes)
    recorded = {path: expected for _, path, expected in reference_entries(manifest, frozenset())}
    equivalents = {}
    for spelling, artifact in seal["artifacts"].items():
        path = Path(spelling)
        expected = recorded.get(path)
        if expected != tuple(artifact["identity"]):
            raise ValueError(f"compiled import seal has a different identity: {path.name}")
        if path not in missing:
            continue
        current = stamp(path)
        if current is None or current[2] != expected[2]:
            continue
        try:
            identity, digest = _compiled_identity_and_digest(path, current)
        except (FileNotFoundError, ValueError):
            continue
        if identity == current == stamp(path) and digest == artifact["sha256"]:
            equivalents[path] = {"from": artifact["identity"], "to": list(identity), "sha256": digest}
    return equivalents


def validate_reference_imports(manifest, rebuilt, pinned=None):
    expected_lean = tuple(manifest["reference_imports"]["lean_identity"])
    if stamp(Path(manifest["lean"])) != expected_lean:
        raise ValueError("recorded Lean executable changed")
    for relative, path, expected in reference_entries(manifest, rebuilt):
        if pinned is not None:
            # Optional parts absent from the captured map stay absent from replay.
            if expected is None:
                continue
            retained = pinned.get(path)
            actual = stamp(retained) if retained is not None else None
            # Replacing a pathname can change the held inode's link count and ctime.
            if actual is None or actual[:4] != expected[:4]:
                raise ValueError(f"retained compiled import changed: {relative}")
        elif stamp(path) != expected:
            raise ValueError(f"referenced compiled import changed: {relative}")


class _RetainedArtifacts(Mapping):
    """Generate each retained path from its descriptor when a reader needs it."""

    __slots__ = ("directory", "descriptors")

    def __init__(self, directory, descriptors):
        self.directory = directory
        self.descriptors = descriptors

    def __getitem__(self, path):
        if not isinstance(path, Path):
            raise KeyError(path)
        return self.directory / str(self.descriptors[os.fspath(path)])

    def __iter__(self):
        return map(Path, self.descriptors)

    def __len__(self):
        return len(self.descriptors)


@contextmanager
def hold_reference_imports(manifest, rebuilt=frozenset(), *, from_pins=None):
    """Retain referenced cache files, optionally from an existing replay's descriptors."""
    directory = Path(f"/proc/{os.getpid()}/fd")
    if not directory.is_dir():
        raise ValueError("retaining compiled imports requires a process descriptor filesystem")
    if "reference_imports" not in manifest:
        raise ValueError("retaining compiled imports requires a referenced snapshot")
    import resource

    validate_reference_imports(manifest, rebuilt, from_pins)
    omitted = {os.fspath(relative) for relative in rebuilt}
    count = sum(entry["identity"] is not None and entry["path"] not in omitted
                for entry in manifest["files"])
    soft, hard = resource.getrlimit(resource.RLIMIT_NOFILE)
    requested = count + sum(1 for _ in directory.iterdir()) + 128
    raise_limit = soft != resource.RLIM_INFINITY and requested > soft
    if raise_limit:
        if hard != resource.RLIM_INFINITY and requested > hard:
            raise ValueError(f"retaining these imports requires {requested} file descriptors")
        resource.setrlimit(resource.RLIMIT_NOFILE, (requested, hard))
    descriptors = {}
    try:
        for relative, path, expected in reference_entries(manifest, rebuilt):
            if expected is None:
                continue
            key = os.fspath(path)
            descriptor = descriptors.get(key)
            if descriptor is None:
                source = path if from_pins is None else from_pins[path]
                descriptor = os.open(source, os.O_RDONLY | os.O_CLOEXEC)
                descriptors[key] = descriptor
            status = os.fstat(descriptor)
            actual = (status.st_dev, status.st_ino, status.st_size, status.st_mtime_ns, status.st_ctime_ns)
            same = actual == expected if from_pins is None else actual[:4] == expected[:4]
            if not same or not stat.S_ISREG(status.st_mode):
                raise ValueError(f"referenced compiled import changed while retaining it: {relative}")
        from_pins = None
        pinned = _RetainedArtifacts(directory, descriptors)
        yield pinned
        validate_reference_imports(manifest, rebuilt, pinned)
    finally:
        for descriptor in descriptors.values():
            os.close(descriptor)
        descriptors.clear()
        if raise_limit:
            resource.setrlimit(resource.RLIMIT_NOFILE, (soft, hard))


def module_artifacts(root, relative, present):
    return [
        [os.fspath(root / part) for suffix in group
         if present(part := relative.with_suffix(suffix))]
        for group in ARTIFACT_GROUPS
    ]


def recheck(snapshot, output, requested, max_memory, measure=False, jobs=1,
            link_imports=False, map_imports=False, *, pinned_imports=None, shared_sources_from=None,
            source_overrides=None, project_imports=False):
    if jobs < 1:
        raise ValueError("jobs must be positive")
    map_imports = map_imports or project_imports
    if link_imports and map_imports:
        raise ValueError("select one retained import mode")
    manifest_path = snapshot / "snapshot.json"
    manifest_bytes = manifest_path.read_bytes()
    manifest_digest = sha256(manifest_bytes).hexdigest()
    manifest = json.loads(manifest_bytes)
    shared_sources = None
    if shared_sources_from is not None:
        shared_root = shared_sources_from.resolve()
        previous = json.loads((shared_root / "snapshot.json").read_bytes())
        if manifest.get("elaboration_inputs") or previous.get("elaboration_inputs"):
            raise ValueError("sharing source files requires snapshots without captured elaboration inputs")
        shared_sources = (shared_root, {entry["copy"]: entry for entry in previous["sources"]})
    reference_imports = "reference_imports" in manifest
    source_overrides = dict(source_overrides or {})
    if source_overrides:
        if not reference_imports:
            raise ValueError("streamed sources require referenced imports")
        if not source_overrides.keys() <= requested or any(not isinstance(v, bytes) for v in source_overrides.values()):
            raise ValueError("streamed sources must supply bytes for requested modules")
    if pinned_imports is not None and not reference_imports:
        raise ValueError("retained compiled imports require a referenced snapshot")
    if reference_imports:
        if link_imports:
            raise ValueError("referenced imports require mapped replay")
        map_imports = True
    env = {**os.environ, "LEAN_SYSROOT": manifest["lean_sysroot"],
           "LEAN_PATH": str(snapshot / "objects")}
    source_imports = {} if project_imports else None
    sources, graph, artifacts, borrowed_sources, referenced_sources = plan(
        snapshot, manifest, requested, env, link_imports=link_imports or map_imports,
        shared_sources=shared_sources, source_overrides=source_overrides, source_imports=source_imports)
    scheduler = TopologicalSorter(graph)
    scheduler.prepare()
    # Every rebuilt module supplies its new artifact parts to dependent checks.
    rebuilt = rebuilt_artifacts(sources)
    for path in rebuilt:
        artifacts.pop(path, None)
    if map_imports:
        if reference_imports:
            validate_reference_imports(manifest, rebuilt, pinned_imports)
        else:
            validate_sealed_imports(snapshot, manifest, artifacts)
        retained = {}
        rebuilt_imports = {}
        for entry in manifest["modules"]:
            if entry["name"] in sources:
                continue
            relative = Path(entry["relative"])
            if relative not in artifacts:
                raise ValueError(f"missing recorded import parts: {entry['name']}")
            root = artifacts[relative][0]
            parts = module_artifacts(root, relative, lambda part:
                                     part in artifacts and artifacts[part][0] == root)
            if entry["moduleSystem"] and len(parts[0]) != len(ARTIFACT_GROUPS[0]):
                raise ValueError(f"missing recorded import parts: {entry['name']}")
            retained[entry["name"]] = parts if pinned_imports is None else [
                [os.fspath(pinned_imports[Path(path)]) for path in group] for group in parts]
    if project_imports:
        import_dependencies = {entry["name"]: entry["imports"] for entry in manifest["modules"]}
        import_dependencies.update(source_imports)
    output.mkdir(parents=True, exist_ok=False)
    products = output / "objects"
    logs = output / "logs"
    logs.mkdir()
    products.mkdir()
    if map_imports:
        env["LEAN_PATH"] = ""
    else:
        copy_artifacts(artifacts, products, link=link_imports)
        env["LEAN_PATH"] = str(products)
    command = [manifest["lean"], "-j1"]
    if max_memory is not None:
        command += ["-M", str(max_memory)]
    deferred = {Path(entry["source"]): entry for entry in manifest["sources"]
                if entry.get("deferred_copy") is True}

    def check(name, setup):
        source, root, relative = sources[name]
        olean = products / relative
        olean.parent.mkdir(parents=True, exist_ok=True)
        log = logs / f"{name}.log"
        variant = source_overrides.get(name)
        with log.open("w") as handle, ExitStack() as resources:
            if source in deferred:
                validate_elaboration_inputs(snapshot, manifest)
                source, root = resources.enter_context(materialize_deferred_source(snapshot, deferred[source]))
            invocation = [*command, "--root", root, "-o", olean]
            if measure:
                timing = log.with_suffix(".time")
                invocation = ["/usr/bin/time", "-q", "-f", "%e %U %S %M", "-o", timing, *invocation]
            options = {}
            if variant is None:
                invocation.append(source)
                if setup is not None:
                    invocation.append("--setup=/dev/stdin")
            else:
                settings = resources.enter_context(TemporaryFile(dir="/dev/shm"))
                settings.write(setup)
                settings.flush()
                fd = settings.fileno()
                options["pass_fds"] = (fd,)
                invocation.extend([f"--setup=/proc/self/fd/{fd}", "--stdin"])
            code = subprocess.run(invocation, env=env, input=setup if variant is None else variant,
                                  stdout=handle, stderr=subprocess.STDOUT, check=False, **options).returncode
        status = "passed" if code == 0 and olean.is_file() else "failed"
        entry = {"status": status, "returncode": code, "log": str(log.relative_to(output))}
        if measure:
            wall, user, system, rss = timing.read_text().split()
            entry["measurement"] = {
                "wall_seconds": float(wall),
                "cpu_seconds": round(float(user) + float(system), 2),
                "peak_rss_kib": int(rss),
                "olean_bytes": olean.stat().st_size if status == "passed" else None,
            }
        return entry

    results = {}
    projected_counts = {}
    ready = deque(scheduler.get_ready())
    running = {}
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while ready or running:
            while ready and len(running) < jobs:
                name = ready.popleft()
                blockers = [dep for dep in graph[name] if results[dep]["status"] != "passed"]
                if blockers:
                    results[name] = {"status": "blocked", "dependencies": blockers}
                    print(f"blocked {name} ({', '.join(blockers)})", flush=True)
                    scheduler.done(name)
                    ready.extend(scheduler.get_ready())
                else:
                    setup = None
                    if map_imports:
                        # The planner rejects any captured import that needs an
                        # intermediary rebuild. All rebuilt providers are in this graph.
                        providers = {module: rebuilt_imports[module]
                                     for module in required_source_providers(graph, name)}
                        captured = retained
                        if project_imports:
                            captured = project_import_map(retained, import_dependencies, name)
                            projected_counts[name] = len(captured)
                        setup = json.dumps({
                            "name": name, "isModule": False, "importArts": {**captured, **providers},
                            "dynlibs": [], "plugins": [], "options": {},
                        }).encode()
                    running[pool.submit(check, name, setup)] = name
            if running:
                finished, _ = wait(running, return_when=FIRST_COMPLETED)
                for future in sorted(finished, key=running.__getitem__):
                    name = running.pop(future)
                    entry = future.result()
                    results[name] = entry
                    if map_imports and entry["status"] == "passed":
                        relative = sources[name][2]
                        rebuilt_imports[name] = module_artifacts(
                            products, relative, lambda part: (products / part).is_file())
                    print(f"{entry['status']} {name}", flush=True)
                    scheduler.done(name)
                ready.extend(scheduler.get_ready())
    if contents_digest(manifest_path) != manifest_digest:
        raise ValueError("snapshot manifest changed during replay")
    validate_elaboration_inputs(snapshot, manifest)
    for source, expected in borrowed_sources.items():
        if contents_digest(source) != expected:
            raise ValueError(f"shared captured source changed during replay: {source.name}")
    for source, (identity, expected) in referenced_sources.items():
        if stamp(source) != identity or contents_digest(source) != expected:
            raise ValueError(f"referenced source changed during replay: {source.name}")
    receipt = {
        "snapshot_manifest_sha256": manifest_digest,
        "lean_version": manifest["lean_version"],
        "lake_freshness_at_capture": manifest["lake_freshness"],
        "jobs": jobs,
        "results": dict(sorted(results.items())),
    }
    if link_imports:
        receipt["linked_retained_imports"] = len(artifacts)
    if shared_sources is not None:
        receipt["shared_source_files"] = len(borrowed_sources)
    if referenced_sources:
        receipt["referenced_source_files"] = len(referenced_sources)
    if source_overrides:
        receipt["streamed_source_sha256"] = {name: sha256(data).hexdigest() for name, data in source_overrides.items()}
    if map_imports:
        if reference_imports:
            validate_reference_imports(manifest, rebuilt, pinned_imports)
            receipt["referenced_retained_imports"] = len(artifacts)
            if pinned_imports is not None:
                receipt["pinned_retained_imports"] = len(artifacts)
        else:
            validate_sealed_imports(snapshot, manifest, artifacts)
        receipt["mapped_retained_imports"] = len(artifacts)
    if project_imports:
        receipt["projected_import_modules"] = dict(sorted(projected_counts.items()))
    (output / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    return int(any(entry["status"] != "passed" for entry in results.values()))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("snapshot", type=Path)
    parser.add_argument("output", type=Path)
    parser.add_argument("modules", nargs="+", help="captured module names")
    parser.add_argument("--max-memory", type=int, help="Lean memory limit in MiB")
    parser.add_argument("--measure", action="store_true",
                        help="record GNU time and olean size for each executed module")
    imports = parser.add_mutually_exclusive_group()
    imports.add_argument("--link-imports", action="store_true",
                         help="link the snapshot's read-only retained imports into the product view")
    imports.add_argument("--map-imports", action="store_true",
                         help="load sealed imports in place with a Lean module setup")
    imports.add_argument("--project-imports", action="store_true",
                         help="map only transitive imports from each checked Lean header")
    parser.add_argument("--jobs", type=int, default=1,
                        help="maximum independent Lean checks running at once")
    args = parser.parse_args()
    try:
        return recheck(args.snapshot.resolve(), args.output.resolve(),
                       set(args.modules), args.max_memory, args.measure, args.jobs,
                       args.link_imports, args.map_imports, project_imports=args.project_imports)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"snapshot recheck failed: {error}", file=sys.stderr)
        return 1


if __name__ == "__main__":
    sys.exit(main())
