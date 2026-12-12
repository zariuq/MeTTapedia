#!/usr/bin/env python3
"""Capture a Lean import closure for isolated source checks.

Run under the intended Lake environment or select its Lean with --lean. The
manifest records the pinned binary, compiled artifacts, input sources, and any
requested Lake freshness check.
Run rechecks with the recorded Lean binary and LEAN_SYSROOT, LEAN_PATH set to
the snapshot's objects directory, and --root set to the recorded copied root.
Use --workspace-root to preserve known source-relative literal file reads.
Pass other inputs explicitly with --elaboration-input. Native plugins and custom
module setups need separate capture.

Use --reference-imports to record compiled imports in the current cache
without copying them. Replay validates those paths before and after checking.
Use --reference-sources to record source identities in place. With
--workspace-root, modules that read literal files are copied with their inputs.
Use --defer-file-reader-sources on a referenced snapshot to copy those Lean
sources only during their checks. Their elaboration inputs are still captured.
"""

import argparse
from collections import defaultdict, deque
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import stat
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_lake_trace import lake_inputs, read_input_trace, stamp
from lean_module_paths import module_file, names_for_files


FILE_TRIVIA = (
    r'(?P<comment>/-)|--[^\n]*|r(?P<hashes>#+)".*?"(?P=hashes)|«[^»]*»|'
    r"""'(?:[^'\\\n]|\\.)'|"""
)
STRING_LITERAL = r'"(?:[^"\\\n]|\\.)*"'
OTHER_STRING = r'"(?:[^"\\]|\\.)*"'
FILE_READ_TOKEN = re.compile(
    FILE_TRIVIA +
    r'(?<![\w.])(?:(?P<tree>#module_tree)|#module_file|petta_source_file%|'
    r'parser_(?:pack_text|snapshot_grammar)_file%|'
    r'metta_sexpr_(?:(?:pinned|program|commands|command_chunks|lines)_)?file%\s+(?:petta|he)|'
    r'include_str|include_bytes)'
    r'\s+(?P<path>' + STRING_LITERAL + r')|' + OTHER_STRING,
    re.DOTALL,
)
SOURCE_LOCATION_TOKEN = re.compile(
    FILE_TRIVIA + r'(?<![\w.])(?P<location>__FILE__|__DIR__|__dir__)(?!\w)|' + OTHER_STRING,
    re.DOTALL,
)
MODULE_IMPORT_TOKEN = re.compile(
    FILE_TRIVIA +
    r'(?<![\w.])import\s+(?P<path>' + STRING_LITERAL + r')\s+as\b|'
    r'(?P<body>\bModule\b)|' + OTHER_STRING,
    re.DOTALL,
)
MODULE_TREE_SUFFIX_TOKEN = re.compile(
    r'(?P<comment>/-)|(?P<line_comment>--[^\n]*)|'
    r'(?P<string>' + STRING_LITERAL + r')|(?:«[^»]*»|[\w\']+)(?:\.(?:«[^»]*»|[\w\']+))*|\S',
)
BLOCK_COMMENT_MARKER = re.compile(r"/-|-/")


def file_tokens(text, pattern):
    """Skip nested block comments before considering a file-form token."""
    offset = 0
    while match := pattern.search(text, offset):
        offset = match.end()
        if match["comment"]:
            depth = 1
            for marker in BLOCK_COMMENT_MARKER.finditer(text, offset):
                depth += 1 if marker[0] == "/-" else -1
                if depth == 0:
                    offset = marker.end()
                    break
            else:
                return
        else:
            yield match


def literal_path(literal, directory):
    try:
        spelling = Path(json.loads(literal))
    except json.JSONDecodeError:
        # Other Lean string escapes can be captured explicitly.
        return None
    if not spelling.is_absolute():
        return Path(os.path.abspath(directory / spelling))
    return None


def module_tree_roots(text, offset, directory):
    """Read the optional literal search roots after the command's alias."""
    tokens = (match for match in file_tokens(text[offset:], MODULE_TREE_SUFFIX_TOKEN)
              if match["line_comment"] is None)
    keyword = next(tokens, None)
    if keyword is None or keyword[0] != "as" or next(tokens, None) is None:
        return []
    keyword = next(tokens, None)
    if keyword is None or keyword[0] != "using":
        return []
    bracket = next(tokens, None)
    if bracket is None or bracket[0] != "[":
        raise ValueError("expected a literal module search-root list")
    roots = []
    for token in tokens:
        if token[0] == "]":
            return roots
        if token[0] == ",":
            continue
        if token["string"] is None:
            raise ValueError("expected a literal module search root")
        roots.append(Path(os.path.abspath(directory / json.loads(token["string"]))))
    raise ValueError("unterminated module search-root list")


def module_tree_inputs(root, workspace_root, search_roots=()):
    """Follow the loader's sibling-first, canonical import resolution."""
    visited = set()
    pending = [root]
    while pending:
        path = pending.pop()
        resolved = path.resolve(strict=True)
        if workspace_root is not None and not resolved.is_relative_to(workspace_root):
            raise ValueError(f"module input is outside the workspace root: {path}")
        yield path
        if resolved in visited:
            continue
        visited.add(resolved)
        if resolved != path:
            yield resolved
        children = []
        for match in file_tokens(resolved.read_text(), MODULE_IMPORT_TOKEN):
            if match["body"]:
                break
            if not match["path"]:
                continue
            child = literal_path(match["path"], resolved.parent)
            if child is None:
                continue
            if search_roots and not child.exists():
                spelling = json.loads(match["path"])
                candidates = [Path(os.path.abspath(directory / spelling)) for directory in search_roots]
                found = [candidate for candidate in candidates if candidate.is_file()]
                if len({candidate.resolve(strict=True) for candidate in found}) > 1:
                    raise ValueError(f"ambiguous module import {spelling!r} from {resolved.parent}")
                if found:
                    children.extend(found)
                    continue
            children.append(child)
        pending.extend(reversed(children))


def literal_elaboration_inputs(source, workspace_root=None, *, text=None):
    """Recognize source-relative file forms outside comments and strings."""
    seen = set()
    text = source.read_text() if text is None else text
    for match in file_tokens(text, FILE_READ_TOKEN):
        if not match["path"]:
            continue
        path = literal_path(match["path"], source.parent)
        if path is None or not path.is_file():
            continue
        paths = (module_tree_inputs(path, workspace_root, module_tree_roots(text, match.end(), source.parent))
                 if match["tree"] else [path])
        for included in paths:
            if included not in seen:
                seen.add(included)
                yield included


def reads_elaboration_files(text):
    return any(match["path"] for match in file_tokens(text, FILE_READ_TOKEN))


def observes_source_location(text):
    return any(match["location"] for match in file_tokens(text, SOURCE_LOCATION_TOKEN))


def run_text(command, env=None):
    return subprocess.check_output(command, env=env, text=True).strip()


def contents_digest(path):
    return sha256(path.read_bytes()).hexdigest()


def import_only_fingerprints(sources, lean="lean", *, require_all=True):
    """Certify import-only sources, optionally selecting them from a mixed batch."""
    data = {path: path.read_bytes() for path in sources}
    if not data:
        return {}
    helper = Path(__file__).with_name("lean_import_graph.lean")
    ends = json.loads(run_text([lean, "--run", helper, "--header-ends", *data]))
    trivia = re.compile(r"[ \t\r\n]+|--[^\r\n]*|/-")
    fingerprints = {}
    for path, end in zip(data, ends, strict=True):
        if path.read_bytes() != data[path] or not 0 <= end <= len(data[path]):
            raise ValueError(f"source changed during aggregate classification: {path}")
        tail = data[path][end:].decode()
        offset = 0
        while offset < len(tail):
            entry = trivia.match(tail, offset)
            if entry is None:
                if require_all:
                    raise ValueError(f"commands after the import header of {path}")
                break
            offset = entry.end()
            if entry[0] != "/-":
                continue
            depth = 1
            for marker in BLOCK_COMMENT_MARKER.finditer(tail, offset):
                depth += 1 if marker[0] == "/-" else -1
                if depth == 0:
                    offset = marker.end()
                    break
            if depth:
                raise ValueError(f"unterminated comment after the import header of {path}")
        else:
            fingerprints[path] = sha256(data[path]).hexdigest()
    return fingerprints


def export_forwarder_fingerprints(sources, lean="lean", *, require_all=True):
    """Bind the ordinary export check to sources with only parsed namespace and export commands."""
    data = {path: path.read_bytes() for path in sources}
    if not data:
        return {}
    helper = Path(__file__).with_name("lean_import_graph.lean")
    forwarders = json.loads(run_text([lean, "--run", helper, "--export-forwarders", *data]))
    fingerprints = {}
    for path, is_forwarder in zip(data, forwarders, strict=True):
        if path.read_bytes() != data[path]:
            raise ValueError(f"source changed during export-forwarder classification: {path}")
        if is_forwarder:
            fingerprints[path] = sha256(data[path]).hexdigest()
        elif require_all:
            raise ValueError(f"commands outside the export-forwarder scope of {path}")
    return fingerprints


def compiled_export_interfaces(sources_and_objects, lean="lean"):
    """Read direct aliases from artifacts whose Lake input trace attests the source."""
    if not sources_and_objects:
        return {}
    helper = Path(__file__).with_name("lean_import_graph.lean")
    sources = {path: contents_digest(path) for path in sources_and_objects}
    objects = {path: stamp(path) for path in sources_and_objects.values()}
    source_hashes = json.loads(run_text([lean, "--run", helper, "--lake-source-hashes", *sources]))
    exports = json.loads(run_text([lean, "--run", helper, "--direct-aliases", *sources_and_objects.values()]))
    interfaces = {}
    for (source, obj), lake_hash, aliases in zip(sources_and_objects.items(), source_hashes, exports, strict=True):
        status, inputs = read_input_trace(obj, objects[obj])
        if status != "matched_trace" or (str(source.resolve()), lake_hash) not in inputs:
            raise ValueError(f"{obj}: no matching Lake source input for {source}")
        if stamp(obj) != objects[obj] or contents_digest(source) != sources[source]:
            raise ValueError(f"artifact or source changed while reading export interface: {source}")
        if not aliases:
            raise ValueError(f"{obj}: no direct aliases in the compiled forwarder")
        interfaces[source] = {"sourceSha256": sources[source], "aliases": aliases}
    return interfaces


def read_import_graph(lean, helper, sources, env, source_only, object_overrides, report_missing):
    bootstrap = dict(os.environ if env is None else env)
    payload = {"searchPath": bootstrap.pop("LEAN_PATH", ""),
               "sourceOnly": sorted(source_only),
               "reportMissing": report_missing,
               "sources": [os.fspath(source) for source in sources],
               "objectOverrides": [[name, os.fspath(path)]
                                   for name, path in (object_overrides or {}).items()]}
    with TemporaryDirectory(prefix="lean-import-graph-") as temporary:
        request = Path(temporary) / "request.json"
        request.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")
        return json.loads(run_text([lean, "--run", helper, "--request", request], bootstrap))


def import_graph(lean, helper, sources, env=None, source_only=(), *, object_overrides=None):
    modules = read_import_graph(lean, helper, sources, env, source_only, object_overrides, False)
    return sorted(modules, key=lambda module: module["name"])


def dependent_module_ranks(dependencies, changed):
    """Record the distance of each affected module to a changed input."""
    consumers = defaultdict(set)
    for module, imports in dependencies.items():
        for provider in imports:
            consumers[provider].add(module)
    ranks = dict.fromkeys(changed, 0)
    pending = deque(ranks)
    while pending:
        provider = pending.popleft()
        for consumer in consumers[provider]:
            if consumer not in ranks:
                ranks[consumer] = ranks[provider] + 1
                pending.append(consumer)
    return ranks


def dependent_modules(dependencies, changed):
    """Include changed modules and every transitive consumer in these headers."""
    return set(dependent_module_ranks(dependencies, changed))


def dependency_cut_packet(dependencies, changed):
    """Produce the cut certificate for a complete recorded dependency graph."""
    changed = frozenset(changed)
    names = sorted(dependencies)
    index = {name: position for position, name in enumerate(names)}
    if not changed <= index.keys():
        raise ValueError("a changed target is outside the recorded dependency graph")
    inputs = [[index[provider] for provider in dependencies[name]] for name in names]
    ranks = dependent_module_ranks(dependencies, changed)
    return ranks, {"inputs": inputs, "mismatches": [name in changed for name in names],
                   "ranks": [ranks.get(name) for name in names]}


def repair_source_inputs(lean, helper, named_sources, source_root, env, *, object_overrides=None,
                         additional_source_roots=()):
    """Return the repaired sources and the compiled graph observed at the fixed point."""
    sources = dict(named_sources)
    compiled_replacements = frozenset(object_overrides or ())
    while True:
        observed = read_import_graph(lean, helper, sources.values(), env, sources, object_overrides, True)
        changed = sources.keys() | set(observed["missing"]) | compiled_replacements
        dependencies = {}
        for module in observed["modules"]:
            name, path = module["name"], Path(module["object"])
            dependencies[name] = module["imports"]
            if module["moduleSystem"] and any(not path.with_suffix(ext).is_file()
                    for ext in (".olean.server", ".olean.private")):
                changed.add(name)
            if path.with_suffix(".ir.sig").is_file() and not path.with_suffix(".ir").is_file():
                changed.add(name)
        added = dependent_modules(dependencies, changed) - sources.keys() - compiled_replacements
        if not added:
            if observed["missing"]:
                raise ValueError(f"unavailable compiled inputs: {', '.join(observed['missing'])}")
            return sources, sorted(observed["modules"], key=lambda module: module["name"])
        for name in sorted(added):
            relative = module_file(name, ".lean")
            candidates = set()
            for root in (source_root, *additional_source_roots):
                source = (root / relative).resolve()
                if source.is_relative_to(root) and source.is_file():
                    candidates.add(source)
            if not candidates:
                raise ValueError(f"source repair requires {name} in the supplied source roots")
            if len(candidates) != 1:
                raise ValueError(f"source repair found multiple source providers for {name}")
            source, = candidates
            sources[name] = source


def copy_plan(modules):
    files = {}
    for module in modules:
        source = Path(module["object"]).absolute()
        relative = Path(module["relative"])
        if relative.is_absolute() or ".." in relative.parts:
            raise ValueError(f"invalid module path {relative}")
        prefix = source.parents[len(relative.parts) - 1]
        if prefix / relative != source:
            raise ValueError(f"{source} does not resolve as {relative}")
        candidates = {
            relative: True,
            relative.with_suffix(".olean.private"): module["moduleSystem"],
            relative.with_suffix(".olean.server"): module["moduleSystem"],
            relative.with_suffix(".ir"): False,
            relative.with_suffix(".ir.sig"): False,
        }
        for artifact, required in candidates.items():
            live = prefix / artifact
            identity = stamp(live)
            if required and identity is None:
                raise FileNotFoundError(f"missing compiled import part {live}")
            if artifact in files and files[artifact][0] != prefix:
                raise ValueError(f"conflicting import resolutions for {artifact}")
            files[artifact] = (prefix, identity)
        if files[relative.with_suffix(".ir.sig")][1] is not None:
            ir = relative.with_suffix(".ir")
            if files[ir][1] is None:
                raise FileNotFoundError(f"missing compiled import part {prefix / ir}")
    return files


def copy_artifacts(files, objects, *, link=False):
    mode = ["--link", "--dereference"] if link else ["--reflink=auto"]
    by_prefix = defaultdict(list)
    for relative, (prefix, identity) in files.items():
        if identity is not None:
            by_prefix[prefix].append(relative)
    for prefix, paths in sorted(by_prefix.items()):
        for start in range(0, len(paths), 256):
            batch = sorted(paths[start:start + 256])
            subprocess.run(
                ["cp", *mode, "--parents", "--", *batch, objects],
                cwd=prefix,
                check=True,
            )


def sealed_identity(status):
    # A new hard link changes ctime. The copied inode and content metadata
    # can still be checked against the sealed snapshot's receipt.
    return [status.st_dev, status.st_ino, status.st_size, status.st_mtime_ns]


def retained_imports(parent, files, device):
    root = parent.resolve(strict=True)
    objects = root / "objects"
    manifest = json.loads((root / "snapshot.json").read_text())
    retained = {}
    identities = {}
    sealed = manifest.get("sealed_artifacts", {})
    for entry in manifest["files"]:
        relative = Path(entry["path"])
        source = files.get(relative)
        copied = sealed.get(entry["path"])
        if source is None or source[1] is None or copied is None:
            continue
        if entry["identity"] != list(source[1]) and copied != list(source[1][:4]):
            continue
        old = objects / relative
        try:
            status = old.lstat()
        except FileNotFoundError:
            continue
        if (not stat.S_ISREG(status.st_mode) or status.st_mode & 0o222
                or status.st_dev != device or sealed_identity(status) != copied
                or not old.resolve().is_relative_to(objects)):
            continue
        retained[relative] = (objects, source[1])
        identities[relative] = copied
    return retained, identities


def capture(args, *, guard_source_copy=None):
    def save_input(source, destination):
        if guard_source_copy is None or destination.suffix != ".lean":
            shutil.copyfile(source, destination)
        else:
            data = source.read_bytes()
            with guard_source_copy(data):
                destination.write_bytes(data)

    if args.reference_imports and (args.seal_imports or args.reuse_imports is not None):
        raise ValueError("referenced imports cannot be combined with sealed import copies")
    defer_readers = getattr(args, "defer_file_reader_sources", False)
    if defer_readers and not (args.reference_sources and args.workspace_root):
        raise ValueError("deferred file readers require --reference-sources and --workspace-root")
    cwd = Path.cwd()
    sources = [file.resolve(strict=True) for file in args.sources]
    output = args.output.resolve()
    helper = Path(__file__).with_name("lean_import_graph.lean").resolve()
    prefix = Path(run_text([args.lean, "--print-prefix"])).resolve(strict=True)
    lean = prefix / "bin" / "lean"
    lean_identity = stamp(lean)
    lean_env = {**os.environ, "LEAN_SYSROOT": str(prefix)}
    overrides = {}
    for name, spelling in getattr(args, "object_override", []):
        if name in overrides:
            raise ValueError(f"duplicate compiled input for {name}")
        path = Path(spelling).resolve(strict=True)
        if path.suffix != ".olean" or not path.is_file():
            raise ValueError(f"expected an .olean input for {name}")
        overrides[name] = path
    source_root = args.source_root.resolve(strict=True) if args.source_root else cwd
    additional_roots = tuple(r.resolve(strict=True) for r in getattr(args, "additional_source_root", ()))
    source_roots = (source_root, *additional_roots)
    for root in source_roots:
        if not root.is_dir():
            raise ValueError(f"source root is not a directory: {root}")

    def owning_root(path):
        matching = [r for r in source_roots if path.is_relative_to(r)]
        if matching:
            return max(matching, key=lambda root: len(root.parts))
        if args.source_root or additional_roots:
            raise ValueError(f"source is outside the specified roots: {path}")
        return path.parent

    relative_sources = [path.relative_to(owning_root(path)) for path in sources]
    source_names = dict(zip(sources, names_for_files(relative_sources, lean, lean_env), strict=True))
    if len(set(source_names.values())) != len(sources):
        raise ValueError("the supplied sources contain duplicate Lean module names")
    source_only = set(args.from_source)
    if missing := source_only - set(source_names.values()):
        raise ValueError(f"missing source for --from-source: {', '.join(sorted(missing))}")
    modules = None
    if getattr(args, "repair_source_closure", False):
        if not args.source_root:
            raise ValueError("--repair-source-closure requires --source-root")
        named, modules = repair_source_inputs(lean, helper, {name: path for path, name in source_names.items()},
                                              source_root, lean_env, object_overrides=overrides,
                                              additional_source_roots=additional_roots)
        source_only = set(named)
        sources = list(named.values())
        source_names = {path: name for name, path in named.items()}
    workspace_root = args.workspace_root.resolve(strict=True) if args.workspace_root else None
    initial_inputs = {path: stamp(path) for path in sources}
    elaboration_inputs = {Path(os.path.abspath(path)) for path in args.elaboration_input}
    if elaboration_inputs and workspace_root is None:
        raise ValueError("--elaboration-input requires --workspace-root")
    if args.reference_sources and elaboration_inputs:
        raise ValueError("explicit elaboration inputs require copied sources")
    file_readers = set()
    if workspace_root is not None or args.reference_sources:
        for source in sources:
            text = source.read_text()
            if reads_elaboration_files(text):
                file_readers.add(source)
                elaboration_inputs.update(literal_elaboration_inputs(source, workspace_root, text=text))
    if args.reference_sources and file_readers and workspace_root is None:
        raise ValueError("referenced sources require --workspace-root to capture elaboration file inputs")
    if workspace_root is not None:
        elaboration_inputs.update(path.resolve(strict=True) for path in tuple(elaboration_inputs))
        for path in [*source_roots, *sources, *elaboration_inputs]:
            if not path.is_relative_to(workspace_root) or not path.resolve().is_relative_to(workspace_root):
                raise ValueError(f"input is outside the workspace root: {path}")
    elaboration_inputs = sorted(elaboration_inputs)
    for path in elaboration_inputs:
        if not path.is_file():
            raise FileNotFoundError(f"missing elaboration input: {path}")
    initial_inputs.update({path: stamp(path) for path in elaboration_inputs})
    input_links = {path: path.resolve(strict=True) for path in elaboration_inputs
                   if path.resolve(strict=True) != path}
    package_files = [
        path for name in ("lean-toolchain", "lakefile.lean", "lakefile.toml", "lake-manifest.json")
        if (path := cwd / name).is_file()
    ]
    package_digests = {
        path.relative_to(cwd).as_posix(): contents_digest(path) for path in package_files
    }
    if modules is None:
        modules = import_graph(lean, helper, sources, lean_env, source_only, object_overrides=overrides)
    selected = {row["name"]: Path(row["object"]) for row in modules}
    if unused := sorted(name for name, path in overrides.items() if selected.get(name) != path):
        raise ValueError(f"unused compiled inputs: {', '.join(unused)}")
    files = copy_plan(modules)
    output.mkdir(parents=True, exist_ok=False)
    objects = output / "objects"
    objects.mkdir()
    code = None
    if args.fresh_target:
        with (output / "lake-freshness.log").open("w") as log:
            code = subprocess.run(
                ["lake", "--no-build", "build", *args.fresh_target],
                stdout=log, stderr=subprocess.STDOUT, check=False,
            ).returncode
    retained, copied_identities = {}, {}
    if args.reuse_imports is not None:
        retained, copied_identities = retained_imports(args.reuse_imports, files, objects.stat().st_dev)
    fresh = files
    if retained:
        fresh = {relative: item for relative, item in files.items() if relative not in retained}
    if not args.reference_imports:
        copy_artifacts(fresh, objects)
        copy_artifacts(retained, objects, link=True)
    if args.seal_imports or args.reuse_imports is not None:
        for relative, (_, identity) in fresh.items():
            if identity is not None:
                artifact = objects / relative
                artifact.chmod(artifact.stat().st_mode & ~0o222)
                copied_identities[relative] = sealed_identity(artifact.stat())
    source_area = output / "sources"
    recorded_sources = []
    for index, path in enumerate(sources):
        root = owning_root(path)
        copied_root = (source_area / root.relative_to(workspace_root) if workspace_root is not None
                       else source_area / f"{index:03d}")
        saved = copied_root / path.relative_to(root)
        record = {
            "source": str(path), "copy": str(saved.relative_to(output)),
            "module": source_names[path],
            "root": str(copied_root.relative_to(output)),
        }
        deferred = defer_readers and path in file_readers and path not in elaboration_inputs
        if args.reference_sources and (path not in file_readers or deferred):
            record["reference"] = {"root": str(root), "identity": initial_inputs[path]}
            record["sha256"] = contents_digest(path)
            if deferred:
                record["deferred_copy"] = True
        else:
            saved.parent.mkdir(parents=True, exist_ok=True)
            save_input(path, saved)
            record["sha256"] = contents_digest(saved)
        recorded_sources.append(record)
    recorded_inputs = []
    for path in elaboration_inputs:
        if path in input_links:
            continue
        saved = source_area / path.relative_to(workspace_root)
        saved.parent.mkdir(parents=True, exist_ok=True)
        save_input(path, saved)
    for path, target in input_links.items():
        saved = source_area / path.relative_to(workspace_root)
        saved.parent.mkdir(parents=True, exist_ok=True)
        saved.symlink_to(os.path.relpath(source_area / target.relative_to(workspace_root), saved.parent))
    for path in elaboration_inputs:
        saved = source_area / path.relative_to(workspace_root)
        record = {
            "source": str(path), "copy": str(saved.relative_to(output)),
            "sha256": contents_digest(saved),
        }
        if path in input_links:
            record["link"] = os.readlink(saved)
        recorded_inputs.append(record)
    for relative, (directory, identity) in files.items():
        path = directory / relative
        observed = stamp(path)
        if observed == identity:
            continue
        # Linking from the sealed copy itself changes its ctime.
        resident = copied_identities.get(relative)
        if (relative in retained and observed is not None and identity is not None
                and resident == list(identity[:4]) == list(observed[:4])
                and not path.stat().st_mode & 0o222):
            continue
        raise RuntimeError(f"compiled import changed during capture: {path}")
    for path, target in input_links.items():
        if path.resolve(strict=True) != target:
            raise RuntimeError(f"elaboration input target changed during capture: {path}")
    for path in package_files:
        if contents_digest(path) != package_digests[path.relative_to(cwd).as_posix()]:
            raise RuntimeError(f"package configuration changed during capture: {path}")
    revalidated = import_graph(lean, helper, sources, lean_env, source_only, object_overrides=overrides)
    if revalidated != modules:
        raise RuntimeError("live import resolution changed during capture")

    frozen_env = lean_env if args.reference_imports else {**lean_env, "LEAN_PATH": str(objects)}
    frozen_sources = [Path(record["source"]) if "reference" in record else output / record["copy"]
                      for record in recorded_sources]
    if args.reference_imports and frozen_sources == sources:
        frozen = revalidated
    else:
        frozen = import_graph(lean, helper, frozen_sources, frozen_env, source_only,
                              object_overrides=overrides if args.reference_imports else None)
    if args.reference_imports:
        if frozen != modules or stamp(lean) != lean_identity:
            raise RuntimeError("referenced import resolution or Lean executable changed during capture")
    else:
        if len(frozen) != len(modules):
            raise RuntimeError("the frozen dependency closure has a different size")
        for recorded, actual in zip(modules, frozen, strict=True):
            if actual["object"] != str(objects / actual["relative"]):
                raise RuntimeError(f"compiled import resolved outside the snapshot: {actual['name']}")
            if {**actual, "object": recorded["object"]} != recorded:
                raise RuntimeError(f"compiled import header changed during capture: {actual['name']}")

    for path, identity in initial_inputs.items():
        if stamp(path) != identity:
            raise RuntimeError(f"input changed during capture: {path}")

    for relative, identity in copied_identities.items():
        status = (objects / relative).stat()
        if status.st_mode & 0o222 or sealed_identity(status) != identity:
            raise RuntimeError(f"sealed import changed during capture: {relative}")

    if getattr(args, "lake_inputs", False):
        for module in modules:
            path = Path(module["object"])
            _, expected = files[Path(module["relative"])]
            module["lakeTraceStatus"], module["lakeInputs"] = lake_inputs(path, expected)
    manifest = {
        "captured_at": datetime.now(timezone.utc).isoformat(),
        "lean": str(lean), "lean_sysroot": str(prefix),
        "lean_version": run_text([lean, "--version"], lean_env),
        "package_files": package_digests,
        "sources": recorded_sources,
        "modules": modules,
        "files": [{"path": str(path), "identity": identity}
                  for path, (_, identity) in sorted(files.items()) if identity is not None],
        "lake_freshness": {"targets": args.fresh_target, "exit_code": code},
    }
    if recorded_inputs:
        manifest["elaboration_inputs"] = recorded_inputs
    if source_only:
        manifest["source_only_modules"] = sorted(source_only)
    if copied_identities:
        manifest["sealed_artifacts"] = {str(path): identity for path, identity in sorted(copied_identities.items())}
    if args.reuse_imports is not None:
        manifest["retained_imports"] = len(retained)
    if args.reference_imports:
        manifest["reference_imports"] = {"lean_identity": lean_identity}
        manifest["files"] = [
            {"path": str(path), "root": str(directory), "identity": identity}
            for path, (directory, identity) in sorted(files.items())
        ]
    (output / "snapshot.json").write_text(json.dumps(manifest, indent=2) + "\n")
    parts = sum(record["identity"] is not None for record in manifest["files"])
    print(f"Captured {len(modules)} modules and {parts} artifact parts")
    if code is not None:
        print(f"Lake freshness check exit status {code}. See lake-freshness.log.")


def main(argv=None, *, guard_source_copy=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("output", type=Path, help="new snapshot directory")
    parser.add_argument("sources", type=Path, nargs="+", help="Lean inputs to recheck")
    parser.add_argument("--lean", default="lean", metavar="EXECUTABLE",
                        help="Lean executable used to discover the pinned capture toolchain")
    parser.add_argument("--source-root", type=Path,
                        help="common Lean module root for the input sources")
    parser.add_argument("--additional-source-root", type=Path, action="append", default=[],
                        help="additional Lean module root for a multi-package capture")
    parser.add_argument("--from-source", action="append", default=[], metavar="MODULE",
                        help="capture this supplied module without its compiled artifacts")
    parser.add_argument("--object-override", action="append", nargs=2, default=[], metavar=("MODULE", "OLEAN"),
                        help="select a compiled artifact for one module while keeping other imports in the workspace")
    parser.add_argument("--repair-source-closure", action="store_true",
                        help="check the supplied sources, missing imports and intermediates affected by "
                             "compiled replacements from the specified source roots")
    parser.add_argument("--workspace-root", type=Path,
                        help="preserve the directory layout relative to this root")
    parser.add_argument("--seal-imports", action="store_true",
                        help="make copied compiled imports read-only for shared rechecks")
    parser.add_argument("--reuse-imports", type=Path, metavar="SNAPSHOT",
                        help="link matching imports from a sealed snapshot and seal the remaining copies")
    parser.add_argument("--lake-inputs", action="store_true",
                        help="include Lake trace inputs linked to the recorded artifacts")
    parser.add_argument("--reference-imports", action="store_true",
                        help="record the current compiled imports without creating copies")
    parser.add_argument("--reference-sources", action="store_true",
                        help="reference sources that can be checked without copying elaboration inputs")
    parser.add_argument("--defer-file-reader-sources", action="store_true",
                        help="defer each referenced reader's source copy until its check")
    parser.add_argument("--elaboration-input", type=Path, action="append", default=[],
                        help="file read by the source during elaboration, such as include_str")
    parser.add_argument("--fresh-target", action="append", default=[],
                        help="Lake target to check with --no-build during capture")
    try:
        capture(parser.parse_args(argv), guard_source_copy=guard_source_copy)
    except subprocess.CalledProcessError as error:
        print(f"snapshot capture failed: {Path(error.cmd[0]).name} exited with status {error.returncode}",
              file=sys.stderr)
        return 1
    except (OSError, ValueError, RuntimeError) as error:
        print(f"snapshot capture failed: {error}", file=sys.stderr)
        return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
