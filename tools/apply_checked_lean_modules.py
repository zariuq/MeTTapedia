#!/usr/bin/env python3
"""Validate a selected module wave and optionally apply its checked byte changes."""

import argparse
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory, TemporaryFile
from lean_lake_trace import recorded_dependency_hash
from lean_module_paths import module_file, module_package


TOOLS = Path(__file__).resolve().parent


def git_blob_hashes(objects, root, env):
    """Hash Git blob contents with one process and at most one body in memory."""
    identifiers = sorted(set(objects))
    if not identifiers:
        return {}
    hashes = {}
    with TemporaryFile() as requests:
        requests.write(b"".join(identifier + b"\n" for identifier in identifiers))
        requests.seek(0)
        with subprocess.Popen(["git", "cat-file", "--batch"], cwd=root, env=env,
                              stdin=requests, stdout=subprocess.PIPE) as git:
            for identifier in identifiers:
                header = git.stdout.readline().split()
                if len(header) != 3 or header[:2] != [identifier, b"blob"]:
                    raise ValueError(f"{identifier.decode()}: expected a Git blob")
                size = int(header[2])
                data = git.stdout.read(size)
                if len(data) != size or git.stdout.read(1) != b"\n":
                    raise ValueError(f"{identifier.decode()}: truncated Git blob")
                hashes[identifier] = sha256(data).hexdigest()
            if git.stdout.read(1) or git.wait():
                raise ValueError("unexpected Git blob output")
    return hashes


def baseline_change(marker, expected, dep_hash):
    try:
        current = marker.read_text().strip()
    except FileNotFoundError:
        current = None
    if current != expected:
        return "baseline artifact changed after preflight"
    if dep_hash is not None:
        trace = marker.with_suffix("").with_suffix(".trace")
        try:
            inputs = recorded_dependency_hash(trace, expected)
        except (FileNotFoundError, ValueError):
            inputs = None
        if inputs != dep_hash:
            return "build inputs changed after preflight"
    return None


def install_groups(rows):
    groups = {name: frozenset(row["install_together"]) for name, row in rows.items()
              if "install_together" in row}
    for name, members in groups.items():
        if name not in members or len(members) < 2:
            raise ValueError(f"{name}: invalid joint installation group")
        for member in members & rows.keys():
            if groups.get(member) != members:
                raise ValueError(f"{name}: inconsistent joint installation group for {member}")
    return groups


def displaced_proposals(package, rows):
    """Find changed preimages and the proposed consumers that used them.

    The caller supplies one package's checked rows for a new wave. Application
    still validates every selected patch against the live files.
    """
    package = package.resolve()
    providers = {name: row.get("proposed_providers", {}) for name, row in rows.items()}
    groups = install_groups(rows)
    displaced = {}
    for name in TopologicalSorter(providers).static_order():
        if name not in rows:
            continue
        row = rows[name]
        missing = [p for p, digest in providers[name].items()
                   if p not in rows or p in displaced or rows[p]["candidate_sha256"] != digest]
        if missing:
            displaced[name] = {"reason": "checked provider unavailable", "providers": sorted(missing)}
            continue
        relative = module_file(name, ".lean")
        source = package / relative
        actual = sha256(source.read_bytes()).hexdigest() if source.is_file() else None
        if source.resolve() != source or (actual is None and source.exists()) or actual != row["source_sha256"]:
            displaced[name] = {"reason": "source changed after preflight"}
            continue
        marker = package / ".lake/build/lib/lean" / relative.with_suffix(".olean.hash")
        problem = baseline_change(marker, row["olean_lake_hash"], row.get("lake_dep_hash"))
        if problem:
            displaced[name] = {"reason": problem}
    if groups:
        for name, members in groups.items():
            if missing := members - rows.keys():
                displaced.setdefault(name, {"reason": "joint installation incomplete", "members": sorted(missing)})
        consumers = {}
        for name, inputs in providers.items():
            for provider in inputs:
                consumers.setdefault(provider, set()).add(name)
        pending = list(displaced)
        while pending:
            removed = pending.pop()
            for member in sorted(groups.get(removed, ())):
                if member not in displaced:
                    displaced[member] = {"reason": "joint installation incomplete", "members": [removed]}
                    pending.append(member)
            for consumer in sorted(consumers.get(removed, ())):
                if consumer not in displaced:
                    displaced[consumer] = {"reason": "checked provider unavailable", "providers": [removed]}
                    pending.append(consumer)
    return displaced


def apply_wave(package, reports, names, write=False, allow_fewer_axioms=False, package_roots=None,
               *, require_applied=(), allow_source_only=False):
    if not names or len(set(names)) != len(names):
        raise ValueError("select a nonempty list of distinct modules")
    package = package.resolve()
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=package, text=True).strip())
    routes = {}
    for prefix, directory in (package_roots or {}).items():
        if not prefix or any(not part or "/" in part or "\\" in part for part in prefix.split(".")):
            raise ValueError(f"invalid package namespace {prefix!r}")
        directory = Path(directory).resolve()
        owner = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=directory, text=True).strip()
        if Path(owner) != root:
            raise ValueError(f"{prefix}: package belongs to another Git repository")
        routes[prefix] = directory
    requested = set(names)
    require_applied = set(require_applied)
    if not require_applied <= requested:
        raise ValueError("an installed-only provider is outside the selected wave")
    selected = {}
    for directory in reports:
        for line in (directory / "results.jsonl").read_bytes().splitlines():
            row = json.loads(line)
            name = row["module"]
            if name in requested:
                if name in selected:
                    raise ValueError(f"{name}: a later report follows an accepted proposal")
                if row["status"] in {"api_checked", "new_module_checked"} or (
                        allow_fewer_axioms and row["status"] == "axioms_reduced" and row.get("removed_axioms")) or (
                        allow_source_only and row["status"] == "source_module_checked"):
                    selected[name] = directory, row
    missing = requested - selected.keys()
    if missing:
        raise ValueError("no checked proposal for " + ", ".join(sorted(missing)))
    for name, members in install_groups({n: row for n, (_, row) in selected.items()}).items():
        if missing := members - selected.keys():
            raise ValueError(f"{name}: also select joint installation members {', '.join(sorted(missing))}")
    for name, (_, row) in selected.items():
        for provider, digest in row.get("proposed_providers", {}).items():
            if provider not in selected or selected[provider][1]["candidate_sha256"] != digest:
                raise ValueError(f"{name}: select the checked proposal for provider {provider}")

    files = {}
    patches = bytearray()
    pending = bytearray()
    applied = bytearray()
    markers = {}
    for name in names:
        rel = module_file(name, ".lean")
        directory = module_package(name, package, routes)
        source = directory / rel
        report, row = selected[name]
        added = row["status"] == "new_module_checked"
        source_only = row["status"] == "source_module_checked"
        if added != (row["source_sha256"] is None) or (added and row["olean_lake_hash"] is not None):
            raise ValueError(f"{name}: inconsistent preimage for a new module")
        if source_only and (row["olean_lake_hash"] is not None or not row.get("checked_artifacts")):
            raise ValueError(f"{name}: inconsistent receipt for a source-only module")
        if source.resolve() != source or (source.exists() and not source.is_file()):
            raise ValueError(f"{name}: expected a regular source file")
        actual = sha256(source.read_bytes()).hexdigest() if source.is_file() else None
        if name in require_applied and actual != row["candidate_sha256"]:
            raise ValueError(f"{name}: prerequisite proposal is not installed")
        if actual not in (row["source_sha256"], row["candidate_sha256"]):
            raise ValueError(f"{name}: source changed after preflight")
        marker = directory / ".lake/build/lib/lean" / rel.with_suffix(".olean.hash")
        data = (report / (name + ".diff")).read_bytes()
        if sha256(data).hexdigest() != row["patch_sha256"]:
            raise ValueError(f"{name}: patch digest differs from its receipt")
        files[source.relative_to(root).as_posix()] = row
        patches.extend(data)
        if actual == row["candidate_sha256"]:
            applied.extend(data)
        else:
            markers[marker] = (row["olean_lake_hash"], row.get("lake_dep_hash"), source_only)
            pending.extend(data)

    def check_markers():
        for marker, (expected, dep_hash, source_only) in markers.items():
            if source_only and marker.with_suffix("").exists():
                raise ValueError(f"{marker.name}: baseline artifact appeared after preflight")
            problem = baseline_change(marker, expected, dep_hash)
            if problem:
                raise ValueError(f"{marker.name}: {problem}")

    check_markers()
    with TemporaryDirectory() as work:
        tmp = Path(work)
        index = tmp / "index"
        objects = tmp / "objects"
        (objects / "info").mkdir(parents=True)
        store = subprocess.check_output(["git", "rev-parse", "--path-format=absolute", "--git-path", "objects"],
                                        cwd=root)
        (objects / "info/alternates").write_bytes(store)
        env = dict(os.environ, GIT_INDEX_FILE=str(index), GIT_OBJECT_DIRECTORY=str(objects))

        def git(*args, data=None):
            return subprocess.check_output(["git", "-c", f"core.hooksPath={tmp}", "-c", "core.fsmonitor=false",
                                            *args], input=data, cwd=root, env=env)

        # Git uses its own object format. Check the bytes separately against the
        # Lean preflight's SHA-256 receipts, on both sides of the complete patch.
        git("read-tree", "--empty")
        paths = [path for path in files if (root / path).exists()]
        if paths:
            git("--literal-pathspecs", "add", "--force", "--", *paths)

        def check_images(field):
            entries = git("ls-files", "--stage", "-z").split(b"\0")[:-1]
            expected = {path for path, row in files.items() if row[field] is not None}
            if len(entries) != len(expected):
                raise ValueError("patch changes the selected file set")
            images = {}
            modes = {}
            for entry in entries:
                attrs, path = entry.split(b"\t", 1)
                mode, blob, stage = attrs.split()
                name = os.fsdecode(path)
                if name not in expected or stage != b"0" or mode not in (b"100644", b"100755"):
                    raise ValueError("unexpected path or file type in module patch")
                images[name] = blob
                modes[path] = mode
            hashes = git_blob_hashes(images.values(), root, env)
            for name, blob in images.items():
                if hashes[blob] != files[name][field]:
                    raise ValueError(f"{name}: {field} differs from its receipt")
            return modes

        original_index = tmp / "before"
        shutil.copyfile(index, original_index)
        if applied:
            git("apply", "--cached", "--reverse", "--", "-", data=applied)
        modes = check_images("source_sha256")
        git("apply", "--cached", "--", "-", data=patches)
        expected_modes = {os.fsencode(path): b"100644" for path, row in files.items()
                          if row["source_sha256"] is None}
        if check_images("candidate_sha256") != (modes | expected_modes):
            raise ValueError("module patch changes file permissions")
        if write:
            original_index.replace(index)
            check_markers()
            # --index checks the complete original file against our private
            # index, including edits outside the context of a diff hunk.
            if pending:
                git("apply", "--index", "--", "-", data=pending)
            for path, row in files.items():
                if sha256((root / path).read_bytes()).hexdigest() != row["candidate_sha256"]:
                    raise ValueError(f"{path}: working file changed during application")
    result = {"status": "applied" if write else "validated", "modules": names, "pending_at_start": len(markers),
              "patch_sha256": sha256(patches).hexdigest()}
    reductions = {name: row["removed_axioms"] for name, (_, row) in selected.items()
                  if row["status"] == "axioms_reduced"}
    if reductions:
        result["removed_axioms"] = reductions
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=TOOLS.parent / "lean/mettapedia")
    parser.add_argument("--package-root", action="append", default=[], metavar="NAMESPACE=DIR",
                        help="route this namespace to another Lean package in the same Git checkout")
    parser.add_argument("--report", type=Path, action="append", required=True)
    parser.add_argument("--names", type=Path, required=True)
    parser.add_argument("--apply", action="store_true", help="apply the validated patch to the working tree")
    parser.add_argument("--allow-fewer-axioms", action="store_true", help="include proposals with recorded axiom reductions")
    args = parser.parse_args()
    routes = {}
    for value in args.package_root:
        prefix, sep, directory = value.partition("=")
        if not sep or not directory or prefix in routes:
            parser.error("expected a distinct NAMESPACE=DIR for each package root")
        routes[prefix] = Path(directory)
    try:
        result = apply_wave(args.package, args.report, args.names.read_text().splitlines(), args.apply,
                            args.allow_fewer_axioms, routes)
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as err:
        parser.exit(1, f"module wave refused: {err}\n")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
