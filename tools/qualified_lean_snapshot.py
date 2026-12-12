#!/usr/bin/env python3
"""Publish a compact declaration-index baseline from fresh Lake targets."""

import argparse
from collections import deque
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import NamedTemporaryFile

from lean_lake_trace import stamp
from lean_module_paths import module_file


def fresh(package, targets, namespace):
    prefixes = [namespace] if isinstance(namespace, str) else list(namespace)
    pattern = re.compile(r"^\S+ \[\d+/\d+\] (?:Replayed|Built) ("
                         + "(?:" + "|".join(map(re.escape, prefixes)) + r")(?:\.(?:«[^»\n]*»|[^.«» :\n]+))*)(?:\s|$)")
    names = set()
    log_hash = sha256()
    errors = deque(maxlen=10)
    with subprocess.Popen(["lake", "--verbose", "--no-build", "build", *targets], cwd=package,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT) as proc:
        for record in proc.stdout:
            log_hash.update(record)
            line = record.decode(errors="replace").rstrip()
            hit = pattern.match(line)
            if hit:
                names.add(hit[1])
            if line.startswith(("error:", "✖", "- ")):
                errors.append(line)
    if proc.returncode:
        raise ValueError("Lake freshness check failed\n" + "\n".join(errors))
    if not names:
        raise ValueError(f"no checked modules found under {namespace}")
    return names, log_hash.hexdigest()


def capture(package, targets, namespace, dependencies=None):
    package = package.resolve()
    roots = {namespace: package}
    for prefix, root in (dependencies or {}).items():
        if (not prefix or any(not part or "/" in part or "\\" in part for part in prefix.split("."))
                or prefix in roots):
            raise ValueError(f"ambiguous or invalid dependency namespace: {prefix}")
        roots[prefix] = (package / root).resolve()
    config = [package / "lean-toolchain", package / "lake-manifest.json"]
    pins = [p.read_bytes() for p in config]
    compiler = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=package, text=True).strip()
    rev = ["git", "rev-parse", "HEAD"]
    head = subprocess.check_output(rev, cwd=package, text=True).strip()
    names, _ = fresh(package, targets, roots)
    groups = {prefix: [] for prefix in roots}
    watched = {}
    for name in sorted(names):
        prefix = max((n for n in roots if name == n or name.startswith(n + ".")), key=len)
        relative = module_file(name, ".olean")
        src = roots[prefix] / relative.with_suffix(".lean")
        obj = roots[prefix] / ".lake/build/lib/lean" / relative
        trace, marker = obj.with_suffix(".trace"), obj.with_suffix(".olean.hash")
        files = [src, obj, trace, marker]
        identities = [stamp(p) for p in files]
        if None in identities:
            raise ValueError(f"{name}: missing source, artifact or trace")
        observed = json.loads(trace.read_bytes())
        artifact_hash = marker.read_text().strip()
        outputs = observed["outputs"]
        if outputs["o"][0] != artifact_hash + ".olean":
            raise ValueError(f"{name}: artifact and trace disagree")
        source_hash = sha256(src.read_bytes()).hexdigest()
        facets = {}
        for label in [*outputs["o"][1:], *(outputs[k] for k in ("rs", "r") if k in outputs)]:
            digest, suffix = label.split(".", 1)
            part = obj.with_suffix("." + suffix)
            sidecar = part.with_name(part.name + ".hash")
            identity, recorded = stamp(part), stamp(sidecar)
            if identity is None or recorded is None or sidecar.read_text().strip() != digest:
                raise ValueError(f"{name}: artifact facet {suffix} disagrees with trace")
            watched[part] = identity
            watched[sidecar] = recorded
            facets[suffix] = [digest, identity]
        watched.update(zip(files, identities, strict=True))
        groups[prefix].append([name, source_hash, artifact_hash, observed["depHash"], identities, facets])
    if not groups[namespace]:
        raise ValueError(f"no checked modules found under {namespace}")
    dependencies_checked = []
    for prefix, rows in groups.items():
        if prefix == namespace:
            continue
        # A separate checkout can have an identically named compiled module.
        # Ask the qualifying workspace which physical artifact its target selects.
        for start in range(0, len(rows), 128):
            batch = rows[start:start+128]
            query = subprocess.run(["lake", "--no-build", "-J", "query", *["+" + r[0] + ":olean" for r in batch]],
                                   cwd=package, text=True, capture_output=True)
            if query.returncode:
                raise ValueError(f"{prefix}: Lake provider check failed\n" + "\n".join(query.stderr.splitlines()[-8:]))
            for row, line in zip(batch, query.stdout.splitlines(), strict=True):
                actual = (package / json.loads(line)).resolve()
                expected = roots[prefix]/".lake/build/lib/lean"/module_file(row[0], ".olean")
                if actual != expected.resolve():
                    raise ValueError(f"{row[0]}: dependency directory differs from Lake's selected provider")
        dependencies_checked.append(dict(namespace=prefix, package_root=os.path.relpath(roots[prefix], package),
                                         modules=rows))
    final_names, log_hash = fresh(package, targets, roots)
    if final_names != names or any(stamp(p) != old for p, old in watched.items()):
        raise ValueError("a checked input or the build closure changed during capture")
    if pins != [p.read_bytes() for p in config] or head != subprocess.check_output(rev, cwd=package, text=True).strip():
        raise ValueError("the toolchain, package manifest or checkout revision changed")
    result = dict(schema=1, head=head, targets=targets, toolchain=pins[0].decode().strip(), lean_version=compiler,
                lake_manifest_sha256=sha256(pins[1]).hexdigest(), freshness_sha256=log_hash,
                fields=["module", "source_sha256", "olean_lake_hash", "depHash",
                        "file_identities_source_olean_trace_hash", "artifact_facets"],
                modules=groups[namespace])
    if dependencies_checked:
        result["dependencies"] = dependencies_checked
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--package", type=Path, default=Path(__file__).resolve().parents[1] / "lean/mettapedia")
    parser.add_argument("--namespace", default="Mettapedia")
    parser.add_argument("--dependency", action="append", default=[], metavar="NAMESPACE=PACKAGE_DIR",
                        help="also capture reached artifacts from this dependency of the Lake workspace")
    parser.add_argument("--target-file", type=Path, help="one Lake target per line")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("targets", nargs="*")
    args = parser.parse_args()
    targets = list(args.targets)
    if args.target_file:
        targets.extend(s.strip() for s in args.target_file.read_text().splitlines() if s.strip())
    if not targets:
        parser.error("supply at least one Lake target")
    dependencies = {}
    for specification in args.dependency:
        prefix, sep, directory = specification.partition("=")
        if not sep or not prefix or not directory or prefix in dependencies:
            parser.error("expected a distinct NAMESPACE=PACKAGE_DIR for each dependency")
        dependencies[prefix] = Path(directory)
    data = capture(args.package, list(dict.fromkeys(targets)), args.namespace, dependencies)
    raw = json.dumps(data, ensure_ascii=False, separators=(",", ":")).encode()
    with NamedTemporaryFile(dir=args.output.resolve().parent, delete=False) as out:
        path = Path(out.name)
        try:
            out.write(raw)
            out.flush()
            path.replace(args.output)
        finally:
            path.unlink(missing_ok=True)
    extra = sum(len(g["modules"]) for g in data.get("dependencies", []))
    count = f"{len(data['modules'])} fresh modules"
    if extra:
        count += f" and {extra} reached dependency modules"
    print(f"{count}, snapshot {sha256(raw).hexdigest()}")


if __name__ == "__main__":
    main()
