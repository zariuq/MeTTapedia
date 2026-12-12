#!/usr/bin/env python3
"""Capture or verify a checked direct-import catalogue from the pinned Lake workspace."""

import argparse
from functools import partial
from hashlib import file_digest, sha256
import json
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_module_paths import module_file
from lean_lake_trace import stamp
from plan_lean_source_coverage import header_batches


TOOLS = Path(__file__).resolve().parent
PACKAGE = TOOLS.parent / "lean/mettapedia"
PARTS = (".olean", ".olean.server", ".olean.private", ".ir.sig", ".ir")


def lake(*args, capture=True, executable="lake"):
    try:
        return subprocess.run([executable, *map(str, args)], cwd=PACKAGE, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout
    except subprocess.CalledProcessError as error:
        # Lean can report failures on stdout, which is otherwise hidden when
        # this command is capturing JSON or a checker result.
        if error.stdout:
            print(error.stdout.rstrip(), file=sys.stderr)
        raise


def run_tool(name, *args, invoke_lake=lake):
    return invoke_lake("env", "lean", "--run", TOOLS / name, *args)


def root_files(names, *, invoke_lake=lake):
    """Resolve each source and compiled artifact using Lake's workspace selection."""
    targets = [f"+{name}:{facet}" for name in names for facet in ("lean", "olean")]
    paths = []
    for batch in header_batches(targets):
        output = invoke_lake("--no-build", "-J", "query", *batch)
        lines = output.splitlines()
        if len(lines) != len(batch):
            raise ValueError("Lake returned an incomplete module selection")
        paths.extend((PACKAGE / json.loads(line)).resolve(strict=True) for line in lines)
    return dict(zip(names, zip(paths[::2], paths[1::2], strict=True), strict=True))


def parse_headers(paths, *, invoke_lake=lake):
    headers = []
    for batch in header_batches(paths):
        rows = json.loads(invoke_lake("env", "lean", "--deps-json", *batch))["imports"]
        if len(rows) != len(batch) or any(row["errors"] for row in rows):
            raise ValueError("Lean could not parse each source header")
        headers.extend(rows)
    return headers


def capture(names, *, source_hashes=None, invoke_lake=lake, validate=None, visibility_scope=None):
    if not names or len(set(names)) != len(names):
        raise ValueError("expected distinct workspace module names")
    if source_hashes is not None and set(names) != source_hashes.keys():
        raise ValueError("the installation receipt has a different root set")
    for name in names:
        module_file(name, ".lean")
    roots = root_files(names, invoke_lake=invoke_lake)
    paths = [roots[name][0] for name in names]
    before = [stamp(p) for p in paths]
    if source_hashes is not None:
        for name, path in zip(names, paths, strict=True):
            with path.open("rb") as stream:
                digest = file_digest(stream, "sha256").hexdigest()
            if digest != source_hashes[name]:
                raise ValueError(f"{name}: current source differs from the installation receipt")
    headers = parse_headers(paths, invoke_lake=invoke_lake)
    with TemporaryDirectory() as directory:
        path = Path(directory) / "request.json"
        path.write_text(json.dumps(dict(searchPath=invoke_lake("env", "printenv", "LEAN_PATH").strip(),
                                        sourceOnly=[], sources=[], roots=names)))
        graph = {r["name"]: r for r in json.loads(
            run_tool("lean_import_graph.lean", "--request", path, invoke_lake=invoke_lake))}
        for name, row in zip(names, headers, strict=True):
            if Path(graph[name]["object"]).resolve(strict=True) != roots[name][1]:
                raise ValueError(f"{name}: import graph differs from Lake's selected provider")
            edges = [dict(edge, order=i) for i, edge in enumerate(row["result"]["imports"])]
            if edges != graph[name]["importEdges"] or row["result"]["isModule"] != graph[name]["moduleSystem"]:
                raise ValueError(f"{name}: source and compiled import occurrences differ")
        packet, identities = catalogue_from_graph(names, graph, path, invoke_lake=invoke_lake)
        if visibility_scope is not None:
            if visibility_scope not in {"joint", "per-root"}:
                raise ValueError(f"unknown visibility scope: {visibility_scope}")
            packet["visibilityScope"] = visibility_scope
        if validate is not None:
            validate(packet)
        # A dependency source can change while its compiled parts still have
        # their old identities. Check the full closure after packet validation,
        # which can outlast an independent build.
        if (roots != root_files(names, invoke_lake=invoke_lake) or before != [stamp(p) for p in paths]
                or any(stamp(p) != old for p, old in identities.items())):
            raise ValueError("the source or artifact set changed during capture")
    return packet


def catalogue_from_graph(names, graph, request, *, invoke_lake=lake):
    """Read commitments and public declarations from a resolved compiled graph."""
    providers = sorted(set(names).union(*(graph[n]["imports"] for n in names)))
    needed = set(providers).union(*(graph[n]["imports"] for n in providers))
    digests = {}
    identities = {}
    for n in sorted(needed):
        obj = Path(graph[n]["object"])
        bundle = []
        for part in PARTS:
            artifact = obj.with_suffix(part)
            identity = stamp(artifact)
            identities[artifact] = identity
            if identity is not None:
                with artifact.open("rb") as stream:
                    h = sha256()
                    for block in iter(lambda: stream.read(1024 * 1024), b""):
                        h.update(block)
                bundle.append([part, h.hexdigest()])
        if not bundle or bundle[0][0] != ".olean":
            raise ValueError(f"{n}: missing public artifact")
        digests[n] = sha256(json.dumps(bundle, separators=(",", ":")).encode()).digest()
    specs = []
    for n in providers:
        obj = Path(graph[n]["object"])
        spec = {"name": n, "olean": str(obj)}
        if graph[n]["moduleSystem"]:
            for k, part in (("oleanServer", ".olean.server"), ("oleanPrivate", ".olean.private")):
                if identities[obj.with_suffix(part)] is None:
                    raise ValueError(f"{n}: missing {part}")
                spec[k] = str(obj.with_suffix(part))
        specs.append(spec)
    request.write_text(json.dumps({"modules": specs, "checkAxioms": False}))
    output = request.with_name("rows.jsonl")
    run_tool("extract_lean_index.lean", "--request", request, "--output", output, invoke_lake=invoke_lake)
    specs_by_name = {spec["name"]: spec for spec in specs}
    first = {}
    copies = {}
    result = {}
    with output.open() as stream:
        for line in stream:
            row = json.loads(line)
            n = row["name"]
            if n not in specs_by_name or n in result:
                raise ValueError(f"{n}: unexpected or repeated extractor provider")
            if (row["importEdges"] != graph[n]["importEdges"]
                    or row["moduleSystem"] != graph[n]["moduleSystem"]):
                raise ValueError(f"{n}: extractor and import graph differ")
            imports = [dict(provider=e["module"], digest=list(digests[e["module"]]), order=e["order"],
                            isMeta=e["isMeta"], isExported=e["isExported"], importAll=e["importAll"])
                       for e in row["importEdges"]]
            decls = []
            for d in row["decls"]:
                if not d["inPublicOlean"] or d["isPrivate"]:
                    continue
                name = d["name"]
                export = dict(name=name, kind=d["declKind"], signature=d["typeSummary"],
                              visibility=d["visibility"], isMeta=d["isMeta"], isExposed=d["isExposed"])
                decls.append(export)
                occurrence = (n, d["kernelKind"], d["isSorry"], export)
                if name in copies:
                    copies[name].append(occurrence)
                elif name in first:
                    copies[name] = [first.pop(name), occurrence]
                else:
                    first[name] = occurrence
            result[n] = dict(name=n, digest=list(digests[n]), moduleSystem=row["moduleSystem"],
                             imports=imports, declarations=decls)
    if result.keys() != specs_by_name.keys():
        raise ValueError("extractor did not return every requested provider")
    first.clear()
    packet = {"roots": names, "providers": [result[n] for n in providers]}
    shared = [
        {"name": name, "providers": [specs_by_name[provider] for provider, *_ in sorted(group, key=lambda x: x[0])]}
        for name, group in sorted(copies.items()) if len(group) > 1
        and all(kind == "theorem" and not sorry and export == group[0][3]
                for _, kind, sorry, export in group)
    ]
    if shared:
        share_request = request.with_name("shared-theorems.json")
        share_request.write_text(json.dumps(shared))
        checked = json.loads(run_tool("extract_lean_index.lean", "--shared-theorems", share_request,
                                     invoke_lake=invoke_lake))
        if checked != [group["name"] for group in shared]:
            raise ValueError("the checked shared theorem inventory differs from the request")
        packet["sharedTheorems"] = checked
    return packet, identities


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="action", required=True)
    save = sub.add_parser("capture")
    save.add_argument("packet", type=Path)
    save.add_argument("modules", nargs="*")
    save.add_argument("--modules-file", type=Path, help="read one root module per line")
    save.add_argument("--visibility-scope", choices=("joint", "per-root"),
                      help="check one joint view (default) or each root's public view separately")
    verify = sub.add_parser("check")
    verify.add_argument("packet", type=Path)
    for action in (save, verify):
        action.add_argument("--installed-receipt", type=Path, help="check the installed root names and source hashes")
        action.add_argument("--lake-command", type=Path, help="Lake launcher for the selected package profile")
    owner = sub.add_parser("owner", help="read the artifact ownership of a declaration in a recorded packet")
    owner.add_argument("packet", type=Path)
    owner.add_argument("declaration")
    owner.add_argument("--root", help="restrict lookup to one recorded root and its direct public imports")
    paths = sub.add_parser("check-paths", help="check ordinary public paths against a recorded packet")
    paths.add_argument("packet", type=Path)
    paths.add_argument("witnesses", type=Path)
    paths.add_argument("--lake-command", type=Path, help="Lake launcher for the selected package profile")
    args = parser.parse_args()
    launcher = getattr(args, "lake_command", None)
    invoke_lake = partial(lake, executable=launcher.resolve(strict=True)) if launcher is not None else lake
    receipt = getattr(args, "installed_receipt", None)
    installed = json.loads(receipt.read_bytes()) if receipt is not None else {}
    source_hashes = installed["source_hashes"] if receipt is not None else None
    recorded_scope = installed.get("visibility_scope")
    if args.action == "capture":
        if args.modules_file is not None and args.modules:
            parser.error("use either positional module names or --modules-file")
        if args.modules_file is not None:
            names = [name for name in args.modules_file.read_text().splitlines() if name]
        else:
            names = args.modules or list(source_hashes or {})
        if not names:
            parser.error("provide module names, --modules-file, or a nonempty installation receipt")
        if recorded_scope is not None and (args.visibility_scope or "joint") != recorded_scope:
            raise SystemExit("requested visibility scope differs from the installation receipt")
        with TemporaryDirectory(dir=args.packet.resolve().parent) as directory:
            candidate = Path(directory) / "manifest.json"
            message = ""

            def validate(packet):
                nonlocal message
                with candidate.open("w") as stream:
                    json.dump(packet, stream, ensure_ascii=False, indent=2)
                    stream.write("\n")
                output = run_tool("check_lean_module_manifest.lean", candidate, invoke_lake=invoke_lake)
                message = output.strip()

            capture(names, source_hashes=source_hashes, invoke_lake=invoke_lake, validate=validate,
                    visibility_scope=args.visibility_scope)
            candidate.replace(args.packet)
            print(message)
    elif args.action == "check":
        packet = json.loads(args.packet.read_text())
        if recorded_scope is not None and (packet.get("visibilityScope") or "joint") != recorded_scope:
            raise SystemExit("catalogue visibility scope differs from the installation receipt")
        print(run_tool("check_lean_module_manifest.lean", args.packet.resolve(),
                       invoke_lake=invoke_lake).strip())
        observed = capture(packet["roots"], source_hashes=source_hashes, invoke_lake=invoke_lake,
                           visibility_scope=packet.get("visibilityScope"))
        historical = {p["name"] for p in packet["providers"] if "moduleSystem" not in p}
        for provider in observed["providers"]:
            if provider["name"] in historical:
                provider.pop("moduleSystem")
        if observed != packet:
            raise SystemExit("the recorded catalogue differs from the checked artifacts")
        print("Source headers, artifact commitments, and public declaration metadata agree.")
    elif args.action == "check-paths":
        print(run_tool("check_lean_module_manifest.lean", "--check-ordinary-paths",
                       args.witnesses.resolve(), args.packet.resolve(), invoke_lake=invoke_lake).strip())
    else:
        scope = ("--owner-in-view", args.root) if args.root is not None else ("--owner",)
        print(run_tool("check_lean_module_manifest.lean", *scope, args.declaration, args.packet.resolve()).strip())


if __name__ == "__main__":
    main()
