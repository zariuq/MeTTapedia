#!/usr/bin/env python3
"""Replay an ordered path in a supplied modular Lean header graph using the authored coGSLT rules."""

import argparse
from contextlib import closing
from hashlib import sha256
import json
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory

from lean_import_impact import ordered_import_headers
from lean_index import connect_db, indexed_import_header, load_active_snapshot


def resolve_path(header_for, root, positions):
    names, edges = [root], []

    def modular_edges(name):
        row = header_for(name)
        if row is None or row.get("moduleSystem") is not True:
            raise ValueError(f"expected a recorded modular header for {name}")
        return row["importEdges"]

    header = modular_edges(root)
    for position in positions:
        if not 0 <= position < len(header):
            raise ValueError(f"{names[-1]} has no import at position {position}")
        edge = header[position]
        edges.append(edge)
        names.append(edge["module"])
        header = modular_edges(names[-1])
    return names, edges


def replay(cetta, edges, work):
    gslt = Path(__file__).resolve().parents[1] / "metta/gslt"
    cons = []
    for edge in edges:
        bits = ["(bool.t)" if edge[field] else "(bool.f)" for field in ("isExported", "importAll", "isMeta")]
        cons.append("(path.cons " + " ".join(bits) + " ")
    term = "".join(cons) + "(path.nil)" + ")" * len(edges)
    library = json.dumps(str(gslt / "tools/replay_lean_import_path.metta"))
    digests = {}
    with TemporaryDirectory(prefix="lean-import-path-") as tmp:
        root = Path(tmp)
        directory = json.dumps(str(root))
        for name in ("KernelPrim.module", "LeanModuleScope.module", "LeanModulePhase.module", "LeanImportPath.module"):
            contents = (gslt / "module" / name).read_bytes()
            (root / name).write_bytes(contents)
            digests[name] = sha256(contents).hexdigest()
        driver = root / "check.metta"
        driver.write_text(f"!(import! &self {library})\n"
                          f"!(println! (LeanImportPath (lean-import:replay {directory} {term} {len(edges)} {work})))\n")
        result = subprocess.run([cetta, "--no-results", "--lang", "petta", "--profile", "extended", driver],
                                capture_output=True, text=True)
        if result.returncode:
            raise ValueError(f"CeTTa exited with status {result.returncode}: {result.stderr.strip()[:500]}")
    view = re.fullmatch(r"\(LeanImportPath \(path\.view (?:\(scope\.absent\)|"
                        r"\(scope\.visible \(bool\.([tf])\) \(bool\.([tf])\)\)) "
                        r"\(bool\.([tf])\)\)\)", result.stdout.strip())
    if not view:
        raise ValueError(f"authored replay returned no unique terminal view: {result.stdout.strip()[:500]}")
    private, exported, meta = view.groups()
    return dict(has_data=private is not None, reads_private=private == "t",
                reexports=exported == "t", requests_meta_ir=meta == "t"), digests


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta", required=True, type=Path, help="CeTTa executable with the extended PeTTa profile")
    parser.add_argument("--work", type=int, default=100000, help="structural work budget per authored rewrite")
    source = parser.add_mutually_exclusive_group(required=True)
    source.add_argument("--graph", type=Path, help="JSON captured by lean_import_graph.lean")
    source.add_argument("--db", type=Path, help="read checked headers from one agent-index snapshot")
    parser.add_argument("root", help="modular caller")
    parser.add_argument("positions", nargs="*", type=int, help="successive zero-based import occurrences")
    args = parser.parse_args()
    if args.work < 1:
        parser.error("work must be positive")
    try:
        if args.graph:
            raw = args.graph.read_bytes()
            graph = ordered_import_headers(json.loads(raw))
            names, edges = resolve_path(graph.get, args.root, args.positions)
            provenance = {"graph_sha256": sha256(raw).hexdigest()}
        else:
            with closing(connect_db(args.db.resolve(), readonly=True)) as conn:
                snapshot = load_active_snapshot(conn)
                if snapshot is None or not snapshot.get("snapshot_id"):
                    raise ValueError("the index has no active snapshot")

                def header(name):
                    row, state = indexed_import_header(conn, name)
                    if row is None:
                        raise ValueError(f"{name} has no checked import header ({state})")
                    return row

                names, edges = resolve_path(header, args.root, args.positions)
            provenance = {"snapshot_id": snapshot["snapshot_id"], "manifest_sha256": snapshot.get("manifest_sha256")}
        view, digests = replay(args.cetta.resolve(), edges, args.work)
    except (OSError, KeyError, TypeError, ValueError, sqlite3.Error) as error:
        parser.exit(1, f"import path replay failed: {error}\n")
    print(json.dumps(dict(**provenance, authored_sha256=digests, modules=names,
                          import_orders=args.positions, path_view=view), ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
