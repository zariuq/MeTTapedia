#!/usr/bin/env python3
"""Shared local SQLite Lean declaration/module index and JSON CLI.

Indexes compiled Lean 4 `.olean` / `.olean.server` / `.olean.private` artifact
sets (via `extract_lean_index.lean`), optional Lake `.trace` / `.olean.hash`
metadata, `lean_import_graph.lean` / `freeze_lean_imports.py` manifests, and
unbuilt `.lean` source-only files into a single WAL-mode SQLite database with
transactional refreshes and provenance-tagged JSON queries.

Live unsaved editor buffers are out of scope for this snapshot index; use Lean
LSP for unsaved buffer state.
"""

from __future__ import annotations

import argparse
from collections import Counter, defaultdict, deque
from collections.abc import Iterator, Mapping
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from datetime import datetime, timezone
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys
from tempfile import TemporaryDirectory
from typing import Any

try:
    from lean_import_impact import import_impact, ordered_import_headers
    import lean_lake_trace as _lean_lake_trace
    from lean_module_paths import module_file, names_for_files
    from lean_script_runner import script_command
except ImportError:  # pragma: no cover - when imported as tools.lean_index
    from tools.lean_import_impact import import_impact, ordered_import_headers
    from tools import lean_lake_trace as _lean_lake_trace
    from tools.lean_module_paths import module_file, names_for_files
    from tools.lean_script_runner import script_command


SCHEMA_VERSION = 2
REF_KIND_TO_INT = {"type": 0, "value": 1}
INT_TO_REF_KIND = {0: "type", 1: "value"}
STANDARD_AXIOMS = frozenset({"propext", "Classical.choice", "Quot.sound"})
KNOWN_BUILTIN_AXIOMS = frozenset({
    "propext",
    "Classical.choice",
    "Quot.sound",
    "sorryAx",
    "Lean.ofReduceBool",
    "Lean.trustCompiler",
})
IMPORT_FACET_RE = re.compile(r"^(.+):(importAllArts|importArts(?: \(meta\))?)$")
LIVE_BUFFERS_NOTE = (
    "Snapshot index covers compiled artifacts and saved source files only; "
    "use Lean LSP for unsaved or in-flight editor buffers."
)


def stamp_path(path: Path) -> list[int] | None:
    """Return filesystem identity list matching tools/lean_lake_trace.stamp."""
    st = _lean_lake_trace.stamp(path)
    return list(st) if st is not None else None


def indexed_artifact_parts(module: sqlite3.Row) -> list[tuple[Path, list[int] | None]]:
    if not module["object_path"]:
        return []
    obj = Path(module["object_path"])
    parts = [(obj, module["olean_stamp_json"]),
             (obj.with_suffix(".olean.server"), module["server_stamp_json"]),
             (obj.with_suffix(".olean.private"), module["private_stamp_json"])]
    return [(path, json.loads(recorded) if recorded else None) for path, recorded in parts]


def snapshot_file_status(files: list[tuple[Path, list[int] | None]]) -> str:
    if not files:
        return "unindexed"
    changed = False
    for path, recorded in files:
        live = stamp_path(path)
        if live is None and recorded is not None:
            return "missing"
        changed |= live != recorded
    return "changed" if changed else "matches_snapshot"


def live_module_files(module: sqlite3.Row, source_path: str | None) -> dict[str, str]:
    recorded_source = module["source_stamp_json"]
    source = [(Path(source_path), json.loads(recorded_source) if recorded_source else None)] if source_path else []
    return {"source": snapshot_file_status(source),
            "artifacts": snapshot_file_status(indexed_artifact_parts(module))}


def sha256_bytes(data: bytes) -> str:
    return sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    return sha256_bytes(path.read_bytes())


def read_lake_trace(olean_path: Path, expected_stamp: list[int] | None) -> tuple[str, str | None, list[dict[str, Any]]]:
    """Read Lake `.trace` tied to `.olean.hash` via shared tools/lean_lake_trace."""
    expected_tuple = tuple(expected_stamp) if expected_stamp is not None else _lean_lake_trace.stamp(olean_path)
    if expected_tuple is None:
        return "unavailable_trace", None, []
    status, raw_rows = _lean_lake_trace.lake_inputs(olean_path, expected_tuple)
    hash_path = olean_path.with_suffix(".olean.hash")
    output_hash: str | None = None
    if status in ("matched_trace", "unlinked_trace"):
        try:
            text = hash_path.read_text(encoding="utf-8").strip()
            output_hash = text or None
        except OSError:
            output_hash = None
    if status != "matched_trace":
        return status, output_hash, []
    rows: list[dict[str, Any]] = []
    for item in raw_rows:
        label = str(item.get("label", ""))
        m = IMPORT_FACET_RE.fullmatch(label)
        rows.append({
            "label": label,
            "facet": item.get("facet") if item.get("facet") is not None else (m.group(2) if m else None),
            "provider": m.group(1) if m else None,
            "digest": item.get("digest"),
            "path": item.get("path"),
        })
    return "matched_trace", output_hash, rows


# ---------------------------------------------------------------------------
# Comment-aware Lean source-only scanner (for unbuilt `.lean` files)
# ---------------------------------------------------------------------------

# Components may have letters of any alphabet and subscripts, as in `forall₂_append` or `Γ.map`.
_NAME = r"(?:«[^»]+»|[^\W\d][\w'?!]*)(?:\.(?:«[^»]+»|[\w'?!]+))*"
_DECL_LINE_RE = re.compile(
    r"^(?P<mods>(?:(?:@[A-Za-z0-9_.\s\[\](),]+)\s+|(?:public|private|protected|noncomputable|unsafe|partial|meta|scoped|local)\s+)*)"
    r"(?P<kw>theorem|lemma|def|abbrev|structure|class|instance|inductive|axiom|opaque)\b"
    rf"(?:\s+(?P<name>{_NAME}))?"
)
_NAME_COMPONENT = re.compile(r"«[^»]+»|[^.«»]+")
_NS_OPEN_RE = re.compile(rf"^namespace\s+({_NAME})")
_SECTION_OPEN_RE = re.compile(
    rf"^(?:@\[[^\]]*\]\s*)?(?P<mods>(?:(?:public|noncomputable|meta)\s+)*)section\b(?:\s+(?P<name>{_NAME}))?\s*$"
)
_NS_END_RE = re.compile(rf"^end(?:\s+({_NAME}))?\s*$")
_IMPORT_LINE_RE = re.compile(
    r"^(?:(?P<vis>public|private)\s+)?(?:(?P<meta>meta)\s+)?import\s+(?:(?P<all>all)\s+)?(?P<mods>.+)$"
)


def strip_lean_comments_preserve_lines(text: str) -> str:
    """Replace Lean line/block comments with spaces while preserving line numbers."""
    out: list[str] = []
    i, n = 0, len(text)
    while i < n:
        ch = text[i]
        if ch == '"':
            out.append(ch)
            i += 1
            while i < n:
                c = text[i]
                out.append("\n" if c == "\n" else " ")
                i += 1
                if c == "\\" and i < n:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
                elif c == '"':
                    break
        elif text.startswith("--", i):
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
        elif text.startswith("/-", i):
            depth = 1
            out.append("  ")
            i += 2
            while i < n and depth > 0:
                if text.startswith("/-", i):
                    depth += 1
                    out.append("  ")
                    i += 2
                elif text.startswith("-/", i):
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def saved_lean_sources(root: Path):
    """Scan saved sources without descending into hidden package and build trees."""
    for directory, children, files in os.walk(root):
        children[:] = [name for name in children if not name.startswith(".")]
        for name in files:
            if name.endswith(".lean") and not name.startswith("."):
                yield Path(directory) / name


def scan_source_only_file(module_name: str, source_path: Path) -> dict[str, Any]:
    """Parse header imports and top-level declarations from an unbuilt Lean file."""
    text = source_path.read_text(encoding="utf-8", errors="replace")
    cleaned = strip_lean_comments_preserve_lines(text)
    lines = cleaned.splitlines()
    raw_lines = text.splitlines()

    is_module = False
    in_header = True
    started_imports = False
    imports: list[str] = []
    import_edges: list[dict[str, Any]] = []
    # The open scopes, one for each component: its name, whether it is a namespace, and whether it makes names public.
    scopes: list[tuple[str | None, bool, bool]] = []
    decls: list[dict[str, Any]] = []

    for lineno, line in enumerate(lines, start=1):
        stripped = line.strip()
        if not stripped:
            continue

        if in_header:
            if stripped == "module" and not started_imports:
                is_module = True
                continue
            if stripped == "prelude" and not started_imports:
                continue
            im = _IMPORT_LINE_RE.match(stripped)
            if im:
                started_imports = True
                vis = im.group("vis")
                is_meta = im.group("meta") is not None
                import_all = im.group("all") is not None
                is_exported = (vis == "public") if is_module else (vis != "private")
                for tok in im.group("mods").split():
                    if not tok:
                        continue
                    order = len(import_edges)
                    imports.append(tok)
                    import_edges.append({
                        "module": tok,
                        "order": order,
                        "isExported": is_exported,
                        "isMeta": is_meta,
                        "importAll": import_all,
                    })
                continue
            in_header = False

        section_m = _SECTION_OPEN_RE.match(stripped)
        if section_m:
            public = "public" in section_m.group("mods").split()
            names = _NAME_COMPONENT.findall(section_m.group("name") or "") or [None]
            scopes += [(name, False, public) for name in names]
            continue
        if stripped == "mutual":
            scopes.append((None, False, False))
            continue
        ns_m = _NS_OPEN_RE.match(stripped)
        if ns_m:
            scopes += [(name, True, False) for name in _NAME_COMPONENT.findall(ns_m.group(1))]
            continue
        end_m = _NS_END_RE.match(stripped)
        if end_m:
            # `end C` closes the last component of `namespace A.B.C`, `end A.B.C` all three.
            closed = _NAME_COMPONENT.findall(end_m.group(1) or "") or [None]
            if [name for name, _, _ in scopes[-len(closed):]] == closed:
                del scopes[-len(closed):]
            continue

        if line[:1].isspace():
            continue
        dm = _DECL_LINE_RE.match(stripped)
        if not dm:
            continue
        mods = dm.group("mods") or ""
        kw = dm.group("kw")
        raw_name = dm.group("name")
        if not raw_name:
            if kw == "instance":
                raw_name = f"<instance@{lineno}>"
            else:
                continue
        if raw_name in ("where", ":=", ":"):
            if kw == "instance":
                raw_name = f"<instance@{lineno}>"
            else:
                continue

        qual = ".".join([*(name for name, is_namespace, _ in scopes if is_namespace), raw_name])
        has_priv = "private" in mods.split()
        has_prot = "protected" in mods.split()
        has_pub = "public" in mods.split()
        has_meta = "meta" in mods.split()
        if has_priv:
            vis_str = "private"
            is_priv = True
        elif has_prot:
            vis_str = "protected"
            is_priv = False
        elif is_module and not has_pub and not any(public for _, _, public in scopes):
            vis_str = "private"
            is_priv = True
        else:
            vis_str = "public"
            is_priv = False

        kernel_kind = {
            "lemma": "theorem",
            "theorem": "theorem",
            "def": "def",
            "abbrev": "def",
            "instance": "def",
            "structure": "induct",
            "class": "induct",
            "inductive": "induct",
            "axiom": "axiom",
            "opaque": "opaque",
        }.get(kw, "unknown")
        decl_kind = "theorem" if kw == "lemma" else kw
        raw_sig = raw_lines[lineno - 1].strip() if lineno - 1 < len(raw_lines) else stripped
        if len(raw_sig) > 260:
            raw_sig = raw_sig[:257] + "..."

        # Distinguish source-only private names cleanly without clobbering compiled names.
        decl_key = f"source_only:{module_name}:{qual}" if is_priv else qual
        decls.append({
            "name": decl_key,
            "userName": qual,
            "kernelKind": kernel_kind,
            "declKind": decl_kind,
            "visibility": vis_str,
            "inPublicOlean": False,
            "isExposed": None,
            "isProtected": has_prot,
            "isPrivate": is_priv,
            "isMeta": has_meta,
            "isGenerated": False,
            "isSorry": None,
            "levelParams": None,
            "binderCount": None,
            "headConst": None,
            "typeSummary": raw_sig,
            "range": [lineno, 0, lineno, len(raw_lines[lineno - 1]) if lineno - 1 < len(raw_lines) else 0],
            "selectionRange": None,
            "typeRefs": [],
            "valueRefs": [],
            "exportedAxioms": None,
            "checkedAxioms": None,
        })

    return {
        "name": module_name,
        "moduleSystem": is_module,
        "imports": imports,
        "importEdges": import_edges,
        "decls": decls,
    }


# ---------------------------------------------------------------------------
# SQLite Schema and Connection Helpers
# ---------------------------------------------------------------------------

SCHEMA_SQL = """
CREATE TABLE IF NOT EXISTS meta (
    key TEXT PRIMARY KEY,
    value TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS snapshots (
    snapshot_id TEXT PRIMARY KEY,
    captured_at TEXT NOT NULL,
    lean_version TEXT,
    lake_freshness_json TEXT,
    manifest_path TEXT,
    manifest_sha256 TEXT,
    status TEXT NOT NULL,
    module_count INTEGER NOT NULL DEFAULT 0,
    decl_count INTEGER NOT NULL DEFAULT 0,
    source_only_count INTEGER NOT NULL DEFAULT 0,
    stale_count INTEGER NOT NULL DEFAULT 0,
    duplicate_provider_count INTEGER NOT NULL DEFAULT 0
);

CREATE TABLE IF NOT EXISTS modules (
    module_name TEXT PRIMARY KEY,
    package TEXT,
    source_path TEXT,
    object_path TEXT,
    relative_path TEXT,
    module_system INTEGER NOT NULL,
    coverage_state TEXT NOT NULL,
    has_duplicate_provider INTEGER NOT NULL DEFAULT 0,
    source_newer_than_olean INTEGER NOT NULL DEFAULT 0,
    olean_stamp_json TEXT,
    server_stamp_json TEXT,
    private_stamp_json TEXT,
    source_stamp_json TEXT,
    olean_hash TEXT,
    trace_status TEXT NOT NULL DEFAULT 'unavailable_trace',
    decl_count INTEGER NOT NULL DEFAULT 0,
    public_decl_count INTEGER NOT NULL DEFAULT 0,
    private_decl_count INTEGER NOT NULL DEFAULT 0,
    generated_decl_count INTEGER NOT NULL DEFAULT 0,
    nonstandard_axiom_decls INTEGER NOT NULL DEFAULT 0,
    sorry_decls INTEGER NOT NULL DEFAULT 0,
    snapshot_id TEXT NOT NULL
);

CREATE TABLE IF NOT EXISTS module_providers (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    module_name TEXT NOT NULL,
    provider_kind TEXT NOT NULL,
    package TEXT,
    object_path TEXT,
    source_path TEXT,
    stamp_json TEXT,
    is_selected INTEGER NOT NULL DEFAULT 0,
    is_duplicate INTEGER NOT NULL DEFAULT 0,
    reason TEXT
);

CREATE TABLE IF NOT EXISTS module_imports (
    importer TEXT NOT NULL,
    provider TEXT NOT NULL,
    import_order INTEGER NOT NULL,
    is_public INTEGER NOT NULL,
    is_meta INTEGER NOT NULL,
    import_all INTEGER NOT NULL,
    trace_facet TEXT,
    trace_fingerprint TEXT,
    PRIMARY KEY (importer, provider, import_order)
);

CREATE TABLE IF NOT EXISTS module_lake_inputs (
    id INTEGER PRIMARY KEY AUTOINCREMENT,
    module_name TEXT NOT NULL,
    input_order INTEGER NOT NULL,
    label TEXT NOT NULL,
    facet TEXT,
    provider TEXT,
    digest TEXT,
    input_path TEXT
);

CREATE TABLE IF NOT EXISTS symbols (
    id INTEGER PRIMARY KEY,
    name TEXT NOT NULL UNIQUE
);

CREATE TABLE IF NOT EXISTS decls (
    id INTEGER PRIMARY KEY,
    decl_name TEXT NOT NULL UNIQUE,
    user_name TEXT NOT NULL,
    module_name TEXT NOT NULL,
    provenance TEXT NOT NULL,
    kernel_kind TEXT NOT NULL,
    decl_kind TEXT NOT NULL,
    visibility TEXT NOT NULL,
    in_public_olean INTEGER NOT NULL,
    is_exposed INTEGER,
    is_protected INTEGER NOT NULL,
    is_private INTEGER NOT NULL,
    is_meta INTEGER NOT NULL,
    is_generated INTEGER NOT NULL,
    is_sorry INTEGER,
    head_const TEXT,
    binder_count INTEGER,
    level_params_json TEXT,
    type_summary TEXT,
    start_line INTEGER,
    start_col INTEGER,
    end_line INTEGER,
    end_col INTEGER,
    sel_start_line INTEGER,
    sel_start_col INTEGER,
    sel_end_line INTEGER,
    sel_end_col INTEGER,
    axioms_json TEXT,
    nonstandard_axioms_json TEXT,
    axioms_source TEXT NOT NULL,
    has_nonstandard_axioms INTEGER,
    estimated_axioms_json TEXT,
    estimated_nonstandard_axioms_json TEXT,
    estimated_axioms_source TEXT
);

CREATE TABLE IF NOT EXISTS decl_refs (
    src_id INTEGER NOT NULL,
    dst_id INTEGER NOT NULL,
    ref_kind INTEGER NOT NULL,
    PRIMARY KEY (src_id, dst_id, ref_kind)
) WITHOUT ROWID;

"""

SECONDARY_INDEXES_SQL = """
CREATE INDEX IF NOT EXISTS idx_modules_pkg ON modules(package);
CREATE INDEX IF NOT EXISTS idx_modules_state ON modules(coverage_state);
CREATE INDEX IF NOT EXISTS idx_providers_mod ON module_providers(module_name);
CREATE INDEX IF NOT EXISTS idx_imports_provider ON module_imports(provider);
CREATE INDEX IF NOT EXISTS idx_lake_inputs_mod ON module_lake_inputs(module_name);
CREATE INDEX IF NOT EXISTS idx_lake_inputs_provider ON module_lake_inputs(provider);
CREATE INDEX IF NOT EXISTS idx_decls_mod ON decls(module_name);
CREATE INDEX IF NOT EXISTS idx_decls_user ON decls(user_name);
CREATE INDEX IF NOT EXISTS idx_decls_head ON decls(head_const);
CREATE INDEX IF NOT EXISTS idx_decls_kind ON decls(decl_kind);
CREATE INDEX IF NOT EXISTS idx_decls_vis ON decls(visibility);
CREATE INDEX IF NOT EXISTS idx_decls_prov ON decls(provenance);
CREATE INDEX IF NOT EXISTS idx_refs_dst ON decl_refs(dst_id, src_id);
"""


def connect_db(db_path: Path, *, readonly: bool = False) -> sqlite3.Connection:
    if readonly:
        if not db_path.exists():
            raise FileNotFoundError(f"index database does not exist: {db_path}")
        conn = sqlite3.connect(f"file:{db_path}?mode=ro", uri=True, timeout=30.0)
    else:
        db_path.parent.mkdir(parents=True, exist_ok=True)
        conn = sqlite3.connect(db_path, timeout=30.0, isolation_level=None)
        conn.execute("PRAGMA journal_mode = WAL")
        conn.execute("PRAGMA synchronous = NORMAL")
    conn.execute("PRAGMA foreign_keys = ON")
    conn.row_factory = sqlite3.Row
    if readonly:
        conn.execute("BEGIN")  # Keep metadata and the active snapshot in the same read transaction.
    return conn


def init_schema(conn: sqlite3.Connection, *, create_indexes: bool = True) -> None:
    conn.executescript(SCHEMA_SQL)
    if create_indexes:
        conn.executescript(SECONDARY_INDEXES_SQL)
    conn.execute(
        "INSERT OR REPLACE INTO meta(key, value) VALUES ('schema_version', ?)",
        (str(SCHEMA_VERSION),),
    )


# ---------------------------------------------------------------------------
# Ingestion & Transactional Refresh
# ---------------------------------------------------------------------------


def parse_named_roots(entries: list[str]) -> list[tuple[str, Path]]:
    out: list[tuple[str, Path]] = []
    for raw in entries:
        if "=" in raw:
            pkg, path_s = raw.split("=", 1)
            out.append((pkg.strip(), Path(path_s).resolve()))
        else:
            p = Path(raw).resolve()
            out.append((p.name, p))
    return out


def infer_package_from_path(path: Path | None, named_roots: list[tuple[str, Path]]) -> str | None:
    if path is None:
        return None
    rp = path.resolve()
    for pkg, root in named_roots:
        if rp.is_relative_to(root):
            return pkg
    return None


def resolve_lean_executable(lean_arg: str | None, snapshot_data: dict[str, Any] | None) -> tuple[str, dict[str, str], str]:
    lean_bin = lean_arg or (snapshot_data.get("lean") if snapshot_data else None) or "lean"
    env = dict(os.environ)
    if snapshot_data and snapshot_data.get("lean_sysroot"):
        env["LEAN_SYSROOT"] = str(snapshot_data["lean_sysroot"])
    else:
        prefix = subprocess.check_output([lean_bin, "--print-prefix"], text=True, env=env).strip()
        env["LEAN_SYSROOT"] = prefix
    version = subprocess.check_output([lean_bin, "--version"], text=True, env=env).strip()
    if snapshot_data:
        release = re.match(r"Lean \(version ([^,)]+)", version)
        expected = snapshot_data.get("lean_version")
        # Older captures can give just a release or an elan release pin.
        short = f"Lean (version {release[1]})" if release else None
        pin = re.fullmatch(r"leanprover/lean4:v(\d+\.\d+\.\d+(?:-[\w.-]+)?)", snapshot_data.get("toolchain") or "")
        if expected and expected not in (version, short):
            raise ValueError(f"snapshot compiler {expected} does not match the index reader {version}")
        if pin and (not release or pin[1] != release[1]):
            raise ValueError(f"snapshot compiler pin {pin[0]} does not match the index reader {version}")
    return lean_bin, env, version


def normalize_import_edges(entry: dict[str, Any], default_is_module: bool) -> tuple[list[str], list[dict[str, Any]]]:
    """Accept both legacy `imports: [str]` and extended `importEdges: [{...}]`."""
    raw_edges = entry.get("importEdges")
    raw_imports = entry.get("imports", [])
    names: list[str] = []
    edges: list[dict[str, Any]] = []

    if isinstance(raw_edges, list) and raw_edges:
        for idx, edge in enumerate(raw_edges):
            if not isinstance(edge, dict):
                continue
            mod = str(edge["module"])
            order = int(edge.get("order", idx))
            is_exported = bool(edge.get("isExported", edge.get("public", True)))
            is_meta = bool(edge.get("isMeta", edge.get("meta", False)))
            import_all = bool(edge.get("importAll", edge.get("all", False)))
            names.append(mod)
            edges.append({
                "module": mod,
                "order": order,
                "isExported": is_exported,
                "isMeta": is_meta,
                "importAll": import_all,
            })
        return names, edges

    if isinstance(raw_imports, list):
        for idx, item in enumerate(raw_imports):
            if isinstance(item, str):
                names.append(item)
                edges.append({
                    "module": item,
                    "order": idx,
                    "isExported": True,
                    "isMeta": False,
                    "importAll": not default_is_module,
                })
            elif isinstance(item, dict) and "module" in item:
                mod = str(item["module"])
                names.append(mod)
                edges.append({
                    "module": mod,
                    "order": int(item.get("order", idx)),
                    "isExported": bool(item.get("isExported", item.get("public", True))),
                    "isMeta": bool(item.get("isMeta", item.get("meta", False))),
                    "importAll": bool(item.get("importAll", item.get("all", False))),
                })
    return names, edges


def load_axiom_audit(path: Path | None) -> dict[str, list[str]]:
    """Load optional JSONL checked axiom receipts."""
    if path is None:
        return {}
    out: dict[str, list[str]] = {}
    for line in path.read_text(encoding="utf-8").splitlines():
        line = line.strip()
        if not line:
            continue
        row = json.loads(line)
        if "decl" in row and isinstance(row.get("axioms"), list):
            out[str(row["decl"])] = sorted({str(a) for a in row["axioms"]})
        elif "name" in row and isinstance(row.get("axioms"), list):
            out[str(row["name"])] = sorted({str(a) for a in row["axioms"]})
        elif isinstance(row.get("decls"), dict):
            for dn, axs in row["decls"].items():
                if isinstance(axs, list):
                    out[str(dn)] = sorted({str(a) for a in axs})
    return out


_MODULE_NAME_RE = re.compile(r"^[A-Za-z0-9_.']+$")
_ENOENT_RE = re.compile(r"(?:No such file or directory|\bENOENT\b)", re.IGNORECASE)
_MAX_CATALOGUE_BYTES = 32 * 1024 * 1024


def _validate_module_name(name: str) -> str:
    cleaned = name.strip()
    if (
        not cleaned
        or not _MODULE_NAME_RE.fullmatch(cleaned)
        or ".." in cleaned
        or cleaned.startswith(".")
        or cleaned.endswith(".")
    ):
        raise ValueError(f"invalid Lean module name: {name!r}")
    return cleaned


def _load_target_modules(
    modules_args: list[str] | None,
    catalogue_path: str | None,
) -> tuple[list[str] | None, str | None]:
    if not modules_args and not catalogue_path:
        return None, None
    collected: list[str] = []
    for raw in modules_args or []:
        parts = [p.strip() for p in str(raw).split(",")]
        if not parts or any(not p for p in parts):
            raise ValueError(f"empty module entry in --modules: {raw!r}")
        for part in parts:
            collected.append(_validate_module_name(part))
    catalogue_sha: str | None = None
    if catalogue_path:
        cpath = Path(catalogue_path).resolve()
        st = cpath.stat()
        if st.st_size > _MAX_CATALOGUE_BYTES:
            raise ValueError(f"catalogue exceeds {_MAX_CATALOGUE_BYTES} byte limit: {cpath}")
        raw_bytes = cpath.read_bytes()
        catalogue_sha = sha256_bytes(raw_bytes)
        payload = json.loads(raw_bytes.decode("utf-8"))
        if not isinstance(payload, dict):
            raise ValueError(f"catalogue must be a JSON object: {cpath}")
        raw_entries = payload.get("providers")
        if raw_entries is None:
            raw_entries = payload.get("modules")
        if not isinstance(raw_entries, list) or not raw_entries:
            raise ValueError(f"catalogue must contain a non-empty 'providers' or 'modules' list: {cpath}")
        for item in raw_entries:
            if isinstance(item, str):
                collected.append(_validate_module_name(item))
            elif isinstance(item, dict) and isinstance(item.get("name"), str):
                collected.append(_validate_module_name(item["name"]))
            else:
                raise ValueError(f"invalid module entry in catalogue {cpath}: {item!r}")
    unique = sorted(set(collected))
    if not unique:
        raise ValueError("targeted refresh requires at least one valid module name")
    return unique, catalogue_sha


def _spec_missing_paths(spec: dict[str, Any]) -> list[str]:
    missing: list[str] = []
    for key in ("olean", "oleanServer", "oleanPrivate"):
        p = spec.get(key)
        if p and not os.path.exists(p):
            missing.append(str(p))
    return missing


def iter_extractor_batches(
    lean_bin: str,
    lean_env: dict[str, str],
    extractor_path: Path,
    specs: list[dict[str, Any]],
    *,
    batch_size: int,
    check_axioms: bool,
    lean_path_roots: list[Path],
    jobs: int = 1,
    allow_displaced: bool = False,
    deferred_enoent: list[str] | None = None,
):
    """Run extract_lean_index.lean in bounded batches (optionally in parallel), yielding (batch_specs, parsed_map).

    When ``allow_displaced`` is true, modules whose compiled artifact parts vanish
    with ENOENT during concurrent builds are deferred (never masking non-ENOENT
    extractor errors or corrupt artifacts) and appended to ``deferred_enoent``.
    """
    if not specs:
        return

    run_env = dict(lean_env)
    if check_axioms and lean_path_roots:
        existing = run_env.get("LEAN_PATH", "")
        parts = [str(p) for p in lean_path_roots]
        if existing:
            parts.append(existing)
        run_env["LEAN_PATH"] = os.pathsep.join(parts)

    step = max(1, batch_size)
    batches = [(start, specs[start : start + step]) for start in range(0, len(specs), step)]
    max_workers = max(1, min(int(jobs), len(batches)))
    import itertools
    tag_seq = itertools.count(1)

    def _next_tag(start: int) -> str:
        return f"{start}-{next(tag_seq)}"

    def _parse_and_clean(out_path: Path) -> dict[str, dict[str, Any]]:
        parsed: dict[str, dict[str, Any]] = {}
        try:
            with out_path.open("r", encoding="utf-8") as fh:
                for line in fh:
                    line = line.strip()
                    if not line:
                        continue
                    obj = json.loads(line)
                    parsed[str(obj["name"])] = obj
        finally:
            out_path.unlink(missing_ok=True)
        return parsed

    def _invoke(tag: str, batch: list[dict[str, Any]], tmp_dir: Path) -> tuple[int, str, Path]:
        req_path = tmp_dir / f"req-{tag}.json"
        out_path = tmp_dir / f"out-{tag}.jsonl"
        req_payload = {
            "modules": [
                {
                    "name": s["name"],
                    "olean": s["olean"],
                    "oleanServer": s.get("oleanServer"),
                    "oleanPrivate": s.get("oleanPrivate"),
                }
                for s in batch
            ],
            "checkAxioms": bool(check_axioms),
            "importMap": None,
        }
        req_path.write_text(json.dumps(req_payload, ensure_ascii=False), encoding="utf-8")
        try:
            proc = subprocess.run(
                [*extract_command, "--request", str(req_path), "--output", str(out_path)],
                env=run_env,
                text=True,
                capture_output=True,
                check=False,
            )
        finally:
            req_path.unlink(missing_ok=True)
        err_text = (proc.stderr or proc.stdout).strip()
        if proc.returncode != 0:
            out_path.unlink(missing_ok=True)
        return proc.returncode, err_text, out_path

    def _run_one(
        start: int,
        batch: list[dict[str, Any]],
        tmp_dir: Path,
        *,
        retried_present: bool = False,
    ) -> tuple[list[dict[str, Any]], dict[str, dict[str, Any]], list[str]]:
        if not allow_displaced:
            rc, err_text, out_path = _invoke(_next_tag(start), batch, tmp_dir)
            if rc != 0:
                raise RuntimeError(
                    f"extractor failed on batch starting at {start} (rc={rc}): {err_text}"
                )
            return batch, _parse_and_clean(out_path), []

        local_deferred: list[str] = []
        current: list[dict[str, Any]] = []
        for s in batch:
            if _spec_missing_paths(s):
                local_deferred.append(str(s["name"]))
            else:
                current.append(s)
        if not current:
            return [], {}, local_deferred

        while current:
            rc, err_text, out_path = _invoke(_next_tag(start), current, tmp_dir)
            if rc == 0:
                return current, _parse_and_clean(out_path), local_deferred
            if not _ENOENT_RE.search(err_text):
                raise RuntimeError(
                    f"extractor failed on batch starting at {start} (rc={rc}): {err_text}"
                )
            still_present: list[dict[str, Any]] = []
            vanished: list[str] = []
            for s in current:
                if _spec_missing_paths(s):
                    vanished.append(str(s["name"]))
                else:
                    still_present.append(s)
            if vanished:
                local_deferred.extend(vanished)
                current = still_present
                retried_present = False
                continue
            # All artifact paths exist again (possible unlink-and-replace race).
            # Retry once intact; if ENOENT persists, bisect to isolate any actively
            # vanishing module without swallowing persistent non-artifact ENOENTs.
            if not retried_present:
                retried_present = True
                continue
            if len(current) > 1:
                mid = len(current) // 2
                left_s, left_p, left_d = _run_one(start, current[:mid], tmp_dir, retried_present=False)
                right_s, right_p, right_d = _run_one(start + mid, current[mid:], tmp_dir, retried_present=False)
                merged = dict(left_p)
                merged.update(right_p)
                return left_s + right_s, merged, local_deferred + left_d + right_d
            # Singleton failed twice with ENOENT while all its artifact paths exist.
            raise RuntimeError(
                f"extractor failed on module {current[0]['name']} (rc={rc}, artifact still present): {err_text}"
            )
        return [], {}, local_deferred

    with TemporaryDirectory(prefix="lean-index-batch-") as tmp:
        tmp_dir = Path(tmp)
        default = Path(__file__).with_name("extract_lean_index.lean").resolve()
        compile_once = len(batches) >= 3 and extractor_path.resolve() == default
        extract_command = script_command(lean_bin, extractor_path, tmp_dir if compile_once else None, env=run_env)
        if max_workers == 1:
            for start, batch in batches:
                b_specs, parsed, b_def = _run_one(start, batch, tmp_dir)
                if deferred_enoent is not None and b_def:
                    deferred_enoent.extend(b_def)
                if b_specs:
                    yield b_specs, parsed
        else:
            with ThreadPoolExecutor(max_workers=max_workers) as pool:
                remaining = iter(batches)
                pending = deque(pool.submit(_run_one, *next(remaining), tmp_dir) for _ in range(max_workers))
                try:
                    while pending:
                        b_specs, parsed, b_def = pending.popleft().result()
                        if deferred_enoent is not None and b_def:
                            deferred_enoent.extend(b_def)
                        if b_specs:
                            yield b_specs, parsed
                        batch = next(remaining, None)
                        if batch is not None:
                            pending.append(pool.submit(_run_one, *batch, tmp_dir))
                finally:
                    for fut in pending:
                        fut.cancel()


def compute_graph_axiom_estimates_sql(
    conn: sqlite3.Connection, *, changed_declarations: set[int] | None = None,
) -> None:
    """Refresh estimates for compiled declarations lacking verified axiom data."""
    affected = ""
    if changed_declarations is not None:
        if not changed_declarations:
            return
        # ReferenceClosureCut.observed_iff licenses the reverse closure in the
        # current graph. Include edited IDs even when their declarations are gone.
        conn.execute("CREATE TEMP TABLE _ax_changed (id INTEGER PRIMARY KEY)")
        conn.executemany("INSERT INTO _ax_changed VALUES (?)", ((did,) for did in changed_declarations))
        conn.execute("CREATE TEMP TABLE _ax_affected (id INTEGER PRIMARY KEY)")
        conn.execute("""
            INSERT INTO _ax_affected
            WITH RECURSIVE reach(id) AS (
                SELECT id FROM _ax_changed
                UNION
                SELECT r.src_id FROM decl_refs r JOIN reach ON r.dst_id = reach.id
            )
            SELECT id FROM reach
        """)
        conn.execute("DROP TABLE _ax_changed")
        affected = " AND d.id IN (SELECT id FROM _ax_affected)"
    conn.execute(
        f"""
        UPDATE decls AS d
        SET estimated_axioms_json = NULL,
            estimated_nonstandard_axioms_json = NULL,
            estimated_axioms_source = NULL
        WHERE (provenance <> 'compiled_snapshot' OR axioms_source <> 'unknown')
          AND estimated_axioms_source IS NOT NULL {affected}
        """
    )
    conn.execute(
        f"""
        UPDATE decls AS d
        SET estimated_axioms_json = '[]',
            estimated_nonstandard_axioms_json = '[]',
            estimated_axioms_source = 'graph_closure'
        WHERE provenance = 'compiled_snapshot' AND axioms_source = 'unknown'
          AND estimated_axioms_json IS NOT '[]' {affected}
        """
    )

    seeds_by_axiom: dict[str, set[int]] = defaultdict(set)
    # 1) Builtin axioms present in symbols table
    if KNOWN_BUILTIN_AXIOMS:
        placeholders = ",".join("?" for _ in KNOWN_BUILTIN_AXIOMS)
        for row in conn.execute(
            f"SELECT id, name FROM symbols WHERE name IN ({placeholders})",
            tuple(KNOWN_BUILTIN_AXIOMS),
        ):
            seeds_by_axiom[str(row["name"])].add(int(row["id"]))

    # 2) User/library axiom declarations
    for row in conn.execute(
        "SELECT id, decl_name FROM decls WHERE provenance = 'compiled_snapshot' AND kernel_kind = 'axiom'"
    ):
        seeds_by_axiom[str(row["decl_name"])].add(int(row["id"]))

    # 3) Verified axioms on compiled declarations (so callers inherit verified axioms too)
    for row in conn.execute(
        """
        SELECT id, axioms_json FROM decls
        WHERE provenance = 'compiled_snapshot'
          AND axioms_source IN ('checked_collect', 'exported_ext')
          AND axioms_json IS NOT NULL
        """
    ):
        did = int(row["id"])
        for ax in json.loads(row["axioms_json"]):
            seeds_by_axiom[str(ax)].add(did)

    axiom_names = sorted(seeds_by_axiom)
    mask_by_decl: dict[int, int] = defaultdict(int)
    conn.execute("CREATE TEMP TABLE IF NOT EXISTS _ax_seed (id INTEGER PRIMARY KEY)")
    for bit_idx, ax_name in enumerate(axiom_names):
        bit = 1 << bit_idx
        conn.execute("DELETE FROM _ax_seed")
        conn.executemany(
            "INSERT OR IGNORE INTO _ax_seed(id) VALUES (?)",
            [(sid,) for sid in seeds_by_axiom[ax_name]],
        )
        cur = conn.execute(
            f"""
            WITH RECURSIVE reach(id) AS (
                SELECT id FROM _ax_seed
                UNION
                SELECT r.src_id FROM decl_refs r JOIN reach ON r.dst_id = reach.id
            )
            SELECT d.id
            FROM reach
            JOIN decls d ON d.id = reach.id
            WHERE d.provenance = 'compiled_snapshot' AND d.axioms_source = 'unknown'
              {affected}
            """
        )
        reached_ids = [int(row[0]) for row in cur.fetchall()]
        cur.close()
        for rid in reached_ids:
            mask_by_decl[rid] |= bit
    conn.execute("DROP TABLE IF EXISTS _ax_seed")
    if changed_declarations is not None:
        conn.execute("DROP TABLE _ax_affected")

    if not mask_by_decl:
        return

    json_cache: dict[int, tuple[str, str]] = {}
    updates: list[tuple[str, str, int]] = []
    for did, mask in mask_by_decl.items():
        cached = json_cache.get(mask)
        if cached is None:
            est = [ax for i, ax in enumerate(axiom_names) if (mask >> i) & 1]
            est_nonstd = [ax for ax in est if ax not in STANDARD_AXIOMS]
            cached = (json.dumps(est), json.dumps(est_nonstd))
            json_cache[mask] = cached
        updates.append((cached[0], cached[1], did))

    conn.executemany(
        """
        UPDATE decls
        SET estimated_axioms_json = ?,
            estimated_nonstandard_axioms_json = ?,
            estimated_axioms_source = 'graph_closure'
        WHERE id = ?
        """,
        updates,
    )


def build_or_refresh_index(args: argparse.Namespace) -> dict[str, Any]:
    db_path = Path(args.db).resolve()
    db_path.parent.mkdir(parents=True, exist_ok=True)
    # Serialize writers across planning, extraction and publication. A separate
    # SQLite reservation also works before the index's first atomic publication.
    with closing(sqlite3.connect(str(db_path) + ".writer-lock", timeout=30.0)) as writer:
        writer.execute("BEGIN IMMEDIATE")
        return _publish_index(args, db_path)


def _publish_index(args: argparse.Namespace, db_path: Path) -> dict[str, Any]:
    extractor_path = (
        Path(args.extractor).resolve()
        if args.extractor
        else Path(__file__).resolve().with_name("extract_lean_index.lean")
    )
    if not extractor_path.is_file():
        raise FileNotFoundError(f"extractor script not found: {extractor_path}")

    olean_roots = parse_named_roots(args.olean_root or [])
    source_roots = parse_named_roots(args.source_root or [])
    target_modules, catalogue_sha = _load_target_modules(
        getattr(args, "modules", None),
        getattr(args, "catalogue", None),
    )
    target_set: set[str] | None = set(target_modules) if target_modules is not None else None
    if target_set is not None:
        if args.full:
            raise ValueError("--modules/--catalogue cannot be combined with --full")
        if args.snapshot or args.graph:
            raise ValueError("--modules/--catalogue cannot be combined with --snapshot or --graph")
        if not db_path.exists():
            raise ValueError(f"--modules/--catalogue requires an existing index database: {db_path}")

    verified_filter: set[str] | None = None
    if args.verified_modules:
        verified_filter = {
            line.strip()
            for line in Path(args.verified_modules).read_text(encoding="utf-8").splitlines()
            if line.strip()
        }

    snapshot_data: dict[str, Any] | None = None
    manifest_path_str: str | None = None
    manifest_sha: str | None = None
    expected_file_stamps: dict[str, list[int] | None] = {}
    expected_source_stamps: dict[str, list[int]] = {}
    recorded_sources_by_mod: dict[str, Path] = {}
    baseline_graph_entries: list[dict[str, Any]] | None = None
    qualified_dependency_roots = []
    compact_members = set()

    if args.snapshot:
        snap_path = Path(args.snapshot).resolve()
        raw_bytes = snap_path.read_bytes()
        manifest_sha = sha256_bytes(raw_bytes)
        manifest_path_str = str(snap_path)
        snapshot_data = json.loads(raw_bytes.decode("utf-8"))

    lean_bin, lean_env, lean_version = resolve_lean_executable(args.lean, snapshot_data)
    if snapshot_data is not None:
        fields = snapshot_data.get("fields")
        is_compact_baseline = (
            isinstance(snapshot_data, dict)
            and snapshot_data.get("schema") == 1
            and isinstance(fields, list)
            and fields[:5]
            == [
                "module",
                "source_sha256",
                "olean_lake_hash",
                "depHash",
                "file_identities_source_olean_trace_hash",
            ]
        )
        if is_compact_baseline:
            if not olean_roots:
                raise ValueError("compact baseline snapshot requires at least one --olean-root")
            default_ol_pkg, default_ol_root = olean_roots[0]
            default_src_root = source_roots[0][1] if source_roots else None
            baseline_graph_entries = []
            groups = [(default_ol_pkg, default_ol_root, default_src_root, snapshot_data.get("modules", []))]
            project_root = default_src_root
            if project_root is None and default_ol_root.parts[-4:] == (".lake", "build", "lib", "lean"):
                project_root = default_ol_root.parents[3]
            for group in snapshot_data.get("dependencies", []):
                prefix = group["namespace"]
                src_root = dict(source_roots).get(prefix)
                if src_root is None and project_root is not None:
                    src_root = (project_root / group["package_root"]).resolve()
                obj_root = dict(olean_roots).get(prefix)
                if obj_root is None:
                    if src_root is None:
                        raise ValueError(f"{prefix}: supply its artifact root or the primary source root")
                    obj_root = src_root / ".lake/build/lib/lean"
                dep_rows = group["modules"]
                if any(not (r[0] == prefix or r[0].startswith(prefix + ".")) for r in dep_rows):
                    raise ValueError(f"{prefix}: qualified declaration outside dependency namespace")
                groups.append((prefix, obj_root, src_root, dep_rows))
                qualified_dependency_roots.append(obj_root)
            for package_name, obj_root, src_root, module_rows in groups:
                for row in module_rows:
                    if not (isinstance(row, list) and len(row) >= 5):
                        raise ValueError("invalid compact module row")
                    mname = str(row[0])
                    if mname in compact_members:
                        raise ValueError(f"{mname}: duplicate qualified module")
                    compact_members.add(mname)
                    relative = module_file(mname, ".olean")
                    obj_p = (obj_root / relative).resolve()
                    src_p = (
                        (src_root / relative.with_suffix(".lean")).resolve()
                        if src_root is not None
                        else None
                    )
                    idents = row[4]
                    if isinstance(idents, list) and len(idents) >= 2:
                        if isinstance(idents[0], list):
                            expected_source_stamps[mname] = list(idents[0])
                        if isinstance(idents[1], list):
                            expected_file_stamps[str(obj_p)] = list(idents[1])
                        for suffix, ident in zip((".trace", ".olean.hash"), idents[2:4]):
                            if isinstance(ident, list):
                                expected_file_stamps[str(obj_p.with_suffix(suffix))] = ident
                    if fields[5:6] == ["artifact_facets"]:
                        if len(row) <= 5 or not isinstance(row[5], dict):
                            raise ValueError(f"{mname}: missing artifact facet table")
                        for suffix in ("olean.server", "olean.private", "ir.sig", "ir"):
                            facet = row[5].get(suffix)
                            if facet is not None:
                                if not isinstance(facet, list) or len(facet) != 2 or not isinstance(facet[1], list):
                                    raise ValueError(f"{mname}: invalid {suffix} facet identity")
                                expected_file_stamps[str(obj_p.with_suffix("." + suffix))] = facet[1]
                            elif suffix.startswith("olean."):
                                # The extractor also observes the absence of these two parts.
                                expected_file_stamps[str(obj_p.with_suffix("." + suffix))] = None
                    if src_p is not None and (verified_filter is None or mname in verified_filter):
                        recorded_sources_by_mod[mname] = src_p
                    baseline_graph_entries.append({
                        "name": mname,
                        "package": package_name,
                        "object": str(obj_p),
                        "relative": relative.as_posix(),
                        "source": str(src_p) if src_p is not None else None,
                        "expected_olean_hash": row[2],
                        "expected_dep_hash": row[3],
                    })
        else:
            for frow in snapshot_data.get("files", []):
                ident = frow.get("identity")
                if ident is None:
                    continue
                if "root" in frow:
                    full = str((Path(frow["root"]) / frow["path"]).resolve())
                else:
                    full = str((snap_path.parent / "objects" / frow["path"]).resolve())
                expected_file_stamps[full] = list(ident)
            saved = snapshot_data.get("sources", [])
            relatives = [Path(row["copy"]).relative_to(row["root"]) for row in saved]
            for srow, mname in zip(saved, names_for_files(relatives, lean_bin, lean_env), strict=True):
                src_p = Path(srow["source"])
                if verified_filter is None or mname in verified_filter:
                    recorded_sources_by_mod[mname] = src_p

    graph_entries: list[dict[str, Any]] = []
    graph_snapshot_id: str | None = None
    if args.graph:
        gpath = Path(args.graph).resolve()
        gbytes = gpath.read_bytes()
        if manifest_sha is None:
            manifest_sha = sha256_bytes(gbytes)
            manifest_path_str = str(gpath)
        gdata = json.loads(gbytes.decode("utf-8"))
        if isinstance(gdata, list):
            graph_entries = gdata
        elif isinstance(gdata, dict):
            graph_entries = list(gdata.get("modules", []))
            graph_snapshot_id = gdata.get("snapshot_id")
        else:
            raise ValueError(f"unsupported graph JSON structure in {gpath}")
    elif baseline_graph_entries is not None:
        graph_entries = baseline_graph_entries
    elif snapshot_data is not None:
        graph_entries = list(snapshot_data.get("modules", []))

    external_axioms = load_axiom_audit(Path(args.axiom_audit).resolve() if args.axiom_audit else None)

    # Discover ALL providers (compiled and source) without silently collapsing duplicates.
    compiled_candidates: dict[str, list[dict[str, Any]]] = defaultdict(list)
    source_candidates: dict[str, list[dict[str, Any]]] = defaultdict(list)

    # 1) Graph / snapshot entries
    for entry in graph_entries:
        mname = str(entry["name"])
        if verified_filter is not None and mname not in verified_filter:
            continue
        obj_path = Path(entry["object"]).resolve()
        rel_path = entry.get("relative") or module_file(mname, ".olean").as_posix()
        pkg = entry.get("package") or infer_package_from_path(obj_path, olean_roots)
        src_path = Path(entry["source"]).resolve() if entry.get("source") else recorded_sources_by_mod.get(mname)
        compiled_candidates[mname].append({
            "name": mname,
            "package": pkg,
            "object": obj_path,
            "relative": str(rel_path),
            "source": src_path,
            "entry": entry,
            "origin": "graph_or_snapshot",
        })

    # 2) Direct `--olean-root` scans (O(|target_modules|) direct probes in targeted mode)
    if target_modules is not None:
        for mname in target_modules:
            if verified_filter is not None and mname not in verified_filter:
                continue
            rel_ol = module_file(mname, ".olean")
            for pkg, root in olean_roots:
                olean = root / rel_ol
                if not olean.is_file():
                    continue
                rp = olean.resolve()
                if any(c["object"] == rp for c in compiled_candidates[mname]):
                    continue
                compiled_candidates[mname].append({
                    "name": mname,
                    "package": pkg,
                    "object": rp,
                    "relative": rel_ol.as_posix(),
                    "source": None,
                    "entry": None,
                    "origin": f"olean_root:{pkg}",
                })
            rel_src = module_file(mname, ".lean")
            for pkg, root in source_roots:
                src = root / rel_src
                if not src.is_file():
                    continue
                rp = src.resolve()
                if any(c["source"] == rp for c in source_candidates[mname]):
                    continue
                source_candidates[mname].append({
                    "name": mname,
                    "package": pkg,
                    "source": rp,
                    "relative": rel_src.as_posix(),
                    "origin": f"source_root:{pkg}",
                })
    else:
        for pkg, root in olean_roots:
            if not root.exists():
                continue
            relatives = sorted(file.relative_to(root) for file in root.rglob("*.olean"))
            for rel, mname in zip(relatives, names_for_files(relatives, lean_bin, lean_env), strict=True):
                olean = root / rel
                if verified_filter is not None and mname not in verified_filter:
                    continue
                rp = olean.resolve()
                # Avoid duplicating the exact same resolved file already in graph_entries
                if any(c["object"] == rp for c in compiled_candidates[mname]):
                    continue
                compiled_candidates[mname].append({
                    "name": mname,
                    "package": pkg,
                    "object": rp,
                    "relative": rel.as_posix(),
                    "source": None,
                    "entry": None,
                    "origin": f"olean_root:{pkg}",
                })

        # 3) `--source-root` scans
        for pkg, root in source_roots:
            if not root.exists():
                continue
            relatives = sorted(file.relative_to(root) for file in saved_lean_sources(root))
            for rel, mname in zip(relatives, names_for_files(relatives, lean_bin, lean_env), strict=True):
                src = root / rel
                if verified_filter is not None and mname not in verified_filter:
                    continue
                rp = src.resolve()
                if any(c["source"] == rp for c in source_candidates[mname]):
                    continue
                source_candidates[mname].append({
                    "name": mname,
                    "package": pkg,
                    "source": rp,
                    "relative": rel.as_posix(),
                    "origin": f"source_root:{pkg}",
                })

    all_module_names = sorted(set(compiled_candidates) | set(source_candidates) | set(recorded_sources_by_mod))

    # Decide whether to use atomic staging rebuild (fresh DB, --full, or schema upgrade) vs incremental delta refresh.
    use_staging = bool(args.full) or not db_path.exists()
    prev_modules: dict[str, sqlite3.Row] = {}
    prev_snapshot_id: str | None = None
    if not use_staging:
        probe_conn = connect_db(db_path, readonly=True)
        try:
            sv = probe_conn.execute("SELECT value FROM meta WHERE key = 'schema_version'").fetchone()
            if sv is None or str(sv["value"]) != str(SCHEMA_VERSION):
                if target_set is not None:
                    raise ValueError(f"--modules/--catalogue requires schema v{SCHEMA_VERSION} database: {db_path}")
                use_staging = True
            else:
                snap_row = probe_conn.execute("SELECT value FROM meta WHERE key = 'active_snapshot_id'").fetchone()
                prev_snapshot_id = str(snap_row["value"]) if snap_row is not None else None
                if target_modules is not None:
                    for mname in target_modules:
                        row = probe_conn.execute("SELECT * FROM modules WHERE module_name = ?", (mname,)).fetchone()
                        if row is not None:
                            prev_modules[row["module_name"]] = row
                else:
                    for row in probe_conn.execute("SELECT * FROM modules"):
                        prev_modules[row["module_name"]] = row
        except sqlite3.OperationalError:
            if target_set is not None:
                raise ValueError(f"--modules/--catalogue could not read existing database schema: {db_path}")
            use_staging = True
        finally:
            probe_conn.close()

    # Build provider records & decide which compiled modules need extraction.
    provider_rows: list[dict[str, Any]] = []
    module_plan: dict[str, dict[str, Any]] = {}
    to_extract: list[dict[str, Any]] = []
    reused_modules: set[str] = set()
    observed_inputs: dict[str, dict[Path, list[int] | None]] = {}

    for mname in all_module_names:
        observed: dict[Path, list[int] | None] = {}
        observed_inputs[mname] = observed
        cands = compiled_candidates.get(mname, [])
        scands = source_candidates.get(mname, [])
        has_dup_compiled = len(cands) > 1
        has_dup_source = len(scands) > 1
        has_dup = has_dup_compiled or has_dup_source

        selected_compiled = cands[0] if cands else None
        selected_source: Path | None = None
        selected_pkg: str | None = None

        if selected_compiled is not None:
            selected_pkg = selected_compiled["package"]
            if selected_compiled["source"] is not None:
                selected_source = selected_compiled["source"]
            elif scands:
                selected_source = scands[0]["source"]
                if selected_pkg is None:
                    selected_pkg = scands[0]["package"]
        elif scands:
            selected_source = scands[0]["source"]
            selected_pkg = scands[0]["package"]
        elif mname in recorded_sources_by_mod:
            selected_source = recorded_sources_by_mod[mname]

        src_stamp = None
        if selected_source is not None:
            src_stamp = stamp_path(selected_source)
            observed[selected_source] = src_stamp

        for idx, c in enumerate(cands):
            provider_rows.append({
                "module_name": mname,
                "provider_kind": "compiled",
                "package": c["package"],
                "object_path": str(c["object"]),
                "source_path": str(c["source"]) if c["source"] else None,
                "stamp_json": json.dumps(stamp_path(c["object"])),
                "is_selected": 1 if idx == 0 else 0,
                "is_duplicate": 1 if has_dup_compiled else 0,
                "reason": "duplicate_compiled_provider" if has_dup_compiled else c["origin"],
            })
        for idx, s in enumerate(scands):
            provider_rows.append({
                "module_name": mname,
                "provider_kind": "source",
                "package": s["package"],
                "object_path": None,
                "source_path": str(s["source"]),
                "stamp_json": json.dumps(stamp_path(s["source"])),
                "is_selected": 1 if idx == 0 else 0,
                "is_duplicate": 1 if has_dup_source else 0,
                "reason": "duplicate_source_provider" if has_dup_source else s["origin"],
            })

        if selected_compiled is not None:
            olean = selected_compiled["object"]
            srv = Path(str(olean) + ".server")
            prv = Path(str(olean) + ".private")
            ol_stamp = stamp_path(olean)
            srv_stamp = stamp_path(srv)
            prv_stamp = stamp_path(prv)
            observed.update({olean: ol_stamp, srv: srv_stamp, prv: prv_stamp})

            expected_ol = expected_file_stamps.get(str(olean))
            expected_src = expected_source_stamps.get(mname)
            source_missing = selected_source is not None and src_stamp is None
            olean_missing = ol_stamp is None
            olean_displaced = (expected_ol is not None and ol_stamp != expected_ol)
            part_displaced = any(
                str(path) in expected_file_stamps and expected_file_stamps[str(path)] != observed
                for path, observed in ((srv, srv_stamp), (prv, prv_stamp))
            )
            trace_displaced = False
            for suffix in (".trace", ".olean.hash", ".ir.sig", ".ir"):
                path = olean.with_suffix(suffix)
                # The trace reader observes missing files as well as present ones.
                if suffix in (".trace", ".olean.hash") or str(path) in expected_file_stamps:
                    observed[path] = stamp_path(path)
                if str(path) in expected_file_stamps and observed[path] != expected_file_stamps[str(path)]:
                    part_displaced = True
                    if suffix in (".trace", ".olean.hash"):
                        trace_displaced = True
            source_displaced = (expected_src is not None and src_stamp != expected_src)
            source_newer = bool(
                ol_stamp is not None and src_stamp is not None and src_stamp[3] > ol_stamp[3]
            )
            # When a verified baseline snapshot explicitly matches BOTH source and olean identities,
            # a cached Lake replay may legitimately have src_mtime > olean_mtime without staleness.
            baseline_confirmed = (
                expected_ol is not None
                and expected_src is not None
                and not olean_displaced
                and not source_displaced
            )

            if olean_missing:
                if selected_source is not None and src_stamp is not None:
                    cov_state = "source_only"
                else:
                    cov_state = "stale_compiled"
            elif has_dup_compiled:
                cov_state = "duplicate_provider"
            elif olean_displaced or part_displaced or source_displaced or (source_newer and not baseline_confirmed):
                cov_state = "stale_compiled"
            elif source_missing:
                cov_state = "deleted_source"
            elif baseline_graph_entries is not None and mname not in compact_members:
                cov_state = "outside_qualified_snapshot"
            else:
                cov_state = "compiled"

            trace_status, olean_hash, trace_inputs = read_lake_trace(olean, expected_ol or ol_stamp)
            entry = selected_compiled["entry"]
            if entry and isinstance(entry.get("lakeInputs"), list):
                lake_inputs = [
                    {
                        "label": str(row.get("label", "")),
                        "facet": row.get("facet"),
                        "provider": row.get("provider") or (
                            IMPORT_FACET_RE.fullmatch(str(row.get("label", ""))).group(1)
                            if IMPORT_FACET_RE.fullmatch(str(row.get("label", "")))
                            else None
                        ),
                        "digest": row.get("digest"),
                        "path": row.get("path"),
                    }
                    for row in entry["lakeInputs"]
                    if isinstance(row, dict)
                ]
                explicit_trace_status = entry.get("lakeTraceStatus")
                if isinstance(explicit_trace_status, str) and explicit_trace_status:
                    trace_status = explicit_trace_status
                elif trace_status == "unavailable_trace" and lake_inputs:
                    trace_status = "matched_trace"
            else:
                lake_inputs = trace_inputs
            if trace_displaced:
                trace_status = "displaced"

            module_plan[mname] = {
                "mode": "source_only" if (olean_missing and selected_source is not None and src_stamp is not None) else ("missing" if olean_missing else "compiled"),
                "package": selected_pkg,
                "source_path": selected_source,
                "object_path": olean if not olean_missing else None,
                "relative_path": selected_compiled["relative"],
                "coverage_state": cov_state,
                "has_duplicate_provider": 1 if has_dup else 0,
                "source_newer_than_olean": 1 if source_newer else 0,
                "olean_stamp": ol_stamp,
                "server_stamp": srv_stamp,
                "private_stamp": prv_stamp,
                "source_stamp": src_stamp,
                "olean_hash": olean_hash,
                "trace_status": trace_status,
                "lake_inputs": lake_inputs,
                "graph_entry": entry,
            }

            if module_plan[mname]["mode"] == "compiled":
                prev = prev_modules.get(mname)
                can_reuse = (
                    not use_staging
                    and not args.check_axioms
                    and not external_axioms
                    and prev is not None
                    and prev["object_path"] == str(olean)
                    and prev["olean_stamp_json"] == json.dumps(ol_stamp)
                    and prev["server_stamp_json"] == json.dumps(srv_stamp)
                    and prev["private_stamp_json"] == json.dumps(prv_stamp)
                    and prev["coverage_state"] in ("compiled", "stale_compiled", "deleted_source", "duplicate_provider", "outside_qualified_snapshot")
                )
                if can_reuse:
                    reused_modules.add(mname)
                else:
                    to_extract.append({
                        "name": mname,
                        "olean": str(olean),
                        "oleanServer": str(srv) if srv_stamp is not None else None,
                        "oleanPrivate": str(prv) if prv_stamp is not None else None,
                    })
        else:
            cov_state = (
                "duplicate_provider"
                if has_dup_source
                else ("deleted_source" if src_stamp is None else "source_only")
            )
            module_plan[mname] = {
                "mode": "missing" if src_stamp is None else "source_only",
                "package": selected_pkg,
                "source_path": selected_source,
                "object_path": None,
                "relative_path": scands[0]["relative"] if scands else None,
                "coverage_state": cov_state,
                "has_duplicate_provider": 1 if has_dup else 0,
                "source_newer_than_olean": 0,
                "olean_stamp": None,
                "server_stamp": None,
                "private_stamp": None,
                "source_stamp": src_stamp,
                "olean_hash": None,
                "trace_status": "unavailable_trace",
                "lake_inputs": [],
                "graph_entry": None,
            }

    lean_path_roots = list(dict.fromkeys([r for _, r in olean_roots] + qualified_dependency_roots))
    if snapshot_data and args.snapshot:
        obj_dir = Path(args.snapshot).resolve().parent / "objects"
        if obj_dir.is_dir():
            lean_path_roots.append(obj_dir)

    captured_at = (
        snapshot_data.get("captured_at")
        if snapshot_data and snapshot_data.get("captured_at")
        else datetime.now(timezone.utc).isoformat()
    )
    generated_snapshot_id = False
    if args.snapshot_id:
        snapshot_id = args.snapshot_id
    elif graph_snapshot_id:
        snapshot_id = str(graph_snapshot_id)
    elif manifest_sha is not None and not olean_roots and not source_roots:
        snapshot_id = manifest_sha
    else:
        generated_snapshot_id = True
        fp_hasher = sha256()
        if target_modules is not None:
            fp_hasher.update(b"partial-v1:")
            fp_hasher.update((prev_snapshot_id or "").encode("utf-8"))
        fp_hasher.update(lean_version.encode("utf-8"))
        if manifest_sha:
            fp_hasher.update(manifest_sha.encode("utf-8"))
        for mname in all_module_names:
            p = module_plan[mname]
            fp_hasher.update(
                json.dumps(
                    [mname, p["coverage_state"], p["olean_stamp"], p["server_stamp"],
                     p["private_stamp"], p["source_stamp"], p["trace_status"], p["olean_hash"], p["lake_inputs"]],
                    separators=(",", ":"),
                    sort_keys=True,
                ).encode("utf-8")
            )
        if target_modules is not None:
            for mname in sorted(set(prev_modules) - set(all_module_names)):
                fp_hasher.update(json.dumps(["deleted", mname], separators=(",", ":")).encode("utf-8"))
        snapshot_id = fp_hasher.hexdigest()

    lake_freshness = snapshot_data.get("lake_freshness") if snapshot_data else None
    jobs = max(1, int(getattr(args, "jobs", 4) or 1))
    deferred_enoent: list[str] = []

    def _insert_compiled_module(
        conn: sqlite3.Connection,
        mname: str,
        plan: dict[str, Any],
        ext: dict[str, Any],
        intern_sym,
        *,
        clear_existing_refs: bool = False,
        fts_deleted_ids: set[int] | None = None,
    ) -> None:
        mod_system = bool(ext["moduleSystem"])
        graph_entry = plan["graph_entry"]
        if graph_entry and graph_entry.get("importEdges"):
            _, mod_import_edges = normalize_import_edges(graph_entry, mod_system)
        else:
            _, mod_import_edges = normalize_import_edges(ext, mod_system)

        trace_by_provider: dict[str, tuple[str | None, str | None]] = {}
        lake_rows = []
        for idx_li, li in enumerate(plan["lake_inputs"]):
            lake_rows.append((
                mname,
                idx_li,
                li["label"],
                li.get("facet"),
                li.get("provider"),
                li.get("digest"),
                li.get("path"),
            ))
            if li.get("provider") and li.get("facet"):
                trace_by_provider[str(li["provider"])] = (li["facet"], li.get("digest"))

        imp_rows = []
        for edge in mod_import_edges:
            prov = str(edge["module"])
            tfacet, tdig = trace_by_provider.get(prov, (None, None))
            imp_rows.append((
                mname,
                prov,
                int(edge["order"]),
                1 if edge["isExported"] else 0,
                1 if edge["isMeta"] else 0,
                1 if edge["importAll"] else 0,
                tfacet,
                tdig,
            ))

        decl_rows = []
        ref_rows = []
        pub_cnt = 0
        priv_cnt = 0
        gen_cnt = 0
        nonstd_cnt = 0
        sorry_cnt = 0
        for raw_d in ext.get("decls", []):
            dname = str(raw_d["name"])
            did = intern_sym(dname)
            checked = external_axioms.get(dname)
            if checked is None and raw_d.get("checkedAxioms") is not None:
                checked = sorted({str(a) for a in raw_d["checkedAxioms"]})
            exported = (
                sorted({str(a) for a in raw_d["exportedAxioms"]})
                if raw_d.get("exportedAxioms") is not None
                else None
            )
            if checked is not None:
                verified_axioms: list[str] | None = checked
                axioms_source = "checked_collect"
            elif exported is not None:
                verified_axioms = exported
                axioms_source = "exported_ext"
            else:
                verified_axioms = None
                axioms_source = "unknown"

            nonstd = (
                [a for a in verified_axioms if a not in STANDARD_AXIOMS]
                if verified_axioms is not None
                else None
            )
            has_nonstd = (1 if nonstd else 0) if nonstd is not None else None
            is_priv = 1 if raw_d.get("isPrivate") else 0
            is_gen = 1 if raw_d.get("isGenerated") else 0
            is_sorry = 1 if raw_d.get("isSorry") else 0
            if is_gen:
                gen_cnt += 1
            elif is_priv:
                priv_cnt += 1
            else:
                pub_cnt += 1
            if has_nonstd == 1:
                nonstd_cnt += 1
            if is_sorry == 1:
                sorry_cnt += 1
            rng = raw_d.get("range")
            srng = raw_d.get("selectionRange")
            decl_rows.append((
                did,
                dname,
                str(raw_d["userName"]),
                mname,
                "compiled_snapshot",
                str(raw_d.get("kernelKind") or "unknown"),
                str(raw_d.get("declKind") or "unknown"),
                str(raw_d.get("visibility") or "unknown"),
                1 if raw_d.get("inPublicOlean") else 0,
                1 if raw_d.get("isExposed") else 0,
                1 if raw_d.get("isProtected") else 0,
                is_priv,
                1 if raw_d.get("isMeta") else 0,
                is_gen,
                is_sorry,
                raw_d.get("headConst") or None,
                raw_d.get("binderCount"),
                json.dumps(raw_d.get("levelParams", [])),
                raw_d.get("typeSummary") or None,
                rng[0] if rng else None,
                rng[1] if rng else None,
                rng[2] if rng else None,
                rng[3] if rng else None,
                srng[0] if srng else None,
                srng[1] if srng else None,
                srng[2] if srng else None,
                srng[3] if srng else None,
                json.dumps(verified_axioms) if verified_axioms is not None else None,
                json.dumps(nonstd) if nonstd is not None else None,
                axioms_source,
                has_nonstd,
                None,
                None,
                None,
            ))
            for ref in raw_d.get("typeRefs", []):
                rstr = str(ref)
                if rstr != dname:
                    ref_rows.append((did, intern_sym(rstr), 0))
            for ref in raw_d.get("valueRefs", []):
                rstr = str(ref)
                if rstr != dname:
                    ref_rows.append((did, intern_sym(rstr), 1))

        conn.execute(
            """
            INSERT OR REPLACE INTO modules (
                module_name, package, source_path, object_path, relative_path,
                module_system, coverage_state, has_duplicate_provider, source_newer_than_olean,
                olean_stamp_json, server_stamp_json, private_stamp_json, source_stamp_json,
                olean_hash, trace_status, decl_count, public_decl_count, private_decl_count,
                generated_decl_count, nonstandard_axiom_decls, sorry_decls, snapshot_id
            ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
            """,
            (
                mname,
                plan["package"],
                str(plan["source_path"]) if plan["source_path"] else None,
                str(plan["object_path"]) if plan["object_path"] else None,
                plan["relative_path"],
                1 if mod_system else 0,
                plan["coverage_state"],
                plan["has_duplicate_provider"],
                plan["source_newer_than_olean"],
                json.dumps(plan["olean_stamp"]),
                json.dumps(plan["server_stamp"]),
                json.dumps(plan["private_stamp"]),
                json.dumps(plan["source_stamp"]),
                plan["olean_hash"],
                plan["trace_status"],
                len(decl_rows),
                pub_cnt,
                priv_cnt,
                gen_cnt,
                nonstd_cnt,
                sorry_cnt,
                snapshot_id,
            ),
        )
        if lake_rows:
            conn.executemany(
                """
                INSERT INTO module_lake_inputs (
                    module_name, input_order, label, facet, provider, digest, input_path
                ) VALUES (?,?,?,?,?,?,?)
                """,
                lake_rows,
            )
        if imp_rows:
            conn.executemany(
                """
                INSERT OR REPLACE INTO module_imports (
                    importer, provider, import_order, is_public, is_meta, import_all,
                    trace_facet, trace_fingerprint
                ) VALUES (?,?,?,?,?,?,?,?)
                """,
                imp_rows,
            )
        if decl_rows:
            if clear_existing_refs:
                if fts_deleted_ids is not None:
                    # If a declaration moves across modules (including in targeted --modules
                    # mode) or duplicates a symbol and flips is_generated 0 -> 1, capture its
                    # existing non-generated rowid before INSERT OR REPLACE overwrites it.
                    incoming_gen_ids = [row[0] for row in decl_rows if row[13] == 1]
                    for i in range(0, len(incoming_gen_ids), 900):
                        chunk = incoming_gen_ids[i : i + 900]
                        placeholders = ",".join("?" for _ in chunk)
                        fts_deleted_ids.update(
                            int(r[0])
                            for r in conn.execute(
                                f"SELECT id FROM decls WHERE id IN ({placeholders}) AND is_generated = 0",
                                chunk,
                            )
                        )
                conn.executemany(
                    "DELETE FROM decl_refs WHERE src_id = ?",
                    [(row[0],) for row in decl_rows],
                )
            conn.executemany(
                """
                INSERT OR REPLACE INTO decls (
                    id, decl_name, user_name, module_name, provenance, kernel_kind, decl_kind,
                    visibility, in_public_olean, is_exposed, is_protected, is_private,
                    is_meta, is_generated, is_sorry, head_const, binder_count,
                    level_params_json, type_summary, start_line, start_col, end_line, end_col,
                    sel_start_line, sel_start_col, sel_end_line, sel_end_col,
                    axioms_json, nonstandard_axioms_json, axioms_source, has_nonstandard_axioms,
                    estimated_axioms_json, estimated_nonstandard_axioms_json, estimated_axioms_source
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                decl_rows,
            )
        if ref_rows:
            conn.executemany(
                "INSERT OR IGNORE INTO decl_refs (src_id, dst_id, ref_kind) VALUES (?,?,?)",
                ref_rows,
            )

    unavailable_sources: set[str] = set()

    def _insert_noncompiled_module(
        conn: sqlite3.Connection,
        mname: str,
        plan: dict[str, Any],
        intern_sym,
    ) -> None:
        mod_system = False
        mod_import_edges: list[dict[str, Any]] = []
        decl_rows = []
        pub_cnt = 0
        priv_cnt = 0

        scanned = None
        if plan["mode"] == "source_only" and plan["source_path"] is not None:
            try:
                scanned = scan_source_only_file(mname, plan["source_path"])
            except FileNotFoundError:
                if not args.allow_displaced:
                    raise
                unavailable_sources.add(mname)
        if scanned is not None:
            mod_system = bool(scanned["moduleSystem"])
            mod_import_edges = scanned["importEdges"]
            for raw_d in scanned["decls"]:
                dname = str(raw_d["name"])
                did = intern_sym(dname)
                is_priv = 1 if raw_d.get("isPrivate") else 0
                if is_priv:
                    priv_cnt += 1
                else:
                    pub_cnt += 1
                rng = raw_d.get("range")
                decl_rows.append((
                    did,
                    dname,
                    str(raw_d["userName"]),
                    mname,
                    "source_only",
                    str(raw_d.get("kernelKind") or "unknown"),
                    str(raw_d.get("declKind") or "unknown"),
                    str(raw_d.get("visibility") or "unknown"),
                    0,
                    None,
                    1 if raw_d.get("isProtected") else 0,
                    is_priv,
                    1 if raw_d.get("isMeta") else 0,
                    0,
                    None,
                    None,
                    None,
                    None,
                    raw_d.get("typeSummary"),
                    rng[0] if rng else None,
                    rng[1] if rng else None,
                    rng[2] if rng else None,
                    rng[3] if rng else None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    None,
                    "unknown",
                    None,
                    None,
                    None,
                    None,
                ))
        elif mname not in unavailable_sources:
            graph_entry = plan["graph_entry"]
            if graph_entry:
                mod_system = bool(graph_entry.get("moduleSystem", False))
                _, mod_import_edges = normalize_import_edges(graph_entry, mod_system)

        conn.execute(
            """
            INSERT OR REPLACE INTO modules (
                module_name, package, source_path, object_path, relative_path,
                module_system, coverage_state, has_duplicate_provider, source_newer_than_olean,
                olean_stamp_json, server_stamp_json, private_stamp_json, source_stamp_json,
                olean_hash, trace_status, decl_count, public_decl_count, private_decl_count,
                generated_decl_count, nonstandard_axiom_decls, sorry_decls, snapshot_id
            ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
            """,
            (
                mname,
                plan["package"],
                str(plan["source_path"]) if plan["source_path"] else None,
                str(plan["object_path"]) if plan["object_path"] else None,
                plan["relative_path"],
                1 if mod_system else 0,
                plan["coverage_state"],
                plan["has_duplicate_provider"],
                plan["source_newer_than_olean"],
                json.dumps(plan["olean_stamp"]),
                json.dumps(plan["server_stamp"]),
                json.dumps(plan["private_stamp"]),
                json.dumps(plan["source_stamp"]),
                plan["olean_hash"],
                plan["trace_status"],
                len(decl_rows),
                pub_cnt,
                priv_cnt,
                0,
                0,
                0,
                snapshot_id,
            ),
        )
        if mod_import_edges:
            conn.executemany(
                """
                INSERT OR REPLACE INTO module_imports (
                    importer, provider, import_order, is_public, is_meta, import_all,
                    trace_facet, trace_fingerprint
                ) VALUES (?,?,?,?,?,?,?,?)
                """,
                [
                    (
                        mname,
                        str(edge["module"]),
                        int(edge["order"]),
                        1 if edge["isExported"] else 0,
                        1 if edge["isMeta"] else 0,
                        1 if edge["importAll"] else 0,
                        None,
                        None,
                    )
                    for edge in mod_import_edges
                ],
            )
        if decl_rows:
            # Compiled declarations always win over source-only names on collision.
            conn.executemany(
                """
                INSERT OR IGNORE INTO decls (
                    id, decl_name, user_name, module_name, provenance, kernel_kind, decl_kind,
                    visibility, in_public_olean, is_exposed, is_protected, is_private,
                    is_meta, is_generated, is_sorry, head_const, binder_count,
                    level_params_json, type_summary, start_line, start_col, end_line, end_col,
                    sel_start_line, sel_start_col, sel_end_line, sel_end_col,
                    axioms_json, nonstandard_axioms_json, axioms_source, has_nonstandard_axioms,
                    estimated_axioms_json, estimated_nonstandard_axioms_json, estimated_axioms_source
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                decl_rows,
            )

    def validate_publication(
        conn: sqlite3.Connection,
        *,
        deferred_set: set[str] | None = None,
        fts_deleted_ids: set[int] | None = None,
        fts_upsert_modules: set[str] | None = None,
    ) -> None:
        # All reads, including reused declarations and source-only scans, have
        # finished. Agreement with the identities from before extraction gives
        # the selected inputs a common snapshot across streaming batches.
        nonlocal snapshot_id
        displaced = []
        def_set = deferred_set or set()
        for name, inputs in observed_inputs.items():
            changes = []
            for path, identity in inputs.items():
                current = stamp_path(path)
                if current != identity:
                    if not args.allow_displaced:
                        raise RuntimeError(f"{name}: index input changed during publication: {path}")
                    changes.append((str(path), current))
            if name in unavailable_sources:
                changes.append((str(module_plan[name]["source_path"]), None))
            if name in def_set:
                changes.append(("deferred_enoent", None))
            if not changes:
                continue
            displaced.append((name, changes))
            if module_plan[name]["mode"] == "compiled":
                prev_row = prev_modules.get(name)
                if name in def_set and prev_row is not None and prev_row["object_path"] is None:
                    conn.execute(
                        "UPDATE modules SET coverage_state = 'source_only', trace_status = 'displaced' "
                        "WHERE module_name = ?",
                        (name,),
                    )
                else:
                    conn.execute("UPDATE modules SET coverage_state = 'stale_compiled', trace_status = 'displaced' "
                                 "WHERE module_name = ?", (name,))
            else:
                if fts_deleted_ids is not None:
                    fts_deleted_ids.update(
                        int(row[0])
                        for row in conn.execute(
                            "SELECT id FROM decls WHERE module_name = ? AND provenance = 'source_only' AND is_generated = 0",
                            (name,),
                        )
                    )
                if fts_upsert_modules is not None:
                    fts_upsert_modules.discard(name)
                # Withhold provisional text and headers until the next stable read.
                conn.execute("DELETE FROM decls WHERE module_name = ? AND provenance = 'source_only'", (name,))
                conn.execute("DELETE FROM module_imports WHERE importer = ?", (name,))
                conn.execute("""
                    UPDATE modules SET trace_status = 'displaced', decl_count = 0,
                        public_decl_count = 0, private_decl_count = 0
                    WHERE module_name = ?
                """, (name,))
        if displaced and generated_snapshot_id:
            revised_id = sha256_bytes(json.dumps([snapshot_id, displaced], separators=(",", ":")).encode())
            conn.execute("UPDATE modules SET snapshot_id = ? WHERE snapshot_id = ?", (revised_id, snapshot_id))
            snapshot_id = revised_id

    if use_staging:
        db_path.parent.mkdir(parents=True, exist_ok=True)
        staging_path = db_path.with_name(f".{db_path.name}.building.{os.getpid()}")
        for p in (staging_path, Path(str(staging_path) + "-wal"), Path(str(staging_path) + "-shm")):
            p.unlink(missing_ok=True)
        sconn = sqlite3.connect(staging_path, timeout=30.0, isolation_level=None)
        sconn.row_factory = sqlite3.Row
        try:
            sconn.execute("PRAGMA journal_mode = OFF")
            sconn.execute("PRAGMA synchronous = OFF")
            sconn.execute("PRAGMA temp_store = MEMORY")
            sconn.execute("PRAGMA cache_size = -131072")
            init_schema(sconn, create_indexes=False)

            sym_cache: dict[str, int] = {}
            new_syms: list[tuple[int, str]] = []
            next_sym_id = 1

            def intern_sym(name: str) -> int:
                nonlocal next_sym_id
                sid = sym_cache.get(name)
                if sid is None:
                    sid = next_sym_id
                    next_sym_id += 1
                    sym_cache[name] = sid
                    new_syms.append((sid, name))
                return sid

            def flush_syms() -> None:
                if new_syms:
                    sconn.executemany("INSERT INTO symbols (id, name) VALUES (?,?)", new_syms)
                    new_syms.clear()

            sconn.execute("BEGIN")
            # 1) Stream compiled batches straight into staging DB (O(batch) RAM).
            extracted_ok_staging: list[str] = []
            for batch_specs, batch_ext in iter_extractor_batches(
                lean_bin,
                lean_env,
                extractor_path,
                to_extract,
                batch_size=args.batch_size,
                check_axioms=bool(args.check_axioms),
                lean_path_roots=lean_path_roots,
                jobs=jobs,
                allow_displaced=bool(args.allow_displaced),
                deferred_enoent=deferred_enoent,
            ):
                for spec in batch_specs:
                    mname = spec["name"]
                    ext = batch_ext.get(mname)
                    if ext is None:
                        raise RuntimeError(f"missing extractor output for compiled module {mname}")
                    _insert_compiled_module(sconn, mname, module_plan[mname], ext, intern_sym)
                    extracted_ok_staging.append(mname)
                flush_syms()

            deferred_set_staging = set(deferred_enoent)
            for mname in sorted(deferred_set_staging):
                plan = module_plan[mname]
                plan["mode"] = "missing"
                plan["object_path"] = None
                plan["olean_stamp"] = None
                plan["server_stamp"] = None
                plan["private_stamp"] = None
                plan["coverage_state"] = "stale_compiled"
                plan["trace_status"] = "displaced"

            # 2) Non-compiled modules (source_only / missing / deferred ENOENT)
            for mname in all_module_names:
                if module_plan[mname]["mode"] != "compiled":
                    _insert_noncompiled_module(sconn, mname, module_plan[mname], intern_sym)
            flush_syms()

            # 3) Providers
            if provider_rows:
                sconn.executemany(
                    """
                    INSERT INTO module_providers (
                        module_name, provider_kind, package, object_path, source_path,
                        stamp_json, is_selected, is_duplicate, reason
                    ) VALUES (
                        :module_name, :provider_kind, :package, :object_path, :source_path,
                        :stamp_json, :is_selected, :is_duplicate, :reason
                    )
                    """,
                    provider_rows,
                )

            # 4) Build secondary indexes once after bulk load and compute axiom estimates.
            sconn.execute("COMMIT")
            sconn.executescript(SECONDARY_INDEXES_SQL)
            sconn.execute("BEGIN")
            compute_graph_axiom_estimates_sql(sconn)

            validate_publication(sconn, deferred_set=deferred_set_staging)
            total_mods = int(sconn.execute("SELECT COUNT(*) FROM modules").fetchone()[0])
            total_decls = int(sconn.execute("SELECT COUNT(*) FROM decls").fetchone()[0])
            total_refs = int(sconn.execute("SELECT COUNT(*) FROM decl_refs").fetchone()[0])
            source_only_count = int(
                sconn.execute("SELECT COUNT(*) FROM modules WHERE coverage_state = 'source_only'").fetchone()[0]
            )
            stale_count = int(
                sconn.execute(
                    "SELECT COUNT(*) FROM modules WHERE coverage_state IN ('stale_compiled', 'deleted_source')"
                ).fetchone()[0]
            )
            dup_count = int(
                sconn.execute("SELECT COUNT(*) FROM modules WHERE has_duplicate_provider = 1").fetchone()[0]
            )

            sconn.execute(
                """
                INSERT OR REPLACE INTO snapshots (
                    snapshot_id, captured_at, lean_version, lake_freshness_json,
                    manifest_path, manifest_sha256, status, module_count, decl_count,
                    source_only_count, stale_count, duplicate_provider_count
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                (
                    snapshot_id,
                    captured_at,
                    lean_version,
                    json.dumps(lake_freshness) if lake_freshness is not None else None,
                    manifest_path_str,
                    manifest_sha,
                    "committed",
                    total_mods,
                    total_decls,
                    source_only_count,
                    stale_count,
                    dup_count,
                ),
            )
            sconn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES ('active_snapshot_id', ?)",
                (snapshot_id,),
            )
            sconn.execute("COMMIT")
            snap_info = load_active_snapshot(sconn)
            cov_info = compute_coverage_summary(sconn)
            sconn.execute("PRAGMA journal_mode = WAL")
            sconn.execute("PRAGMA synchronous = NORMAL")
            if db_path.exists():
                # Preserve the live inode and its WAL. A reader holding a
                # transaction continues seeing the generation it opened.
                with closing(connect_db(db_path)) as destination:
                    sconn.backup(destination)
            sconn.close()
            sconn = None

            for sidecar in (Path(str(staging_path) + "-wal"), Path(str(staging_path) + "-shm")):
                sidecar.unlink(missing_ok=True)
            if db_path.exists():
                staging_path.unlink()
            else:
                os.replace(staging_path, db_path)

            return {
                "schema_version": SCHEMA_VERSION,
                "command": args.command,
                "db": str(db_path),
                "snapshot": snap_info,
                "refresh_stats": {
                    "total_modules": total_mods,
                    "extracted_modules": len(extracted_ok_staging),
                    "deferred_enoent_modules": len(deferred_set_staging),
                    "reused_modules": 0,
                    "source_only_modules": source_only_count,
                    "stale_or_deleted_modules": stale_count,
                    "duplicate_provider_modules": dup_count,
                    "total_decls": total_decls,
                    "total_refs": total_refs,
                },
                "deferred_enoent": sorted(deferred_set_staging),
                "coverage_summary": cov_info,
                "live_buffers_note": LIVE_BUFFERS_NOTE,
            }
        except Exception:
            if sconn is not None:
                try:
                    sconn.close()
                except Exception:
                    pass
            for p in (staging_path, Path(str(staging_path) + "-wal"), Path(str(staging_path) + "-shm")):
                p.unlink(missing_ok=True)
            raise

    deleted_mods = sorted(set(prev_modules) - set(all_module_names))
    dirty_compiled = [spec["name"] for spec in to_extract]
    dirty_noncompiled = [m for m in all_module_names if module_plan[m]["mode"] != "compiled"]
    # Source-only entries are fallbacks for names also supplied by compiled
    # providers. Preserve that precedence if any provider may have lost names.
    def unchanged_source(mname):
        prev, plan = prev_modules.get(mname), module_plan[mname]
        if prev is None or prev["object_path"] is not None or prev["trace_status"] == "displaced":
            return False
        path = str(plan["source_path"]) if plan["source_path"] else None
        return (prev["source_stamp_json"] == json.dumps(plan["source_stamp"])
                and prev["source_path"] == path and prev["package"] == plan["package"]
                and prev["coverage_state"] == plan["coverage_state"]
                and prev["has_duplicate_provider"] == plan["has_duplicate_provider"])

    def unchanged_reused_meta(mname: str) -> bool:
        prev, plan = prev_modules.get(mname), module_plan[mname]
        if prev is None:
            return False
        src_path = str(plan["source_path"]) if plan["source_path"] else None
        return (
            prev["package"] == plan["package"]
            and prev["source_path"] == src_path
            and prev["relative_path"] == plan["relative_path"]
            and prev["coverage_state"] == plan["coverage_state"]
            and prev["has_duplicate_provider"] == plan["has_duplicate_provider"]
            and prev["source_newer_than_olean"] == plan["source_newer_than_olean"]
            and prev["source_stamp_json"] == json.dumps(plan["source_stamp"])
            and prev["olean_hash"] == plan["olean_hash"]
            and prev["trace_status"] == plan["trace_status"]
        )

    reuse_sources = not (deleted_mods or dirty_compiled) and all(map(unchanged_source, dirty_noncompiled))
    if reuse_sources:
        dirty_noncompiled = []
    dirty_mods = set(dirty_compiled) | set(dirty_noncompiled)
    content_changed = bool(deleted_mods or dirty_mods)
    partial_noop = (
        target_modules is not None
        and prev_snapshot_id is not None
        and not content_changed
        and all(unchanged_reused_meta(m) for m in reused_modules)
    )
    if partial_noop and generated_snapshot_id:
        snapshot_id = prev_snapshot_id

    conn = connect_db(db_path, readonly=False)
    try:
        conn.execute("BEGIN IMMEDIATE")
        try:
            # Search reads decls directly. Reclaim pages from the old auxiliary index.
            conn.execute("DROP TABLE IF EXISTS decls_fts")
            sym_cache_inc: dict[str, int] = {}

            def intern_sym_inc(name: str) -> int:
                sid = sym_cache_inc.get(name)
                if sid is not None:
                    return sid
                row = conn.execute("SELECT id FROM symbols WHERE name = ?", (name,)).fetchone()
                if row is not None:
                    sid = int(row["id"])
                else:
                    cur = conn.execute("INSERT INTO symbols (name) VALUES (?)", (name,))
                    sid = int(cur.lastrowid)
                sym_cache_inc[name] = sid
                return sid

            changed_declarations: set[int] = set()
            fts_deleted_ids: set[int] = set()
            fts_upsert_modules: set[str] = set()

            def record_declarations(module: str) -> None:
                changed_declarations.update(int(row[0]) for row in conn.execute(
                    # The provenance index covers nearly every declaration. Use
                    # the module range before checking provenance within it.
                    "SELECT id FROM decls INDEXED BY idx_decls_mod "
                    "WHERE module_name = ? AND provenance = 'compiled_snapshot'", (module,),
                ))

            def delete_module_rows(module: str) -> None:
                record_declarations(module)
                fts_deleted_ids.update(
                    int(row[0])
                    for row in conn.execute(
                        "SELECT id FROM decls INDEXED BY idx_decls_mod "
                        "WHERE module_name = ? AND is_generated = 0",
                        (module,),
                    )
                )
                conn.execute(
                    "DELETE FROM decl_refs WHERE src_id IN (SELECT id FROM decls WHERE module_name = ?)",
                    (module,),
                )
                conn.execute("DELETE FROM decls WHERE module_name = ?", (module,))
                conn.execute("DELETE FROM module_imports WHERE importer = ?", (module,))
                conn.execute("DELETE FROM module_lake_inputs WHERE module_name = ?", (module,))
                conn.execute("DELETE FROM modules WHERE module_name = ?", (module,))

            # 1) Delete removed and dirty non-compiled modules up front; dirty compiled
            # modules are deleted only once their replacement batch succeeds so any
            # ENOENT-deferred module keeps its last known declarations intact.
            for mname in sorted(set(deleted_mods) | set(dirty_noncompiled)):
                delete_module_rows(mname)

            # 2) Refresh providers table cleanly (scoped in targeted mode).
            if target_modules is not None:
                conn.executemany(
                    "DELETE FROM module_providers WHERE module_name = ?",
                    [(m,) for m in target_modules],
                )
            else:
                conn.execute("DELETE FROM module_providers")
            if provider_rows:
                conn.executemany(
                    """
                    INSERT INTO module_providers (
                        module_name, provider_kind, package, object_path, source_path,
                        stamp_json, is_selected, is_duplicate, reason
                    ) VALUES (
                        :module_name, :provider_kind, :package, :object_path, :source_path,
                        :stamp_json, :is_selected, :is_duplicate, :reason
                    )
                    """,
                    provider_rows,
                )

            # 3) Insert newly extracted compiled modules, then non-compiled modules.
            # WAL readers keep their previous snapshot while each checked batch
            # enters this transaction. A non-ENOENT failure rolls it all back.
            extracted_ok_inc: list[str] = []
            for specs, batch in iter_extractor_batches(
                lean_bin, lean_env, extractor_path, to_extract, batch_size=args.batch_size,
                check_axioms=bool(args.check_axioms), lean_path_roots=lean_path_roots, jobs=jobs,
                allow_displaced=bool(args.allow_displaced), deferred_enoent=deferred_enoent,
            ):
                for spec in specs:
                    mname = spec["name"]
                    ext = batch.pop(mname, None)
                    if ext is None:
                        raise RuntimeError(f"missing extractor output for compiled module {mname}")
                    delete_module_rows(mname)
                    _insert_compiled_module(
                        conn, mname, module_plan[mname], ext, intern_sym_inc,
                        clear_existing_refs=True, fts_deleted_ids=fts_deleted_ids,
                    )
                    record_declarations(mname)
                    extracted_ok_inc.append(mname)
                    fts_upsert_modules.add(mname)

            deferred_set_inc = set(deferred_enoent)
            for mname in sorted(deferred_set_inc):
                if mname in prev_modules:
                    # Keep prior declarations and artifact stamps so the next refresh
                    # still sees this module as dirty once the rebuild settles. Preserve
                    # source_only when the module previously had no compiled artifact.
                    prev_cov = "stale_compiled" if prev_modules[mname]["object_path"] is not None else "source_only"
                    conn.execute(
                        "UPDATE modules SET coverage_state = ?, trace_status = 'displaced', "
                        "snapshot_id = ? WHERE module_name = ?",
                        (prev_cov, snapshot_id, mname),
                    )
                else:
                    plan = module_plan[mname]
                    plan["mode"] = "missing"
                    plan["object_path"] = None
                    plan["olean_stamp"] = None
                    plan["server_stamp"] = None
                    plan["private_stamp"] = None
                    plan["coverage_state"] = "stale_compiled"
                    plan["trace_status"] = "displaced"
                    _insert_noncompiled_module(conn, mname, plan, intern_sym_inc)

            for mname in dirty_noncompiled:
                _insert_noncompiled_module(conn, mname, module_plan[mname], intern_sym_inc)
                fts_upsert_modules.add(mname)
            if reuse_sources and target_modules is None:
                conn.execute("UPDATE modules SET snapshot_id = ? WHERE object_path IS NULL AND snapshot_id <> ?",
                             (snapshot_id, snapshot_id))
            elif reuse_sources and target_modules is not None:
                for mname in all_module_names:
                    if module_plan[mname]["mode"] != "compiled":
                        conn.execute(
                            "UPDATE modules SET snapshot_id = ? WHERE module_name = ? AND object_path IS NULL AND snapshot_id <> ?",
                            (snapshot_id, mname, snapshot_id),
                        )

            # 4) Update metadata/traces for reused compiled modules (e.g. source edited without recompile).
            for mname in sorted(reused_modules):
                plan = module_plan[mname]
                conn.execute(
                    """
                    UPDATE modules
                    SET package = ?, source_path = ?, relative_path = ?, coverage_state = ?,
                        has_duplicate_provider = ?, source_newer_than_olean = ?,
                        source_stamp_json = ?, olean_hash = ?, trace_status = ?, snapshot_id = ?
                    WHERE module_name = ?
                    """,
                    (
                        plan["package"],
                        str(plan["source_path"]) if plan["source_path"] else None,
                        plan["relative_path"],
                        plan["coverage_state"],
                        plan["has_duplicate_provider"],
                        plan["source_newer_than_olean"],
                        json.dumps(plan["source_stamp"]),
                        plan["olean_hash"],
                        plan["trace_status"],
                        snapshot_id,
                        mname,
                    ),
                )
                conn.execute("DELETE FROM module_lake_inputs WHERE module_name = ?", (mname,))
                if plan["lake_inputs"]:
                    conn.executemany(
                        """
                        INSERT INTO module_lake_inputs (
                            module_name, input_order, label, facet, provider, digest, input_path
                        ) VALUES (?,?,?,?,?,?,?)
                        """,
                        [
                            (
                                mname,
                                idx_li,
                                li["label"],
                                li.get("facet"),
                                li.get("provider"),
                                li.get("digest"),
                                li.get("path"),
                            )
                            for idx_li, li in enumerate(plan["lake_inputs"])
                        ],
                    )
                trace_by_provider = {
                    str(li["provider"]): (li["facet"], li.get("digest"))
                    for li in plan["lake_inputs"]
                    if li.get("provider") and li.get("facet")
                }
                graph_entry = plan["graph_entry"]
                if graph_entry and graph_entry.get("importEdges"):
                    prev_ms = bool(prev_modules[mname]["module_system"])
                    _, mod_import_edges = normalize_import_edges(graph_entry, prev_ms)
                    conn.execute("DELETE FROM module_imports WHERE importer = ?", (mname,))
                    conn.executemany(
                        """
                        INSERT OR REPLACE INTO module_imports (
                            importer, provider, import_order, is_public, is_meta, import_all,
                            trace_facet, trace_fingerprint
                        ) VALUES (?,?,?,?,?,?,?,?)
                        """,
                        [
                            (
                                mname,
                                str(edge["module"]),
                                int(edge["order"]),
                                1 if edge["isExported"] else 0,
                                1 if edge["isMeta"] else 0,
                                1 if edge["importAll"] else 0,
                                trace_by_provider.get(str(edge["module"]), (None, None))[0],
                                trace_by_provider.get(str(edge["module"]), (None, None))[1],
                            )
                            for edge in mod_import_edges
                        ],
                    )
                elif trace_by_provider:
                    conn.executemany(
                        """
                        UPDATE module_imports
                        SET trace_facet = ?, trace_fingerprint = ?
                        WHERE importer = ? AND provider = ?
                        """,
                        [(tf, td, mname, prov) for prov, (tf, td) in trace_by_provider.items()],
                    )

            if changed_declarations:
                compute_graph_axiom_estimates_sql(conn, changed_declarations=changed_declarations)

            validate_publication(
                conn,
                deferred_set=deferred_set_inc,
                fts_deleted_ids=fts_deleted_ids,
                fts_upsert_modules=fts_upsert_modules,
            )
            total_mods = int(conn.execute("SELECT COUNT(*) FROM modules").fetchone()[0])
            total_decls = int(conn.execute("SELECT COUNT(*) FROM decls").fetchone()[0])
            total_refs = int(conn.execute("SELECT COUNT(*) FROM decl_refs").fetchone()[0])
            source_only_count = int(
                conn.execute("SELECT COUNT(*) FROM modules WHERE coverage_state = 'source_only'").fetchone()[0]
            )
            stale_count = int(
                conn.execute(
                    "SELECT COUNT(*) FROM modules WHERE coverage_state IN ('stale_compiled', 'deleted_source')"
                ).fetchone()[0]
            )
            dup_count = int(
                conn.execute("SELECT COUNT(*) FROM modules WHERE has_duplicate_provider = 1").fetchone()[0]
            )

            conn.execute(
                """
                INSERT OR REPLACE INTO snapshots (
                    snapshot_id, captured_at, lean_version, lake_freshness_json,
                    manifest_path, manifest_sha256, status, module_count, decl_count,
                    source_only_count, stale_count, duplicate_provider_count
                ) VALUES (?,?,?,?,?,?,?,?,?,?,?,?)
                """,
                (
                    snapshot_id,
                    captured_at,
                    lean_version,
                    json.dumps(lake_freshness) if lake_freshness is not None else None,
                    manifest_path_str,
                    manifest_sha,
                    "committed",
                    total_mods,
                    total_decls,
                    source_only_count,
                    stale_count,
                    dup_count,
                ),
            )
            conn.execute(
                "INSERT OR REPLACE INTO meta(key, value) VALUES ('active_snapshot_id', ?)",
                (snapshot_id,),
            )
            conn.execute("COMMIT")
        except Exception:
            conn.execute("ROLLBACK")
            raise

        result: dict[str, Any] = {
            "schema_version": SCHEMA_VERSION,
            "command": args.command,
            "db": str(db_path),
            "snapshot": load_active_snapshot(conn),
            "refresh_stats": {
                "total_modules": total_mods,
                "extracted_modules": len(extracted_ok_inc),
                "deferred_enoent_modules": len(deferred_set_inc),
                "reused_modules": len(reused_modules),
                "source_only_modules": source_only_count,
                "stale_or_deleted_modules": stale_count,
                "duplicate_provider_modules": dup_count,
                "total_decls": total_decls,
                "total_refs": total_refs,
            },
            "deferred_enoent": sorted(deferred_set_inc),
            "delta": {
                "prev_snapshot_id": prev_snapshot_id,
                "new_snapshot_id": snapshot_id,
                "deleted_decl_ids": sorted(fts_deleted_ids),
                "upsert_modules": sorted(fts_upsert_modules),
            },
            "coverage_summary": compute_coverage_summary(conn),
            "live_buffers_note": LIVE_BUFFERS_NOTE,
        }
        if target_modules is not None:
            result["targeted_modules"] = target_modules
        if catalogue_sha is not None:
            result["catalogue_sha256"] = catalogue_sha
        return result
    finally:
        conn.close()


# ---------------------------------------------------------------------------
# Query Helpers
# ---------------------------------------------------------------------------


def load_active_snapshot(conn: sqlite3.Connection) -> dict[str, Any] | None:
    row = conn.execute("SELECT value FROM meta WHERE key = 'active_snapshot_id'").fetchone()
    if row is None:
        return None
    snap = conn.execute("SELECT * FROM snapshots WHERE snapshot_id = ?", (row["value"],)).fetchone()
    if snap is None:
        return None
    return {
        "snapshot_id": snap["snapshot_id"],
        "captured_at": snap["captured_at"],
        "lean_version": snap["lean_version"],
        "lake_freshness": json.loads(snap["lake_freshness_json"]) if snap["lake_freshness_json"] else None,
        "manifest_path": snap["manifest_path"],
        "manifest_sha256": snap["manifest_sha256"],
        "status": snap["status"],
    }


def compute_coverage_summary(conn: sqlite3.Connection, package: str | None = None) -> dict[str, Any]:
    where = "WHERE package = ?" if package else ""
    params = (package,) if package else ()
    states = Counter()
    mod_sys = Counter()
    traces = Counter()
    dup_count = 0
    for row in conn.execute(
        f"SELECT coverage_state, module_system, trace_status, has_duplicate_provider FROM modules {where}",
        params,
    ):
        states[row["coverage_state"]] += 1
        if row["coverage_state"] != "source_only":
            mod_sys["module_system" if row["module_system"] else "legacy"] += 1
        traces[row["trace_status"]] += 1
        if row["has_duplicate_provider"]:
            dup_count += 1
    return {
        "total_modules": sum(states.values()),
        "by_state": dict(sorted(states.items())),
        "compiled_module_system": mod_sys["module_system"],
        "compiled_legacy": mod_sys["legacy"],
        "source_only_modules": states["source_only"],
        "stale_compiled_modules": states["stale_compiled"],
        "outside_qualified_snapshot": states["outside_qualified_snapshot"],
        "deleted_source_modules": states["deleted_source"],
        "duplicate_provider_modules": dup_count,
        "by_trace_status": dict(sorted(traces.items())),
    }


def envelope(conn: sqlite3.Connection, command: str, results: Any, *, package: str | None = None) -> dict[str, Any]:
    return {
        "schema_version": SCHEMA_VERSION,
        "command": command,
        "snapshot": load_active_snapshot(conn),
        "coverage_summary": compute_coverage_summary(conn, package=package),
        "live_buffers_note": LIVE_BUFFERS_NOTE,
        "results": results,
    }


def format_decl_row(row: sqlite3.Row) -> dict[str, Any]:
    span = None
    if row["start_line"] is not None:
        span = {
            "start_line": row["start_line"],
            "start_col": row["start_col"],
            "end_line": row["end_line"],
            "end_col": row["end_col"],
        }
    sel_span = None
    if row["sel_start_line"] is not None:
        sel_span = {
            "start_line": row["sel_start_line"],
            "start_col": row["sel_start_col"],
            "end_line": row["sel_end_line"],
            "end_col": row["sel_end_col"],
        }
    return {
        "decl_name": row["decl_name"],
        "user_name": row["user_name"],
        "module": row["module_name"],
        "provenance": row["provenance"],
        "kernel_kind": row["kernel_kind"],
        "decl_kind": row["decl_kind"],
        "visibility": row["visibility"],
        "in_public_olean": bool(row["in_public_olean"]),
        "is_exposed": None if row["is_exposed"] is None else bool(row["is_exposed"]),
        "is_protected": bool(row["is_protected"]),
        "is_private": bool(row["is_private"]),
        "is_meta": bool(row["is_meta"]),
        "is_generated": bool(row["is_generated"]),
        "is_sorry": None if row["is_sorry"] is None else bool(row["is_sorry"]),
        "head_const": row["head_const"],
        "binder_count": row["binder_count"],
        "level_params": json.loads(row["level_params_json"]) if row["level_params_json"] is not None else None,
        "type_summary": row["type_summary"],
        "span": span,
        "selection_span": sel_span,
        "axioms": json.loads(row["axioms_json"]) if row["axioms_json"] is not None else None,
        "nonstandard_axioms": (
            json.loads(row["nonstandard_axioms_json"])
            if row["nonstandard_axioms_json"] is not None
            else None
        ),
        "axioms_source": row["axioms_source"],
        "has_nonstandard_axioms": (
            None if row["has_nonstandard_axioms"] is None else bool(row["has_nonstandard_axioms"])
        ),
        "estimated_axioms": (
            json.loads(row["estimated_axioms_json"])
            if row["estimated_axioms_json"] is not None
            else None
        ),
        "estimated_nonstandard_axioms": (
            json.loads(row["estimated_nonstandard_axioms_json"])
            if row["estimated_nonstandard_axioms_json"] is not None
            else None
        ),
        "estimated_axioms_source": row["estimated_axioms_source"],
    }


class _ImportPaths(Mapping[str, list[str]]):
    """First witness for one kind of access, sharing visits with the other kinds."""

    def __init__(self, caller: str, visits: list[tuple[int | None, str, int]], ends: dict[str, int]):
        self._caller = caller
        self._visits = visits
        self._ends = ends

    def trace(self, module: str) -> tuple[list[str] | None, list[int] | None]:
        visit = self._ends.get(module)
        if visit is None:
            return None, None
        names, orders = [], []
        while visit is not None:
            visit, name, order = self._visits[visit]
            names.append(name)
            orders.append(order)
        names.append(self._caller)
        names.reverse()
        orders.reverse()
        return names, orders

    def __getitem__(self, module: str) -> list[str]:
        names, _ = self.trace(module)
        if names is None:
            raise KeyError(module)
        return names

    def __iter__(self) -> Iterator[str]:
        return iter(self._ends)

    def __len__(self) -> int:
        return len(self._ends)

    def __contains__(self, module: object) -> bool:
        return module in self._ends


def compute_caller_visible_closure(conn: sqlite3.Connection, caller: str) -> dict[str, Any]:
    """Read the caller's indexed headers in import order and track name and IR access."""
    headers = {}

    def header(name):
        if name not in headers:
            module = conn.execute("SELECT module_system, object_path, coverage_state FROM modules WHERE module_name=?",
                                  (name,)).fetchone()
            checked = module and module["object_path"] and module["coverage_state"] != "duplicate_provider"
            edges = conn.execute(
                "SELECT provider, is_public, is_meta, import_all, import_order FROM module_imports "
                "WHERE importer=? ORDER BY import_order", (name,)
            ).fetchall() if checked else []
            if any(edge["import_order"] != slot for slot, edge in enumerate(edges)):
                # The indexed occurrences cannot describe one ordered Lean header.
                edges, checked = [], False
            headers[name] = module, edges, bool(checked)
        return headers[name]

    owner, direct, usable = header(caller)
    modular = bool(owner["module_system"]) if usable else None
    visible, private, runtime, meta = {}, {}, {}, {}
    missing = set() if usable else {caller}
    effective = {}
    # Match the order and cutoff in Lean.Environment.importModulesCore. The
    # recursion uses the arriving flags whenever that visit changes the stored
    # summary. In particular a later ordinary route may skip a private edge
    # if earlier routes have already established the same summary.
    # A provider may acquire different permissions on different visits.
    # Each parent points to the exact visit that supplied this occurrence.
    visits: list[tuple[int | None, str, int]] = []
    pending = [(edge, True, True, bool(modular), False, None) for edge in reversed(direct)]
    while pending:
        edge, data, all_parts, exported, meta_transitive, parent = pending.pop()
        name = edge["provider"]
        public = bool(edge["is_public"])
        has_data = not modular or data and (all_parts or public)
        has_all = not modular or all_parts and bool(edge["import_all"])
        exports = exported and public
        via_meta = meta_transitive or has_data and bool(edge["is_meta"])
        if not (has_data or via_meta):
            continue
        has_runtime = has_all or not via_meta
        has_meta = has_all or via_meta
        # Join the permissions with bitwise union. The meta-phase bit is
        # redundant: any visit granting it also contributes has_all or via_meta.
        arriving = has_data | (has_all << 1) | (exports << 2) | (via_meta << 3) | (has_runtime << 4)
        prior = effective.get(name, 0)
        merged = prior | arriving
        if merged == prior:
            continue
        effective[name] = merged
        witness = len(visits)
        visits.append((parent, name, edge["import_order"]))
        if has_data:
            visible.setdefault(name, witness)
        if has_all and modular:
            private.setdefault(name, witness)
        if has_meta:
            meta.setdefault(name, witness)
        if has_runtime:
            runtime.setdefault(name, witness)
        _, edges, known = header(name)
        if not known:
            missing.add(name)
        pending.extend((child, has_data, has_all, exports, via_meta, witness) for child in reversed(edges))

    uncertain = {}

    def missing_route(target):
        # A missing header which is already a prerequisite of the target
        # cannot introduce a route back to that target in an acyclic build.
        if not missing:
            return False
        if target not in uncertain:
            ancestors = set()
            pending = [target]
            while pending and not missing.issubset(ancestors):
                current = pending.pop()
                if current in ancestors:
                    continue
                ancestors.add(current)
                pending.extend(edge["provider"] for edge in header(current)[1])
            uncertain[target] = not missing.issubset(ancestors)
        return uncertain[target]

    return {"caller": caller, "caller_indexed": owner is not None, "caller_module_system": modular,
            "caller_header_available": usable, "public_visible": _ImportPaths(caller, visits, visible),
            "all_visible": _ImportPaths(caller, visits, private), "runtime_visible": _ImportPaths(caller, visits, runtime),
            "meta_visible": _ImportPaths(caller, visits, meta), "missing_route": missing_route,
            "header": header}


def attach_import_suggestion(decl: dict[str, Any], closure: dict[str, Any], phase: str = "name") -> dict[str, Any]:
    """Report access to the source name or to executable code in a local definition."""
    caller, mod = closure["caller"], decl["module"]
    modular = closure["caller_module_system"]
    owner, _, known = closure["header"](mod)
    local = mod == caller
    private = decl["is_private"]
    marked = decl["is_meta"]
    names = closure["all_visible"] if private else closure["public_visible"]
    path, orders = ([caller], []) if local else names.trace(mod)
    step = "meta import" if phase == "meta" and not marked and modular else "import"
    suggestion = None
    available = False
    phase_path = None
    phase_orders = None
    if not closure["caller_header_available"] or not known or decl["provenance"] == "source_only":
        available, reason = None, "unchecked_header_or_declaration"
    elif modular and not owner["module_system"] and not local:
        reason = "module_requires_modular_provider"
    elif phase == "runtime" and modular and marked:
        reason = "meta_declaration_has_no_runtime_phase"
    elif path is None:
        reason = "private_declaration_not_publicly_importable" if private else "not_in_visible_closure"
        if not private:
            suggestion = f"{step} {mod}"
        if (not private or modular) and closure["missing_route"](mod):
            available, reason = None, "partial_import_graph"
    elif phase == "name" or not modular or phase == "meta" and marked:
        available = True
        reason = ("defined_in_caller" if local else "visible_via_import_all" if private
                  else "declared_meta" if phase == "meta" else "visible_in_ordered_closure")
        if phase != "name":
            phase_path, phase_orders = path, orders
    else:
        phase_path, phase_orders = (
            ([caller], []) if local and (phase == "runtime" or decl["kernel_kind"] == "ctor")
            else closure["meta_visible" if phase == "meta" else "runtime_visible"].trace(mod)
        )
        available = phase_path is not None
        reason = "available_in_requested_phase" if available else f"requires_{phase}_import"
        if not available:
            if not local and not private:
                suggestion = f"{step} {mod}"
            if local:
                reason = "local_declaration_has_no_meta_phase"
            elif closure["missing_route"](mod):
                available, reason = None, "partial_import_graph"
    info = {"caller": caller, "phase": phase, "already_visible": available, "reason": reason,
            "visible_via": path, "visible_via_import_orders": orders,
            "phase_via": phase_path, "phase_via_import_orders": phase_orders, "import_suggestion": suggestion,
            "public_import_suggestion": f"public {suggestion}" if modular and suggestion else None}
    return {**decl, "caller_visibility": info}


def cmd_find(args: argparse.Namespace) -> dict[str, Any]:
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        clauses: list[str] = []
        params: list[Any] = []

        if args.provenance:
            clauses.append("d.provenance = ?")
            params.append(args.provenance)
        elif not args.include_source_only:
            clauses.append("d.provenance = 'compiled_snapshot'")

        if args.visibility:
            clauses.append("d.visibility = ?")
            params.append(args.visibility)
        elif not args.include_private:
            clauses.append("d.is_private = 0")
            if not args.include_source_only and args.provenance != "source_only":
                clauses.append("d.in_public_olean = 1")

        if not args.include_generated:
            clauses.append("d.is_generated = 0")

        if args.kind:
            clauses.append("d.decl_kind = ?")
            params.append(args.kind)
        if args.kernel_kind:
            clauses.append("d.kernel_kind = ?")
            params.append(args.kernel_kind)
        if args.head:
            clauses.append("d.head_const = ?")
            params.append(args.head)
        if args.module:
            if args.module.endswith("*"):
                clauses.append("d.module_name LIKE ?")
                params.append(args.module[:-1] + "%")
            else:
                clauses.append("d.module_name = ?")
                params.append(args.module)
        if args.package:
            clauses.append("m.package = ?")
            params.append(args.package)
        if args.nonstandard_axioms_only:
            clauses.append("d.has_nonstandard_axioms = 1")
        if args.sorry_only:
            clauses.append("d.is_sorry = 1")

        q = (args.query or "").strip()
        if q:
            like_q = f"%{q}%"
            prefix_q = f"{q}%"
            clauses.append("(d.decl_name LIKE ? OR d.user_name LIKE ? OR d.head_const LIKE ? OR d.type_summary LIKE ?)")
            params.extend([like_q, like_q, like_q, like_q])
            order_sql = """
                ORDER BY
                    CASE
                        WHEN d.decl_name = ? OR d.user_name = ? THEN 0
                        WHEN d.user_name LIKE ? OR d.decl_name LIKE ? THEN 1
                        WHEN d.head_const = ? THEN 2
                        ELSE 3
                    END,
                    d.is_generated ASC,
                    d.is_private ASC,
                    d.decl_name ASC
            """
            order_params: list[Any] = [q, q, prefix_q, prefix_q, q]
        else:
            order_sql = "ORDER BY d.module_name ASC, d.start_line ASC, d.decl_name ASC"
            order_params = []

        where_sql = ("WHERE " + " AND ".join(clauses)) if clauses else ""
        total_row = conn.execute(
            f"SELECT COUNT(*) AS c FROM decls d LEFT JOIN modules m ON d.module_name = m.module_name {where_sql}",
            params,
        ).fetchone()
        total = int(total_row["c"]) if total_row else 0

        rows = conn.execute(
            f"""
            SELECT d.*, m.package AS mod_package, m.coverage_state AS mod_coverage_state,
                   m.source_path AS mod_source_path, m.source_stamp_json, m.object_path,
                   m.olean_stamp_json, m.server_stamp_json, m.private_stamp_json
            FROM decls d
            LEFT JOIN modules m ON d.module_name = m.module_name
            {where_sql}
            {order_sql}
            LIMIT ? OFFSET ?
            """,
            [*params, *order_params, args.limit, args.offset],
        ).fetchall()

        closure = compute_caller_visible_closure(conn, args.for_module) if args.for_module else None
        items = []
        live_files = {}
        for r in rows:
            item = format_decl_row(r)
            item["package"] = r["mod_package"]
            item["module_coverage_state"] = r["mod_coverage_state"]
            item["source_path"] = r["mod_source_path"]
            name = r["module_name"]
            if name not in live_files:
                live_files[name] = live_module_files(r, r["mod_source_path"])
            item["live_files"] = live_files[name]
            if closure is not None:
                item = attach_import_suggestion(item, closure, getattr(args, "phase", "name"))
            items.append(item)

        return envelope(
            conn,
            "find",
            {
                "query": q or None,
                "total_matches": total,
                "limit": args.limit,
                "offset": args.offset,
                "for_module": args.for_module,
                "items": items,
            },
            package=args.package,
        )
    finally:
        conn.close()


def read_indexed_expression(conn, row, mode: str, lean_arg: str | None):
    mod = conn.execute("SELECT * FROM modules WHERE module_name = ?", (row["module_name"],)).fetchone()
    if not mod or not mod["object_path"] or row["provenance"] != "compiled_snapshot":
        return {"status": "no_indexed_artifact"}
    expected = indexed_artifact_parts(mod)
    if snapshot_file_status(expected) != "matches_snapshot":
        return {"status": "artifact_displaced"}
    package = Path(__file__).resolve().parents[1] / "lean/mettapedia"
    lean = lean_arg or "lean"
    active = load_active_snapshot(conn)
    version = subprocess.check_output([lean, "--version"], cwd=package, text=True).strip()
    if not active or version != active["lean_version"]:
        return {"status": "toolchain_mismatch", "available_version": version}
    args = [lean, "--run", Path(__file__).with_name("read_lean_expression.lean"),
            row["decl_name"], mode, *(path for path, old in expected if old is not None)]
    run = subprocess.run(args, cwd=package, capture_output=True, text=True)
    if snapshot_file_status(expected) != "matches_snapshot":
        return {"status": "artifact_displaced"}
    if run.returncode:
        raise RuntimeError(run.stderr.strip() or run.stdout.strip() or "kernel expression reader failed")
    status = "checked_artifact" if mod["coverage_state"] == "compiled" else "indexed_artifact"
    return {"status": status, "module_coverage_state": mod["coverage_state"],
            "snapshot_id": active["snapshot_id"], **json.loads(run.stdout)}


def cmd_show(args: argparse.Namespace) -> dict[str, Any]:
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        target = args.target
        closure = compute_caller_visible_closure(conn, args.for_module) if args.for_module else None

        # 1) Exact declaration match
        row = conn.execute(
            """
            SELECT d.*, m.package AS mod_package, m.coverage_state AS mod_coverage_state,
                   m.source_path AS mod_source_path, m.source_stamp_json, m.object_path,
                   m.olean_stamp_json, m.server_stamp_json, m.private_stamp_json
            FROM decls d
            LEFT JOIN modules m ON d.module_name = m.module_name
            WHERE d.decl_name = ?
            """,
            (target,),
        ).fetchone()

        # 2) user_name match (possibly ambiguous across modules or private decls)
        if row is None:
            user_rows = conn.execute(
                """
                SELECT d.*, m.package AS mod_package, m.coverage_state AS mod_coverage_state,
                       m.source_path AS mod_source_path, m.source_stamp_json, m.object_path,
                       m.olean_stamp_json, m.server_stamp_json, m.private_stamp_json
                FROM decls d
                LEFT JOIN modules m ON d.module_name = m.module_name
                WHERE d.user_name = ?
                ORDER BY d.provenance ASC, d.is_private ASC, d.decl_name ASC
                """,
                (target,),
            ).fetchall()
            if len(user_rows) == 1:
                row = user_rows[0]
            elif len(user_rows) > 1:
                cands = [dict(format_decl_row(r), live_files=live_module_files(r, r["mod_source_path"]))
                         for r in user_rows]
                if closure is not None:
                    cands = [attach_import_suggestion(c, closure, getattr(args, "phase", "name")) for c in cands]
                return envelope(
                    conn,
                    "show",
                    {
                        "target": target,
                        "kind": "ambiguous_decl",
                        "found": True,
                        "candidates": cands,
                    },
                )

        if row is not None:
            item = format_decl_row(row)
            item["package"] = row["mod_package"]
            item["module_coverage_state"] = row["mod_coverage_state"]
            item["source_path"] = row["mod_source_path"]
            item["live_files"] = live_module_files(row, row["mod_source_path"])
            if closure is not None:
                item = attach_import_suggestion(item, closure, getattr(args, "phase", "name"))
            did = int(row["id"])
            type_refs = [
                r["name"]
                for r in conn.execute(
                    """
                    SELECT s.name
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.dst_id
                    WHERE r.src_id = ? AND r.ref_kind = 0
                    ORDER BY s.name
                    LIMIT ?
                    """,
                    (did, args.max_refs),
                )
            ]
            value_refs = [
                r["name"]
                for r in conn.execute(
                    """
                    SELECT s.name
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.dst_id
                    WHERE r.src_id = ? AND r.ref_kind = 1
                    ORDER BY s.name
                    LIMIT ?
                    """,
                    (did, args.max_refs),
                )
            ]
            used_by_count = int(
                conn.execute(
                    "SELECT COUNT(DISTINCT src_id) AS c FROM decl_refs WHERE dst_id = ?",
                    (did,),
                ).fetchone()["c"]
            )
            item["type_refs"] = type_refs
            item["value_refs"] = value_refs
            item["direct_used_by_count"] = used_by_count
            if getattr(args, "expression", None):
                item["expression"] = read_indexed_expression(conn, row, args.expression, args.lean)
            return envelope(conn, "show", {"target": target, "kind": "decl", "found": True, "item": item})

        # 3) Module match
        mrow = conn.execute("SELECT * FROM modules WHERE module_name = ?", (target,)).fetchone()
        if mrow is not None:
            imports = [
                {
                    "module": r["provider"],
                    "order": r["import_order"],
                    "isExported": bool(r["is_public"]),
                    "isMeta": bool(r["is_meta"]),
                    "importAll": bool(r["import_all"]),
                    "trace_facet": r["trace_facet"],
                    "trace_fingerprint": r["trace_fingerprint"],
                }
                for r in conn.execute(
                    "SELECT * FROM module_imports WHERE importer = ? ORDER BY import_order ASC",
                    (target,),
                )
            ]
            providers = [
                {
                    "provider_kind": r["provider_kind"],
                    "package": r["package"],
                    "object_path": r["object_path"],
                    "source_path": r["source_path"],
                    "is_selected": bool(r["is_selected"]),
                    "is_duplicate": bool(r["is_duplicate"]),
                    "reason": r["reason"],
                }
                for r in conn.execute(
                    "SELECT * FROM module_providers WHERE module_name = ? ORDER BY id ASC",
                    (target,),
                )
            ]
            lake_inputs = [
                {
                    "label": r["label"],
                    "facet": r["facet"],
                    "provider": r["provider"],
                    "digest": r["digest"],
                    "path": r["input_path"],
                }
                for r in conn.execute(
                    "SELECT * FROM module_lake_inputs WHERE module_name = ? ORDER BY input_order ASC",
                    (target,),
                )
            ]
            decl_filter = "" if args.include_generated else "AND is_generated = 0"
            decls = [
                format_decl_row(r)
                for r in conn.execute(
                    f"SELECT * FROM decls WHERE module_name = ? {decl_filter} ORDER BY start_line ASC, decl_name ASC LIMIT ?",
                    (target, args.max_refs),
                )
            ]
            return envelope(
                conn,
                "show",
                {
                    "target": target,
                    "kind": "module",
                    "found": True,
                    "item": {
                        "module": mrow["module_name"],
                        "package": mrow["package"],
                        "source_path": mrow["source_path"],
                        "object_path": mrow["object_path"],
                        "relative_path": mrow["relative_path"],
                        "module_system": bool(mrow["module_system"]),
                        "coverage_state": mrow["coverage_state"],
                        "live_files": live_module_files(mrow, mrow["source_path"]),
                        "has_duplicate_provider": bool(mrow["has_duplicate_provider"]),
                        "source_newer_than_olean": bool(mrow["source_newer_than_olean"]),
                        "olean_hash": mrow["olean_hash"],
                        "trace_status": mrow["trace_status"],
                        "decl_count": mrow["decl_count"],
                        "public_decl_count": mrow["public_decl_count"],
                        "private_decl_count": mrow["private_decl_count"],
                        "generated_decl_count": mrow["generated_decl_count"],
                        "nonstandard_axiom_decls": mrow["nonstandard_axiom_decls"],
                        "sorry_decls": mrow["sorry_decls"],
                        "imports": [e["module"] for e in imports],
                        "importEdges": imports,
                        "providers": providers,
                        "lakeInputs": lake_inputs,
                        "decls": decls,
                    },
                },
            )

        return envelope(conn, "show", {"target": target, "kind": "unknown", "found": False, "item": None})
    finally:
        conn.close()


def _resolve_graph_level(conn: sqlite3.Connection, target: str, level: str) -> tuple[str, str | None]:
    if level == "module":
        exists = conn.execute("SELECT 1 FROM modules WHERE module_name = ?", (target,)).fetchone() is not None
        return "module", (target if exists else None)
    if level == "decl":
        row = conn.execute(
            "SELECT decl_name FROM decls WHERE decl_name = ? OR user_name = ? ORDER BY decl_name = ? DESC LIMIT 1",
            (target, target, target),
        ).fetchone()
        return "decl", (row["decl_name"] if row else None)
    # auto: prefer exact decl, then module, then user_name
    drow = conn.execute("SELECT decl_name FROM decls WHERE decl_name = ?", (target,)).fetchone()
    if drow:
        return "decl", drow["decl_name"]
    mrow = conn.execute("SELECT module_name FROM modules WHERE module_name = ?", (target,)).fetchone()
    if mrow:
        return "module", mrow["module_name"]
    urow = conn.execute("SELECT decl_name FROM decls WHERE user_name = ? LIMIT 1", (target,)).fetchone()
    if urow:
        return "decl", urow["decl_name"]
    return "unknown", None


def _traverse_graph(
    conn: sqlite3.Connection,
    args: argparse.Namespace,
    *,
    reverse: bool,
    command: str,
) -> dict[str, Any]:
    level, resolved = _resolve_graph_level(conn, args.target, args.level)
    if resolved is None:
        return envelope(
            conn,
            command,
            {
                "target": args.target,
                "resolved": None,
                "level": level,
                "found": False,
                "depth": args.depth,
                "nodes": [],
                "edges": [],
            },
        )

    max_depth = args.depth if args.depth > 0 else 10**6

    if level == "module":
        mod_meta = {
            r["module_name"]: {
                "module": r["module_name"],
                "package": r["package"],
                "module_system": bool(r["module_system"]),
                "coverage_state": r["coverage_state"],
                "provenance": "source_only" if r["coverage_state"] == "source_only" else "compiled_snapshot",
            }
            for r in conn.execute("SELECT module_name, package, module_system, coverage_state FROM modules")
        }
        adj: dict[str, list[dict[str, Any]]] = defaultdict(list)
        for r in conn.execute(
            "SELECT importer, provider, import_order, is_public, is_meta, import_all, trace_facet, trace_fingerprint "
            "FROM module_imports ORDER BY importer, import_order"
        ):
            if args.only_public and not r["is_public"]:
                continue
            edge = {
                "from": r["importer"],
                "to": r["provider"],
                "order": r["import_order"],
                "isExported": bool(r["is_public"]),
                "isMeta": bool(r["is_meta"]),
                "importAll": bool(r["import_all"]),
                "trace_facet": r["trace_facet"],
                "trace_fingerprint": r["trace_fingerprint"],
            }
            if reverse:
                adj[r["provider"]].append(edge)
            else:
                adj[r["importer"]].append(edge)

        seen_depth: dict[str, int] = {resolved: 0}
        queue: deque[tuple[str, int]] = deque([(resolved, 0)])
        edges_out: list[dict[str, Any]] = []
        nodes_out: list[dict[str, Any]] = []

        while queue:
            cur, d = queue.popleft()
            if d >= max_depth:
                continue
            for edge in adj.get(cur, []):
                nxt = edge["from"] if reverse else edge["to"]
                meta = mod_meta.get(nxt)
                if not args.include_source_only and meta and meta["coverage_state"] == "source_only":
                    continue
                edges_out.append({**edge, "depth": d + 1})
                if nxt not in seen_depth:
                    seen_depth[nxt] = d + 1
                    nodes_out.append({
                        "module": nxt,
                        "depth": d + 1,
                        "indexed": meta is not None,
                        **(meta or {"package": None, "module_system": None, "coverage_state": "external_unindexed", "provenance": "external_unindexed"}),
                    })
                    queue.append((nxt, d + 1))

        return envelope(
            conn,
            command,
            {
                "target": args.target,
                "resolved": resolved,
                "level": "module",
                "found": True,
                "depth": args.depth,
                "node_count": len(nodes_out),
                "edge_count": len(edges_out),
                "nodes": nodes_out,
                "edges": edges_out,
            },
        )

    # Declaration-level traversal using indexed per-node lookups (zero full-table scans).
    root_sym_row = conn.execute("SELECT id, name FROM symbols WHERE name = ?", (resolved,)).fetchone()
    if root_sym_row is None:
        return envelope(
            conn,
            command,
            {
                "target": args.target,
                "resolved": resolved,
                "level": "decl",
                "found": True,
                "depth_limit": args.depth,
                "nodes": [],
                "edges": [],
            },
        )

    root_id = int(root_sym_row["id"])
    rk_int = REF_KIND_TO_INT.get(args.ref_kind) if args.ref_kind != "all" else None
    decl_meta_cache: dict[int, dict[str, Any] | None] = {}

    def get_decl_meta(sym_id: int) -> dict[str, Any] | None:
        if sym_id in decl_meta_cache:
            return decl_meta_cache[sym_id]
        r = conn.execute(
            """
            SELECT id, decl_name, user_name, module_name, decl_kind, visibility,
                   is_generated, is_private, provenance
            FROM decls WHERE id = ?
            """,
            (sym_id,),
        ).fetchone()
        if r is None:
            decl_meta_cache[sym_id] = None
            return None
        meta = {
            "decl_name": r["decl_name"],
            "user_name": r["user_name"],
            "module": r["module_name"],
            "decl_kind": r["decl_kind"],
            "visibility": r["visibility"],
            "is_generated": bool(r["is_generated"]),
            "is_private": bool(r["is_private"]),
            "provenance": r["provenance"],
        }
        decl_meta_cache[sym_id] = meta
        return meta

    seen_depth: dict[int, int] = {root_id: 0}
    queue: deque[tuple[int, str, str | None, int]] = deque([
        (root_id, resolved, (get_decl_meta(root_id) or {}).get("module"), 0)
    ])
    edges_out = []
    nodes_out = []

    while queue:
        cur_id, cur_name, cur_mod, d = queue.popleft()
        if d >= max_depth:
            continue
        if reverse:
            if rk_int is None:
                rows = conn.execute(
                    """
                    SELECT r.src_id AS nbr_id, s.name AS nbr_name, r.ref_kind AS rk,
                           dm.module_name AS nbr_mod
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.src_id
                    LEFT JOIN decls dm ON dm.id = r.src_id
                    WHERE r.dst_id = ?
                    ORDER BY s.name ASC, r.ref_kind ASC
                    """,
                    (cur_id,),
                ).fetchall()
            else:
                rows = conn.execute(
                    """
                    SELECT r.src_id AS nbr_id, s.name AS nbr_name, r.ref_kind AS rk,
                           dm.module_name AS nbr_mod
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.src_id
                    LEFT JOIN decls dm ON dm.id = r.src_id
                    WHERE r.dst_id = ? AND r.ref_kind = ?
                    ORDER BY s.name ASC, r.ref_kind ASC
                    """,
                    (cur_id, rk_int),
                ).fetchall()
        else:
            if rk_int is None:
                rows = conn.execute(
                    """
                    SELECT r.dst_id AS nbr_id, s.name AS nbr_name, r.ref_kind AS rk,
                           dm.module_name AS nbr_mod
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.dst_id
                    LEFT JOIN decls dm ON dm.id = r.dst_id
                    WHERE r.src_id = ?
                    ORDER BY s.name ASC, r.ref_kind ASC
                    """,
                    (cur_id,),
                ).fetchall()
            else:
                rows = conn.execute(
                    """
                    SELECT r.dst_id AS nbr_id, s.name AS nbr_name, r.ref_kind AS rk,
                           dm.module_name AS nbr_mod
                    FROM decl_refs r
                    JOIN symbols s ON s.id = r.dst_id
                    LEFT JOIN decls dm ON dm.id = r.dst_id
                    WHERE r.src_id = ? AND r.ref_kind = ?
                    ORDER BY s.name ASC, r.ref_kind ASC
                    """,
                    (cur_id, rk_int),
                ).fetchall()

        for r in rows:
            nxt_id = int(r["nbr_id"])
            nxt_name = str(r["nbr_name"])
            nxt_mod = r["nbr_mod"]
            rk_str = INT_TO_REF_KIND.get(int(r["rk"]), "value")
            meta = get_decl_meta(nxt_id)
            if meta is not None:
                if not args.include_generated and meta["is_generated"]:
                    continue
                if args.only_public and meta["is_private"]:
                    continue
                if not args.include_source_only and meta["provenance"] == "source_only":
                    continue
            if reverse:
                edge = {
                    "from": nxt_name,
                    "to": cur_name,
                    "ref_kind": rk_str,
                    "from_module": nxt_mod,
                    "to_module": cur_mod,
                    "depth": d + 1,
                }
            else:
                edge = {
                    "from": cur_name,
                    "to": nxt_name,
                    "ref_kind": rk_str,
                    "from_module": cur_mod,
                    "to_module": nxt_mod,
                    "depth": d + 1,
                }
            edges_out.append(edge)
            if nxt_id not in seen_depth:
                seen_depth[nxt_id] = d + 1
                nodes_out.append({
                    "decl_name": nxt_name,
                    "depth": d + 1,
                    "indexed": meta is not None,
                    **(meta or {"user_name": nxt_name, "module": None, "decl_kind": "unknown", "visibility": "unknown", "is_generated": None, "is_private": None, "provenance": "external_unindexed"}),
                })
                if meta is not None:
                    queue.append((nxt_id, nxt_name, nxt_mod, d + 1))

    return envelope(
        conn,
        command,
        {
            "target": args.target,
            "resolved": resolved,
            "level": "decl",
            "found": True,
            "depth": args.depth,
            "ref_kind": args.ref_kind,
            "node_count": len(nodes_out),
            "edge_count": len(edges_out),
            "nodes": nodes_out,
            "edges": edges_out,
        },
    )


def cmd_deps(args: argparse.Namespace) -> dict[str, Any]:
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        return _traverse_graph(conn, args, reverse=False, command="deps")
    finally:
        conn.close()


def cmd_used_by(args: argparse.Namespace) -> dict[str, Any]:
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        return _traverse_graph(conn, args, reverse=True, command="used-by")
    finally:
        conn.close()


def indexed_import_header(conn, name):
    row = conn.execute("SELECT coverage_state, object_path, has_duplicate_provider, module_system "
                       "FROM modules WHERE module_name=?", (name,)).fetchone()
    if row is None:
        return None, "absent"
    if row["has_duplicate_provider"]:
        return None, "duplicate_provider"
    if row["coverage_state"] != "compiled" or not row["object_path"]:
        return None, row["coverage_state"]
    rows = conn.execute("SELECT provider, import_order, is_public, is_meta, import_all "
                        "FROM module_imports WHERE importer=? ORDER BY import_order", (name,))
    edges = [dict(module=e[0], order=e[1], isExported=bool(e[2]), isMeta=bool(e[3]), importAll=bool(e[4]))
             for e in rows]
    if any(edge["order"] != i for i, edge in enumerate(edges)):
        return None, "invalid_import_order"
    return {"moduleSystem": bool(row["module_system"]), "importEdges": edges}, "compiled"


def cmd_import_impact(args: argparse.Namespace) -> dict[str, Any]:
    def measure(header):
        return import_impact(header, args.root, args.owner, args.position, args.replace_with, args.limit)

    if args.graph:
        raw = Path(args.graph).read_bytes()
        graph = ordered_import_headers(json.loads(raw))
        result = measure(lambda name: (graph[name]["importEdges"] if name in graph else None, "absent"))
        return dict(schema_version=SCHEMA_VERSION, command="import-impact",
                    snapshot={"graph_sha256": sha256_bytes(raw), "provenance": "supplied_import_graph"},
                    results=result)

    with closing(connect_db(Path(args.db).resolve(), readonly=True)) as conn:
        def indexed(name):
            row, state = indexed_import_header(conn, name)
            return (row["importEdges"] if row is not None else None), state

        return envelope(conn, "import-impact", measure(indexed))


def cmd_why_rebuild(args: argparse.Namespace) -> dict[str, Any]:
    """Explain observed trace facets separately from hypothetical rebuild predictions."""
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        provider = args.module
        prow = conn.execute("SELECT * FROM modules WHERE module_name = ?", (provider,)).fetchone()
        if prow is None:
            return envelope(
                conn,
                "why-rebuild",
                {
                    "module": provider,
                    "found": False,
                    "observed": None,
                    "hypothetical": None,
                },
            )

        reader_cache = {}

        def readers(name):
            if name not in reader_cache:
                reader_cache[name] = conn.execute(
                    "SELECT i.*, m.module_system, m.object_path, m.trace_status, m.coverage_state FROM module_imports i "
                    "JOIN modules m ON m.module_name=i.importer WHERE i.provider=? ORDER BY i.importer, i.import_order",
                    (name,)).fetchall()
            return reader_cache[name]

        # --- 1) OBSERVED trace facts (never mixed with hypothetical predictions) ---
        observed_facets: dict[str, dict[str, list[str]]] = defaultdict(lambda: defaultdict(list))
        for r in conn.execute(
            "SELECT module_name, facet, digest FROM module_lake_inputs WHERE provider = ? ORDER BY module_name",
            (provider,),
        ):
            if r["facet"] and r["digest"]:
                observed_facets[r["facet"]][r["digest"]].append(r["module_name"])

        mixed_facets = [
            {
                "facet": facet,
                "readers_by_digest": {dig: sorted(set(readers)) for dig, readers in sorted(by_dig.items())},
            }
            for facet, by_dig in sorted(observed_facets.items())
            if len(by_dig) > 1
        ]
        direct_importers_obs = []
        for r in readers(provider):
            direct_importers_obs.append({
                "consumer": r["importer"],
                "consumer_module_system": bool(r["module_system"]),
                "consumer_trace_status": r["trace_status"],
                "consumer_coverage_state": r["coverage_state"],
                "isExported": bool(r["is_public"]),
                "isMeta": bool(r["is_meta"]),
                "importAll": bool(r["import_all"]),
                "observed_trace_facet": r["trace_facet"],
                "observed_trace_fingerprint": r["trace_fingerprint"],
            })

        observed_section = {
            "provider_module_system": bool(prow["module_system"]),
            "provider_coverage_state": prow["coverage_state"],
            "provider_trace_status": prow["trace_status"],
            "provider_olean_hash": prow["olean_hash"],
            "provider_source_newer_than_olean": bool(prow["source_newer_than_olean"]),
            "observed_consumer_facets": {
                facet: {dig: sorted(set(readers)) for dig, readers in sorted(by_dig.items())}
                for facet, by_dig in sorted(observed_facets.items())
            },
            "mixed_import_fingerprints": mixed_facets,
            "direct_consumers": direct_importers_obs,
        }

        # Lake's four transitive traces can carry a change through a module
        # whose own elaboration stays fresh (ModuleImportInfo.addImport).
        edit_kind = args.edit
        modes = {"public", "meta", "all", "legacy"}
        affected = ({"all", "legacy"} if edit_kind == "proof-only" else
                    {"meta", "all", "legacy"} if edit_kind == "meta" else modes)
        if not prow["module_system"]:
            affected = modes
        rebuilt = {}
        stops = {}
        provider_known = bool(prow["object_path"]) and prow["coverage_state"] != "duplicate_provider"
        queue = deque([(provider, bool(prow["module_system"]), [], affected)] if provider_known else [])
        seen = {provider: set(affected)}
        depth_frontier = set()

        while queue:
            cur, cur_is_mod, path, changed = queue.popleft()
            if len(path) >= args.max_depth:
                if readers(cur):
                    depth_frontier.add(cur)
                continue
            for edge in readers(cur):
                if not edge["object_path"] or edge["coverage_state"] == "duplicate_provider":
                    continue
                cons = edge["importer"]
                cons_is_mod = bool(edge["module_system"])
                public, meta, private = bool(edge["is_public"]), bool(edge["is_meta"]), bool(edge["import_all"])
                normal_import = "meta" if meta else "public"
                all_import = "all" if private else normal_import
                direct_import = all_import if cons_is_mod else "legacy"
                rechecks = direct_import in changed
                if not rechecks:
                    reason = "module_public_artifact_unchanged" if edit_kind == "proof-only" else "import_facet_unchanged"
                elif direct_import == "legacy":
                    reason = "legacy_consumer_hashes_transitive_imports" if path else "legacy_consumer_hashes_importAllArts"
                elif private:
                    reason = "import_all_depends_on_private_artifact" if edit_kind == "proof-only" else "import_all_facet_changed"
                elif meta:
                    reason = "meta_import_facet_changed"
                else:
                    reason = "public_import_reexports_interface" if public else "direct_private_import_rechecks_consumer"
                step = {"from": cur, "to": cons, "from_module_system": cur_is_mod,
                        "to_module_system": cons_is_mod, "isExported": public, "isMeta": meta, "importAll": private,
                        "consumer_rechecks": rechecks, "input_facet": direct_import, "reason": reason}
                next_path = [*path, step]
                if rechecks:
                    rebuilt.setdefault(cons, {"consumer": cons, "consumer_module_system": cons_is_mod,
                                       "consumer_coverage_state": edge["coverage_state"], "hops": len(next_path),
                                       "reason": reason, "path": next_path})
                    stops.pop(cons, None)
                elif cons not in rebuilt:
                    stops.setdefault(cons, {"consumer": cons, "consumer_module_system": cons_is_mod,
                                            "provider": cur, "reason": reason})

                # Every edge forwards its provider's legacy and meta transitive
                # traces. Public and all traces each follow their own import table.
                forwarded = changed & {"legacy", "meta"}
                if all_import in changed:
                    forwarded.add("all")
                if public and normal_import in changed:
                    forwarded.add("public")
                new = forwarded - seen.get(cons, set())
                if new:
                    seen.setdefault(cons, set()).update(new)
                    queue.append((cons, cons_is_mod, next_path, new))
        stopped_at_boundary = list(stops.values())
        rebuilt_list = sorted(rebuilt.values(), key=lambda x: (x["hops"], x["consumer"]))
        target_report = None
        if args.target:
            if args.target == provider:
                target_report = {"target": provider, "predicted_rebuild": True, "hops": 0,
                                 "reason": "edited_provider", "path": []}
            elif not provider_known:
                target_report = {"target": args.target, "predicted_rebuild": None, "reason": "provider_header_unavailable"}
            elif not conn.execute("SELECT 1 FROM modules WHERE module_name=?", (args.target,)).fetchone():
                target_report = {"target": args.target, "predicted_rebuild": None, "reason": "target_outside_index"}
            elif args.target in rebuilt:
                target_report = {"target": args.target, "predicted_rebuild": True, **rebuilt[args.target]}
            else:
                stop_hit = [s for s in stopped_at_boundary if s["consumer"] == args.target]
                target_report = {
                    "target": args.target,
                    "predicted_rebuild": False,
                    "stopped_boundaries": stop_hit,
                }
                def dependencies(root):
                    rows = conn.execute("""WITH RECURSIVE deps(name) AS (
                        VALUES (?)
                        UNION
                        SELECT i.provider FROM deps d JOIN modules m ON m.module_name = d.name
                        JOIN module_imports i ON i.importer = d.name
                        WHERE m.object_path IS NOT NULL AND m.coverage_state != 'duplicate_provider'
                    ) SELECT d.name, m.object_path IS NULL OR m.coverage_state = 'duplicate_provider'
                      FROM deps d LEFT JOIN modules m ON m.module_name = d.name""", (root,))
                    return dict(rows)

                target_deps = dependencies(args.target)
                if depth_frontier.intersection(target_deps):
                    target_report.update(predicted_rebuild=None, reason="depth_limit")
                else:
                    missing = {name for name, unavailable in target_deps.items() if unavailable}
                    # In a valid import DAG, prerequisites of the edited provider
                    # cannot hide a reverse path to it through a missing header.
                    if missing:
                        missing.difference_update(dependencies(provider))
                    if missing:
                        target_report.update(predicted_rebuild=None, reason="incomplete_import_graph",
                                             missing_header_count=len(missing), missing_headers=sorted(missing)[:args.max_paths])

        caveats = ["Counts describe logical elaboration targets reached by the edited artifact's trace. "
                   "Further changes to a rebuilt reader's own outputs can cause additional rebuilds."]
        if edit_kind == "meta":
            caveats.append("Models changed executable IR with a stable public .olean. A change to code "
                           "exported in the public artifact is a public-interface edit.")
        if edit_kind == "proof-only":
            caveats.append(
                "Assumes the modular provider retains its public artifact and executable meta code. "
                "Theorem axiom sets, public equation lemmas and inferred defeq tags can change after a proof edit."
            )

        hypothetical_section = {
            "edit_kind": edit_kind,
            "depth_limited": bool(depth_frontier),
            "predicted_rebuilt_count": len(rebuilt_list),
            "predicted_rebuilt_module_system_count": sum(1 for r in rebuilt_list if r["consumer_module_system"]),
            "predicted_rebuilt_legacy_count": sum(1 for r in rebuilt_list if not r["consumer_module_system"]),
            "stopped_at_module_boundary_count": len(stopped_at_boundary),
            "stopped_at_module_boundary": stopped_at_boundary[: args.max_paths],
            "rebuilt_consumers": rebuilt_list[: args.max_paths],
            "target_explanation": target_report,
            "caveats": caveats,
        }

        return envelope(
            conn,
            "why-rebuild",
            {
                "module": provider,
                "found": True,
                "observed": observed_section,
                "hypothetical": hypothetical_section,
            },
        )
    finally:
        conn.close()


def cmd_coverage(args: argparse.Namespace) -> dict[str, Any]:
    conn = connect_db(Path(args.db).resolve(), readonly=True)
    try:
        pkg_where = "WHERE package = ?" if args.package else ""
        pkg_params = (args.package,) if args.package else ()

        by_pkg: dict[str, dict[str, int]] = defaultdict(lambda: defaultdict(int))
        for r in conn.execute(
            f"SELECT COALESCE(package, '<unknown>') AS pkg, coverage_state, module_system, has_duplicate_provider "
            f"FROM modules {pkg_where}",
            pkg_params,
        ):
            p = r["pkg"]
            by_pkg[p]["total"] += 1
            by_pkg[p][r["coverage_state"]] += 1
            if r["coverage_state"] != "source_only":
                by_pkg[p]["module_system" if r["module_system"] else "legacy"] += 1
            if r["has_duplicate_provider"]:
                by_pkg[p]["duplicate_providers"] += 1

        decl_where = "WHERE m.package = ?" if args.package else ""
        decl_stats: dict[str, int] = defaultdict(int)
        for r in conn.execute(
            f"""
            SELECT d.provenance, d.visibility, d.is_generated, d.axioms_source,
                   d.estimated_axioms_source, d.has_nonstandard_axioms, d.is_sorry
            FROM decls d
            LEFT JOIN modules m ON d.module_name = m.module_name
            {decl_where}
            """,
            pkg_params,
        ):
            decl_stats["total_decls"] += 1
            decl_stats[f"provenance_{r['provenance']}"] += 1
            decl_stats[f"visibility_{r['visibility']}"] += 1
            if r["is_generated"]:
                decl_stats["generated_decls"] += 1
            decl_stats[f"axioms_source_{r['axioms_source']}"] += 1
            if r["estimated_axioms_source"]:
                decl_stats[f"estimated_{r['estimated_axioms_source']}"] += 1
            if r["has_nonstandard_axioms"] == 1:
                decl_stats["nonstandard_axiom_decls"] += 1
            if r["is_sorry"] == 1:
                decl_stats["sorry_decls"] += 1

        lists: dict[str, Any] | None = None
        if args.include_lists:
            lists = {}
            for state in ("source_only", "stale_compiled", "deleted_source", "duplicate_provider"):
                and_pkg = "AND package = ?" if args.package else ""
                p = (state, args.package) if args.package else (state,)
                lists[state] = [
                    r["module_name"]
                    for r in conn.execute(
                        f"SELECT module_name FROM modules WHERE coverage_state = ? {and_pkg} ORDER BY module_name LIMIT ?",
                        (*p, args.limit),
                    )
                ]
            lists["duplicate_provider_details"] = [
                dict(r)
                for r in conn.execute(
                    """
                    SELECT module_name, provider_kind, package, object_path, source_path, is_selected, reason
                    FROM module_providers
                    WHERE is_duplicate = 1
                    ORDER BY module_name, id
                    LIMIT ?
                    """,
                    (args.limit,),
                )
            ]

        return envelope(
            conn,
            "coverage",
            {
                "package_filter": args.package,
                "by_package": {k: dict(sorted(v.items())) for k, v in sorted(by_pkg.items())},
                "declarations": dict(sorted(decl_stats.items())),
                "lists": lists,
            },
            package=args.package,
        )
    finally:
        conn.close()


# ---------------------------------------------------------------------------
# CLI Wiring
# ---------------------------------------------------------------------------


def build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)

    for cmd_name in ("build", "refresh"):
        p = sub.add_parser(cmd_name, help="Build or transactionally refresh the SQLite index")
        p.add_argument("--db", required=True, help="Path to SQLite index database")
        p.add_argument("--snapshot", help="Path to freeze_lean_imports.py snapshot.json")
        p.add_argument("--graph", help="Path to lean_import_graph.lean JSON output")
        p.add_argument("--olean-root", action="append", default=[], metavar="[PKG=]DIR",
                       help="Compiled .olean search root (repeatable)")
        p.add_argument("--source-root", action="append", default=[], metavar="[PKG=]DIR",
                       help="Lean source root for source-only coverage and freshness checks (repeatable)")
        p.add_argument("--verified-modules", help="Optional newline-separated module allowlist")
        p.add_argument("--axiom-audit", help="Optional JSONL checked axiom receipts")
        p.add_argument("--check-axioms", action="store_true",
                       help="Run checked Lean collectAxioms pass (slower; populates private theorem axioms)")
        p.add_argument("--snapshot-id", help="Explicit snapshot ID override")
        p.add_argument("--lean", help="Lean executable path")
        p.add_argument("--extractor", help="Path to extract_lean_index.lean")
        p.add_argument("--batch-size", type=int, default=256,
                       help="Modules per Lean extractor subprocess batch (default: 256)")
        p.add_argument("--jobs", type=int, default=4,
                       help="Parallel Lean extractor batch workers (default: 4)")
        p.add_argument("--full", action="store_true", help="Force full re-extraction without reusing unchanged stamps")
        p.add_argument("--allow-displaced", action="store_true",
                       help="Mark changed artifacts stale, defer vanished ENOENT artifacts, and withhold source-only entries that change during refresh")
        p.add_argument("--modules", action="append", default=[], metavar="MOD[,MOD...]",
                       help="Incrementally refresh only the named module(s) in an existing DB (repeatable)")
        p.add_argument("--catalogue", help="Incrementally refresh only modules listed in a JSON catalogue ('providers' or 'modules')")

    p_find = sub.add_parser("find", help="Search indexed declarations (defaults to public compiled candidates)")
    p_find.add_argument("--db", required=True)
    p_find.add_argument("query", nargs="?", default="", help="Optional substring/name/head query")
    p_find.add_argument("--kind", help="Filter by decl_kind (theorem, def, abbrev, structure, class, instance, axiom, ...)")
    p_find.add_argument("--kernel-kind", help="Filter by kernel_kind (theorem, def, axiom, opaque, induct, ctor, rec, quot)")
    p_find.add_argument("--head", help="Filter by exact goal head constant")
    p_find.add_argument("--visibility", choices=["public", "protected", "private"], help="Filter by visibility")
    p_find.add_argument("--module", help="Filter by module name (supports trailing * prefix wildcard)")
    p_find.add_argument("--package", help="Filter by package name")
    p_find.add_argument("--provenance", choices=["compiled_snapshot", "source_only"])
    p_find.add_argument("--include-generated", action="store_true", help="Include compiler-generated declarations")
    p_find.add_argument("--include-private", action="store_true", help="Include private declarations")
    p_find.add_argument("--include-source-only", action="store_true", help="Include unbuilt source-only hits")
    p_find.add_argument("--nonstandard-axioms-only", action="store_true", help="Only verified nonstandard-axiom decls")
    p_find.add_argument("--sorry-only", action="store_true", help="Only decls referencing sorryAx")
    p_find.add_argument("--for-module", help="Derive import suggestions relative to this caller module's ordered visible closure")
    p_find.add_argument("--limit", type=int, default=50)
    p_find.add_argument("--offset", type=int, default=0)

    p_show = sub.add_parser("show", help="Show detailed metadata for a declaration or module")
    p_show.add_argument("--db", required=True)
    p_show.add_argument("--expression", choices=("type", "value", "both"),
                        help="read full kernel expressions from the exact indexed artifact")
    p_show.add_argument("--lean", help="Lean executable matching the indexed snapshot for expression reads")
    p_show.add_argument("target", help="Declaration name, user name, or module name")
    p_show.add_argument("--for-module", help="Derive import suggestion relative to this caller module")
    p_show.add_argument("--include-generated", action="store_true")
    p_show.add_argument("--max-refs", type=int, default=100)

    for p in (p_find, p_show):
        p.add_argument("--phase", choices=("name", "runtime", "meta"), default="name",
                       help="With --for-module, check name lookup or executable import access in a local definition")

    for cmd_name, help_text in (
        ("deps", "Show forward module or declaration dependencies"),
        ("used-by", "Show reverse module or declaration dependents"),
    ):
        p = sub.add_parser(cmd_name, help=help_text)
        p.add_argument("--db", required=True)
        p.add_argument("target", help="Module or declaration name")
        p.add_argument("--level", choices=["auto", "module", "decl"], default="auto")
        p.add_argument("--depth", type=int, default=1, help="Traversal depth (0 for full transitive closure)")
        p.add_argument("--ref-kind", choices=["all", "type", "value"], default="all")
        p.add_argument("--only-public", action="store_true")
        p.add_argument("--include-generated", action="store_true")
        p.add_argument("--include-source-only", action="store_true")

    p_impact = sub.add_parser("import-impact", help="Count reachable modules after editing one import occurrence")
    dataset = p_impact.add_mutually_exclusive_group(required=True)
    dataset.add_argument("--db", help="Read checked headers from one index snapshot")
    dataset.add_argument("--graph", help="Read the ordered graph emitted by lean_import_graph.lean")
    p_impact.add_argument("root", help="Module whose dependency closure is measured")
    p_impact.add_argument("owner", help="Module containing the import")
    p_impact.add_argument("position", type=int, help="Zero-based position in the compiled header, including implicit imports")
    p_impact.add_argument("--replace-with", help="Replacement provider. Omit to drop the occurrence.")
    p_impact.add_argument("--limit", type=int, default=20, help="Maximum number of added and removed names to show")

    p_why = sub.add_parser("why-rebuild", help="Separate observed Lake trace facets from hypothetical rebuild propagation")
    p_why.add_argument("--db", required=True)
    p_why.add_argument("module", help="Changed provider module name")
    p_why.add_argument("--edit", choices=["proof-only", "public-interface", "meta", "axiom-change"],
                       default="proof-only")
    p_why.add_argument("--target", help="Optional specific consumer module to explain")
    p_why.add_argument("--max-depth", type=int, default=64)
    p_why.add_argument("--max-paths", type=int, default=100)

    p_cov = sub.add_parser("coverage", help="Report snapshot coverage, staleness, duplicates, and axiom provenance")
    p_cov.add_argument("--db", required=True)
    p_cov.add_argument("--package", help="Optional package filter")
    p_cov.add_argument("--include-lists", action="store_true", help="Include lists of non-compiled/stale/duplicate modules")
    p_cov.add_argument("--limit", type=int, default=100)

    return parser


def dispatch(args: argparse.Namespace) -> dict[str, Any]:
    if args.command in ("build", "refresh"):
        return build_or_refresh_index(args)
    if args.command == "find":
        return cmd_find(args)
    if args.command == "show":
        return cmd_show(args)
    if args.command == "deps":
        return cmd_deps(args)
    if args.command == "used-by":
        return cmd_used_by(args)
    if args.command == "import-impact":
        return cmd_import_impact(args)
    if args.command == "why-rebuild":
        return cmd_why_rebuild(args)
    if args.command == "coverage":
        return cmd_coverage(args)
    raise ValueError(f"unknown command: {args.command}")


def main(argv: list[str] | None = None) -> int:
    parser = build_parser()
    args = parser.parse_args(argv)
    try:
        result = dispatch(args)
    except Exception as exc:
        err = {"schema_version": SCHEMA_VERSION, "error": str(exc), "command": getattr(args, "command", None)}
        print(json.dumps(err, indent=2), file=sys.stderr)
        return 1
    print(json.dumps(result, indent=2, ensure_ascii=False))
    return 0


if __name__ == "__main__":
    sys.exit(main())
