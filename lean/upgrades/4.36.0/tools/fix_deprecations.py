#!/usr/bin/env python3
"""Exact position-anchored Lean 4.36 deprecation rewriter.

Parses Lean 4.36 deprecation warnings carrying `Hint: Replace the deprecated name:`
with Unicode strikethrough (U+0335) / underline (U+0332) diff hints, verifies every
replacement matches the exact token at `(file, line, col)` before editing, and
applies edits right-to-left per line so multiple rewrites on one line never drift.
"""

from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys
from collections import Counter, defaultdict

HINT_PAT = re.compile(
    r"^warning: ([^\n:]+):(\d+):(\d+): `([^`]+)` has been deprecated: Use `([^`]+)` instead\n"
    r"(?:(?!warning:|error:|info:|✔|✖|⚠).*\n)*?"
    r"Hint: Replace the deprecated name:\n  ([^\n]+)",
    re.M,
)

# Conservative skip list for hints that can change dot-notation / universe syntax
# or require manual inspection.
DEFAULT_SKIP_OLD = {
    "MeasureTheory.Measure.smul_apply",  # dot notation `μ.smul_apply`
    "MeasureTheory.Measure.add_apply",   # potential unqualified `add_apply` ambiguity
    "Symmetric",                         # `Std.Symm` is a typeclass, not a bare Prop def
    "CategoryTheory.CategoryOfElements.ext",  # check manually for arg shape
}


def parse_diff_hint(hint: str) -> tuple[str, str]:
    old: list[str] = []
    new: list[str] = []
    i = 0
    n = len(hint)
    while i < n:
        ch = hint[i]
        nxt = hint[i + 1] if i + 1 < n else ""
        if nxt == "\u0335":  # combining short stroke overlay (deleted)
            old.append(ch)
            i += 2
        elif nxt == "\u0332":  # combining low line (inserted)
            new.append(ch)
            i += 2
        else:
            old.append(ch)
            new.append(ch)
            i += 1
    return "".join(old), "".join(new)


def is_dot_notation(line: str, idx: int) -> bool:
    return idx > 0 and line[idx - 1] == "."


def collect_edits(
    log_paths: list[pathlib.Path],
    root: pathlib.Path,
    prefix: str,
    include_dot: bool = False,
    only_old: set[str] | None = None,
    skip_old: set[str] | None = None,
) -> tuple[dict[pathlib.Path, list[tuple[int, int, str, str, str, str]]], Counter, int]:
    """Return per-file list of (line_idx_0, col_0, old_tok, new_tok, old_fq, new_fq)."""
    edits_by_file: dict[pathlib.Path, list[tuple[int, int, str, str, str, str]]] = defaultdict(list)
    seen: set[tuple[str, int, int]] = set()
    counts: Counter = Counter()
    skipped = 0
    skip_set = skip_old if skip_old is not None else DEFAULT_SKIP_OLD

    file_cache: dict[pathlib.Path, list[str]] = {}

    for log_path in log_paths:
        txt = log_path.read_text(encoding="utf-8", errors="replace")
        for m in HINT_PAT.finditer(txt):
            rel, line_s, col_s, old_fq, new_fq, hint = m.groups()
            if prefix and not rel.startswith(prefix):
                continue
            if only_old and old_fq not in only_old:
                continue
            if old_fq in skip_set:
                skipped += 1
                continue
            line_no = int(line_s)
            col_no = int(col_s)
            key = (rel, line_no, col_no)
            if key in seen:
                continue
            seen.add(key)

            old_tok, new_tok = parse_diff_hint(hint)
            if not old_tok or not new_tok or old_tok == new_tok:
                skipped += 1
                continue

            fpath = root / rel
            if not fpath.exists():
                skipped += 1
                continue
            if fpath not in file_cache:
                file_cache[fpath] = fpath.read_text(encoding="utf-8").splitlines(keepends=True)
            lines = file_cache[fpath]
            if line_no < 1 or line_no > len(lines):
                skipped += 1
                continue
            ln = lines[line_no - 1]
            idx = None
            if ln[col_no : col_no + len(old_tok)] == old_tok:
                idx = col_no
            elif col_no > 0 and ln[col_no - 1 : col_no - 1 + len(old_tok)] == old_tok:
                idx = col_no - 1
            if idx is None:
                skipped += 1
                continue
            if not include_dot and is_dot_notation(ln, idx) and "." not in new_tok:
                # e.g. `h.foo` where replacement is a root theorem `bar` (not dot-compatible)
                if "." in old_fq:
                    skipped += 1
                    continue

            edits_by_file[fpath].append((line_no - 1, idx, old_tok, new_tok, old_fq, new_fq))
            counts[(old_fq, new_fq)] += 1

    return edits_by_file, counts, skipped


def apply_edits(
    edits_by_file: dict[pathlib.Path, list[tuple[int, int, str, str, str, str]]],
    dry_run: bool,
) -> tuple[int, int]:
    files_changed = 0
    total_rewrites = 0
    for fpath, edits in sorted(edits_by_file.items()):
        lines = fpath.read_text(encoding="utf-8").splitlines(keepends=True)
        by_line: dict[int, list[tuple[int, str, str]]] = defaultdict(list)
        for line_idx, col_idx, old_tok, new_tok, _, _ in edits:
            by_line[line_idx].append((col_idx, old_tok, new_tok))

        changed = False
        for line_idx, line_edits in by_line.items():
            # Apply right-to-left so earlier column offsets stay valid; skip overlaps.
            line_edits.sort(key=lambda t: t[0], reverse=True)
            ln = lines[line_idx]
            last_start = len(ln) + 1
            for col_idx, old_tok, new_tok in line_edits:
                end = col_idx + len(old_tok)
                if end > last_start:
                    continue
                if ln[col_idx:end] != old_tok:
                    continue
                ln = ln[:col_idx] + new_tok + ln[end:]
                last_start = col_idx
                total_rewrites += 1
                changed = True
            lines[line_idx] = ln

        if changed:
            files_changed += 1
            if not dry_run:
                fpath.write_text("".join(lines), encoding="utf-8")
    return files_changed, total_rewrites


def main() -> int:
    ap = argparse.ArgumentParser(description="Apply exact Lean 4.36 deprecation hints from build logs.")
    ap.add_argument("--root", type=pathlib.Path, required=True, help="Lean package root (e.g. lean/mettapedia)")
    ap.add_argument("--prefix", default="Mettapedia/", help="Only rewrite files starting with this relative prefix")
    ap.add_argument("--apply", action="store_true", help="Write changes (default is dry-run)")
    ap.add_argument("--include-dot", action="store_true", help="Also rewrite dot-notation occurrences")
    ap.add_argument("--only", nargs="*", help="Only rewrite these fully-qualified deprecated names")
    ap.add_argument("--json-out", type=pathlib.Path, help="Optional JSON summary output")
    ap.add_argument("logs", nargs="+", type=pathlib.Path, help="Build log files")
    args = ap.parse_args()

    edits_by_file, counts, skipped = collect_edits(
        args.logs,
        args.root,
        args.prefix,
        include_dot=args.include_dot,
        only_old=set(args.only) if args.only else None,
    )
    files_changed, total_rewrites = apply_edits(edits_by_file, dry_run=not args.apply)
    summary = {
        "mode": "apply" if args.apply else "dry-run",
        "files_changed": files_changed,
        "total_rewrites": total_rewrites,
        "skipped": skipped,
        "top_pairs": [{"old": o, "new": n, "count": c} for (o, n), c in counts.most_common(30)],
    }
    print(json.dumps(summary, indent=2))
    if args.json_out:
        args.json_out.write_text(json.dumps(summary, indent=2) + "\n", encoding="utf-8")
    return 0


if __name__ == "__main__":
    sys.exit(main())
