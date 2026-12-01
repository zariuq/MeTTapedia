#!/usr/bin/env python3
"""Diagnostic, codemod, and diff-audit utilities for the Lean 4.36.0 migration.

Subcommands:
  diagnose  Parse a lake build log and cluster all errors/warnings by pattern
  codemod   Apply a dry-runnable regex replacement across .lean files
  audit     Audit git diff against a baseline commit for sorry/admit/axiom/backward additions
"""

from __future__ import annotations

import argparse
import json
import re
import subprocess
from collections import Counter, defaultdict
from pathlib import Path

ERR_RE = re.compile(
    r"^(?:error:\s*|warning:\s*)?([^\s:]+\.lean):(\d+):(\d+):\s*(error|warning)(?:\(([^)]+)\))?:\s*(.*)$"
)
WARN_PREFIX_RE = re.compile(r"^(error|warning):\s*([^\s:]+\.lean):(\d+):(\d+):\s*(.*)$")
BAD_IMPORT_RE = re.compile(r"^(error):\s*([^\s:]+\.lean):\s*(bad import .*)$")


def normalize_msg(msg: str) -> str:
    """Cluster diagnostic messages by normalizing metavariables and suffixes."""
    s = msg.strip()
    if any(
        k in s
        for k in [
            "Unknown identifier",
            "unknown identifier",
            "Unknown constant",
            "unknown constant",
            "Unknown namespace",
            "has been deprecated",
            "Invalid field",
            "unknown field",
            "failed to synthesize",
            "Type mismatch",
            "type mismatch",
            "Application type mismatch",
            "Tactic `",
            "unsolved goals",
            "Function expected",
            "unknown tactic",
        ]
    ):
        s = re.sub(r"\?m\.\d+", "?m", s)
        s = re.sub(r"✝[⁰¹²³⁴⁵⁶⁷⁸⁹]*", "✝", s)
        return s[:160]
    s = re.sub(r"\?m\.\d+", "?m", s)
    s = re.sub(r"\b\d+\b", "<N>", s)
    return s[:140]


def cmd_diagnose(args: argparse.Namespace) -> None:
    text = Path(args.log).read_text(errors="ignore").replace("\r", "\n")
    lines = text.splitlines()
    errors = []
    warnings = []
    failed_targets = []
    i = 0
    while i < len(lines):
        ln = lines[i]
        if ln.startswith("✖ "):
            failed_targets.append(ln)
        m = ERR_RE.match(ln)
        m2 = None
        m3 = None
        if m:
            fpath, lno, col, sev, code, msg = m.groups()
        else:
            m2 = WARN_PREFIX_RE.match(ln)
            if m2:
                sev, fpath, lno, col, msg = m2.groups()
                code = ""
            else:
                m3 = BAD_IMPORT_RE.match(ln)
                if m3:
                    sev, fpath, msg = m3.groups()
                    lno, col, code = "1", "1", "bad-import"
        if m or m2 or m3:
            extra = []
            j = i + 1
            while j < len(lines) and j <= i + 3:
                nxt = lines[j]
                if (
                    not nxt.strip()
                    or ERR_RE.match(nxt)
                    or nxt.startswith(("✖ ", "ℹ ", "✔ ", "error: build failed"))
                ):
                    break
                extra.append(nxt.strip())
                j += 1
            full_msg = msg + (" | " + " ".join(extra[:2]) if extra else "")
            rec = {
                "file": fpath,
                "line": int(lno),
                "col": int(col),
                "sev": sev,
                "code": code or "",
                "msg": msg,
                "full": full_msg[:260],
                "cluster": normalize_msg(msg),
            }
            if sev == "error":
                errors.append(rec)
            else:
                warnings.append(rec)
        i += 1

    clusters: dict[str, list[dict]] = defaultdict(list)
    by_file: Counter = Counter()
    for e in errors:
        key = f"[{e['code']}] {e['cluster']}" if e["code"] else e["cluster"]
        clusters[key].append(e)
        by_file[e["file"]] += 1

    w_clusters: dict[str, list[dict]] = defaultdict(list)
    for w in warnings:
        if "deprecated" in w["msg"].lower():
            w_clusters[w["cluster"]].append(w)

    out = {
        "failed_targets": len(failed_targets),
        "total_errors": len(errors),
        "unique_error_files": len(by_file),
        "total_warnings": len(warnings),
        "deprecation_warnings": sum(len(v) for v in w_clusters.values()),
        "top_error_clusters": [
            {
                "count": len(v),
                "files": len({x["file"] for x in v}),
                "pattern": k,
                "samples": [f"{x['file']}:{x['line']} :: {x['full'][:160]}" for x in v[:3]],
            }
            for k, v in sorted(clusters.items(), key=lambda kv: -len(kv[1]))[: args.limit]
        ],
        "top_error_files": by_file.most_common(20),
        "top_deprecations": [
            {"count": len(v), "pattern": k, "sample": f"{v[0]['file']}:{v[0]['line']}"}
            for k, v in sorted(w_clusters.items(), key=lambda kv: -len(kv[1]))[:15]
        ],
    }
    print(json.dumps(out, indent=2))


def cmd_codemod(args: argparse.Namespace) -> None:
    pat = re.compile(args.pattern, re.MULTILINE)
    if args.files_from:
        paths = [Path(p.strip()) for p in Path(args.files_from).read_text().splitlines() if p.strip()]
    else:
        paths = sorted(Path(args.root).rglob("*.lean"))
    changed = 0
    total_hits = 0
    for p in paths:
        if not p.is_file():
            continue
        txt = p.read_text(errors="ignore")
        new_txt, n = pat.subn(args.replace, txt)
        if n > 0:
            changed += 1
            total_hits += n
            if not args.dry_run:
                p.write_text(new_txt)
            if changed <= 25:
                print(f"  {'[DRY]' if args.dry_run else '[FIX]'} {p} ({n} hits)")
    print(f"Summary: {total_hits} replacements across {changed} files (dry_run={args.dry_run})")


def cmd_audit(args: argparse.Namespace) -> None:
    repo = Path(args.repo)
    diff = subprocess.check_output(
        ["git", "-C", str(repo), "diff", args.base, "--", "*.lean"], text=True, errors="ignore"
    )
    bad: Counter = Counter()
    samples: dict[str, list[str]] = defaultdict(list)
    cur_file = ""
    pat = re.compile(
        r"\b(sorry|native_decide|theorem_wanted)\b|(?<![A-Za-z0-9_])admit(?![A-Za-z0-9_?'])|_wanted\b|^\s*(?:private\s+|protected\s+)?axiom\s+|set_option\s+backward\."
    )
    for ln in diff.splitlines():
        if ln.startswith("+++ b/"):
            cur_file = ln[6:]
            continue
        if ln.startswith("+") and not ln.startswith("+++"):
            code = ln[1:].split("--", 1)[0]
            for m in pat.finditer(code):
                tok = m.group(0).strip()
                bad[tok] += 1
                if len(samples[tok]) < 5:
                    samples[tok].append(f"{cur_file}: {ln[1:].strip()[:120]}")
    print(json.dumps({"counts": dict(bad), "samples": dict(samples)}, indent=2))


def main() -> None:
    p = argparse.ArgumentParser(description="Lean 4.36.0 migration diagnostics and audit tool")
    sub = p.add_subparsers(dest="cmd", required=True)

    pd = sub.add_parser("diagnose")
    pd.add_argument("log")
    pd.add_argument("--limit", type=int, default=25)
    pd.set_defaults(func=cmd_diagnose)

    pc = sub.add_parser("codemod")
    pc.add_argument("pattern")
    pc.add_argument("replace")
    pc.add_argument("--root", required=True)
    pc.add_argument("--files-from", default=None)
    pc.add_argument("--dry-run", action="store_true")
    pc.set_defaults(func=cmd_codemod)

    pa = sub.add_parser("audit")
    pa.add_argument("--repo", default=".")
    pa.add_argument("--base", default="HEAD")
    pa.set_defaults(func=cmd_audit)

    args = p.parse_args()
    args.func(args)


if __name__ == "__main__":
    main()
