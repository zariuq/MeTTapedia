#!/usr/bin/env python3
"""Emit kernel-checked body agreement obligations for the generated native guest.

The C syntax candidates and authored source candidates are independent inputs.
The shared Boolean certificate accepts only successful, identical operational
lowerings. These certificates do not supply execution correspondence.
"""
from __future__ import annotations
import argparse
import re
from collections.abc import Callable
from pathlib import Path
from gen_native_ops_c_snapshot import (
    NATIVE_ROOT, charlist, parse_native_c, q, seq, tokens,
)
from gen_native_ops_c_header_certificates import Point, lean_point, scan_piece

ROOT = Path(__file__).resolve().parents[1]
DESTINATION = ROOT / "Mettapedia/GSLT/LanguageDef"
PREFIX = "Mettapedia.GSLT.LanguageDef"
SEGMENT_THRESHOLD = 13000
SEGMENT_SIZE = 256


def render_lex_rows(command: str, rows: list[str]) -> list[str]:
    blocks = []
    for start in range(0, len(rows), 16):
        blocks += [f"{command} [", ",\n".join(rows[start:start + 16]), "]", ""]
    return blocks


def balanced_join(nodes: list[str], join: Callable[[str, str], str]) -> str:
    if len(nodes) == 1:
        return nodes[0]
    middle = len(nodes) // 2
    left = balanced_join(nodes[:middle], join)
    right = balanced_join(nodes[middle:], join)
    return join(left, right)


def index_intervals(indices: set[int]) -> list[tuple[int, int]]:
    intervals = []
    for index in sorted(indices):
        if intervals and intervals[-1][1] == index:
            intervals[-1] = intervals[-1][0], index + 1
        else:
            intervals.append((index, index + 1))
    return intervals


def segmented_lexer(index: int, characters: str) -> str:
    """Propose ordered lexer receipts whose composition is checked in Lean."""
    target = f"{index:03d}"
    stem = f"function_{target}"
    point = Point()
    rows, emitted = [], []
    token_names = {}
    local_indices = set()
    declarations = []
    for number, start in enumerate(range(0, len(characters), SEGMENT_SIZE)):
        piece = characters[start:start + SEGMENT_SIZE]
        before = lean_point(point) if number == 0 else f"{stem}_lexPiece_{number - 1:03d}_after"
        point, output = scan_piece(point, piece)
        emitted.extend(output)
        names = []
        for kind, spelling in output:
            if kind == "identifier":
                local = re.fullmatch(r"gslt_v(0|[1-9][0-9]*)", spelling)
                if local is not None:
                    local_index = int(local[1])
                    local_indices.add(local_index)
                    names.append(f"{stem}_local_{local_index:03d}")
                    continue
            key = kind, spelling
            if key not in token_names:
                name = f"{stem}_lexToken_{len(token_names):03d}"
                token_names[key] = name
                declarations.append(
                    f"private def {name} : Token := .{kind} (native_c_characters% {q(spelling)})")
            names.append(token_names[key])
        name = f"{stem}_lexPiece_{number:03d}"
        characters_name = f"{stem}_characters_block_{number:03d}"
        rows.append(
            f"  {name} ({characters_name}) ({seq(names)}) ({before}) ({lean_point(point)})")
    if point != Point():
        raise ValueError(f"function {index} ends inside a lexer token: {point}")
    if emitted != [(token.kind, token.value) for token in tokens(characters)]:
        raise ValueError(f"function {index} lexer candidates disagree")

    root = f"{stem}_lexJoin_{len(rows) - 2:03d}"
    lines = ["attribute [local irreducible] LexSegmentAgreement", ""]
    lines += declarations + [""]
    if local_indices:
        spans = ", ".join(f"{start} to {end}" for start, end in index_intervals(local_indices))
        lines += [f"native_c_local_tokens {stem}_local [{spans}]", ""]
    lines += render_lex_rows("native_c_lex_pieces", rows)
    lines += [f"native_c_lex_tree {stem}_lexPiece {stem}_lexJoin {len(rows)}", ""]
    lines += [
        f"theorem {stem}_lexer_characters_exact :",
        f"    {root}_chars = {stem}_characters := by rfl", "",
        f"theorem {stem}_lexer_tokens_exact :",
        f"    {root}_tokens = functionTokens_{target} := by rfl", "",
        f"theorem {stem}_characters_lexed :",
        f"    lex {stem}_characters = .ok functionTokens_{target} := by",
        f"  exact {stem}_lexer_characters_exact ▸",
        f"    {stem}_lexer_tokens_exact ▸ lex_checked_complete {root}_checked", "",
    ]
    return "\n".join(lines)


def render_characters(name: str, characters: str, segmented: bool) -> str:
    if not segmented:
        return f"def {name} : List Char := {charlist(characters)}"
    lines, names = [], []
    for start in range(0, len(characters), SEGMENT_SIZE):
        block = f"{name}_block_{len(names):03d}"
        contents = characters[start:start + SEGMENT_SIZE]
        lines.append(f"private def {block} : List Char := native_c_characters% {q(contents)}")
        names.append(block)
    original = balanced_join(names, lambda left, right: f"({left} ++ {right})")
    lines.extend(["", f"def {name} : List Char := {original}"])
    return "\n".join(lines)


def render(index: int, characters: str) -> str:
    target = f"{index:03d}"
    source = f"{index + 21:03d}"
    segmented = len(characters) > SEGMENT_THRESHOLD
    lex_import = f"import {PREFIX}.NativeOpsCLexReplay\n" if segmented else ""
    chars = render_characters(f"function_{target}_characters", characters, segmented)
    lex_rows = segmented_lexer(index, characters) + "\n" if segmented else ""
    lex_proof = (f"\n  using function_{target}_characters_lexed with text_body_agreement_of_parts"
                 if segmented else "")
    return f"""{lex_import}import {PREFIX}.NativeOpsCBodyReplay
import {PREFIX}.NativeOpsCGuestFunction{target}
import {PREFIX}.NativeOpsCGuestRepresentation

/-! Generated original-character/body certificate; execution correspondence is separate. -/

set_option autoImplicit false
set_option maxRecDepth {1000000 if len(characters) > 100000 else 100000}
set_option maxHeartbeats 4000000
set_option Elab.async false

namespace {PREFIX}.NativeOpsCGuest

open NativeOps NativeOps.NativeC

native_c_body_check function_{target} (representation) (NativeOpsSourceGuestSnapshot.function_{source})

{chars}

{lex_rows}native_c_body_replay function_{target}
  (candidateTypeNames) (representation) (function_{target}_characters)
  (functionTokens_{target}) (NativeOpsSourceGuestSnapshot.function_{source}){lex_proof}

end {PREFIX}.NativeOpsCGuest
"""


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--write", action="store_true")
    mode.add_argument("--check", action="store_true")
    parser.add_argument("--indices", default=",".join(str(i) for i in range(53)))
    parser.add_argument("--native", type=Path, default=NATIVE_ROOT)
    args = parser.parse_args()
    indices = [int(value) for value in args.indices.split(",")]
    if len(set(indices)) != len(indices) or any(not 0 <= i < 53 for i in indices):
        parser.error("indices must be distinct values from 0 through 52")
    parsed = parse_native_c(args.native)
    changed = []
    for index in indices:
        path = DESTINATION / f"NativeOpsCGuestBodyAgreement{index:03d}.lean"
        expected = render(index, parsed.function_text(index))
        if args.write:
            path.write_text(expected)
        elif not path.exists() or path.read_text() != expected:
            changed.append(path.name)
    if changed:
        raise SystemExit("stale body certificates: " + ", ".join(changed))
    print(f"{len(indices)} body certificate sources current; Lean acceptance checked separately")


if __name__ == "__main__":
    main()
