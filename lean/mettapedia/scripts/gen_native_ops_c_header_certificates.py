#!/usr/bin/env python3
"""Produce kernel-checkable original-character certificates for the native header.

The producer is untrusted. Every emitted character-block transition is checked
against the existing C lexer for an arbitrary preceding token accumulator.
The shared accumulator theorem reduces each universal obligation to a closed
empty-history check, discharged by the Lean kernel.
Complete parsing and the full declaration-layout condition are separate checks.
"""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path

import gen_native_ops_c_snapshot as candidate

DEST = candidate.DESTINATION / "NativeOpsCGuestHeaderAdmission.lean"
BLOCK_SIZE = 256


@dataclass
class Point:
    mode: str = "idle"
    current: str = ""
    pair: str = ""

    def copy(self):
        return Point(self.mode, self.current, self.pair)


def letter(c):
    return "A" <= c <= "Z" or "a" <= c <= "z" or c == "_"


def digit(c):
    return "0" <= c <= "9"


def scan_piece(before, characters):
    """Independent candidate transcription of the small lexer state machine."""
    point, emitted = before.copy(), []

    def emit(kind, text):
        emitted.append((kind, text))
        point.mode, point.current, point.pair = "idle", "", ""

    def idle(c):
        if c in " \t\n\r\v\f":
            return
        if letter(c):
            point.mode, point.current = "identifier", c
        elif digit(c):
            point.mode, point.current = "number", c
        elif c == '"':
            point.mode, point.current = "quoted", ""
        elif c == "/":
            point.mode = "slash"
        elif c in "-+=!<>&|*%^":
            point.mode, point.pair = "pair", c
        elif c in "(){}[].,;:?#~":
            emit("punctuation", c)
        else:
            raise ValueError(f"unsupported character {c!r}")

    for c in characters:
        mode = point.mode
        if mode == "idle":
            idle(c)
        elif mode == "identifier":
            if letter(c) or digit(c):
                point.current += c
            else:
                emit("identifier", point.current)
                idle(c)
        elif mode == "number":
            if digit(c):
                point.current += c
            elif letter(c):
                raise ValueError("nondecimal numeral")
            else:
                emit("number", point.current)
                idle(c)
        elif mode == "quoted":
            if c == '"':
                emit("quoted", point.current)
            elif c == "\\" or c < " ":
                raise ValueError("unsupported quoted character")
            else:
                point.current += c
        elif mode == "slash":
            if c == "/":
                point.mode = "lineComment"
            elif c == "*":
                point.mode = "blockComment"
            else:
                emit("punctuation", "/")
                idle(c)
        elif mode == "lineComment":
            if c == "\n":
                point.mode = "idle"
        elif mode == "blockComment":
            if c == "*":
                point.mode = "commentStar"
        elif mode == "commentStar":
            if c == "/":
                point.mode = "idle"
            elif c != "*":
                point.mode = "blockComment"
        elif mode == "pair":
            first = point.pair
            if first + c in {"->", "++", "--", "<<", ">>", "&&", "||"} or c == "=":
                emit("punctuation", first + c)
            else:
                emit("punctuation", first)
                idle(c)
        else:
            raise ValueError(mode)
    return point, emitted


def lean_point(point):
    mode = f"(.pair (Char.ofNat {ord(point.pair)}))" if point.mode == "pair" else "." + point.mode
    return "⟨" + mode + ", " + candidate.charlist(point.current[::-1]) + ", none⟩"


def lean_tokens(tokens):
    return candidate.seq("." + kind + " " + candidate.charlist(text) for kind, text in tokens)


def render(native, probe_pieces=None):
    path = native / "src/generated/vibe_itp_native_kernel_v1.generated.h"
    text = path.read_text()
    if not text.isascii():
        raise ValueError("the current generated C header is not ASCII")
    pieces = [text[i:i + BLOCK_SIZE] for i in range(0, len(text), BLOCK_SIZE)]
    if probe_pieces is not None:
        pieces = pieces[:probe_pieces]
    point, nodes, all_tokens = Point(), [], []
    lines = [
        "import Mettapedia.GSLT.LanguageDef.NativeOpsCGuestHeaderLayout",
        "import Mettapedia.GSLT.LanguageDef.NativeOpsCLexAccumulator", "",
        "/-! Original header characters, complete lexing/parsing and declaration admission. -/", "",
        "set_option autoImplicit false", "set_option maxHeartbeats 4000000",
        "set_option maxRecDepth 1000000", "set_option Elab.async false", "",
        "namespace Mettapedia.GSLT.LanguageDef.NativeOpsCGuest", "",
        "open NativeOps NativeOps.NativeC", "",
        "attribute [local irreducible] LexSegmentAgreement", "",
    ]
    for index, piece in enumerate(pieces):
        before = point.copy()
        point, tokens = scan_piece(point, piece)
        all_tokens.extend(tokens)
        name = f"headerPiece_{index:03d}"
        lines += [
            f"def {name}_chars : List Char := " + candidate.charlist(piece),
            f"def {name}_tokens : List Token := " + lean_tokens(tokens),
            f"def {name}_before : LexPoint := " + lean_point(before),
            f"def {name}_after : LexPoint := " + lean_point(point), "",
            f"theorem {name}_checked : LexSegmentAgreement {name}_before {name}_after",
            f"    {name}_chars {name}_tokens := by",
        ]
        lines += [
            "  apply (segment_agreement_iff_empty_history _ _ _ _).mpr",
            "  decide +kernel", "",
        ]
        nodes.append(name)
        if probe_pieces is not None:
            lines.append(f'run_cmd do Lean.Elab.Command.liftIO (IO.eprintln "processed original header lexer piece {index:04d}")')
    if probe_pieces is not None:
        lines += ["end Mettapedia.GSLT.LanguageDef.NativeOpsCGuest", ""]
        return "\n".join(lines), len(pieces), len(all_tokens)
    if point != Point():
        raise ValueError(f"header does not end at an idle lexer boundary: {point}")
    expected = [(token.kind, token.value) for token in candidate.tokens(text)]
    if all_tokens != expected:
        raise ValueError("lexer transcriptions disagree")
    join_count = 0

    def compose(names):
        nonlocal join_count
        if len(names) == 1:
            return names[0]
        midpoint = len(names) // 2
        left, right = compose(names[:midpoint]), compose(names[midpoint:])
        name = f"headerJoin_{join_count:03d}"
        join_count += 1
        lines.extend([
            f"def {name}_chars : List Char := {left}_chars ++ {right}_chars",
            f"def {name}_tokens : List Token := {left}_tokens ++ {right}_tokens",
            f"def {name}_before : LexPoint := {left}_before",
            f"def {name}_after : LexPoint := {right}_after", "",
            f"theorem {name}_checked : LexSegmentAgreement {name}_before {name}_after",
            f"    {name}_chars {name}_tokens :=",
            f"  lex_segment_compose {left}_checked {right}_checked", "",
        ])
        return name

    root = compose(nodes)
    lines += [
        f"def headerCharacters : List Char := {root}_chars", "",
        f"theorem header_tokens_exact : {root}_tokens = headerTokens := by rfl", "",
        "theorem original_header_lexed : lex headerCharacters = .ok headerTokens := by",
        f"  exact header_tokens_exact ▸ lex_checked_complete {root}_checked", "",
        "theorem original_header_tokens_parsed : completeHeader? headerTokens = some candidateHeader := by cbv", "",
        "theorem original_header_parsed : headerText? headerCharacters = some candidateHeader := by",
        "  simp only [headerText?, original_header_lexed, Except.toOption]",
        "  exact original_header_tokens_parsed", "",
        "theorem original_header_admitted :",
        "    headerText? headerCharacters = some candidateHeader ∧",
        "    headerAgrees representation candidateHeader = true :=",
        "  ⟨original_header_parsed, declaration_layout_checked⟩", "",
        "end Mettapedia.GSLT.LanguageDef.NativeOpsCGuest", "",
    ]
    return "\n".join(lines), len(pieces), len(expected)



def artifacts(native):
    """Checkpoint each original-character block without cumulative imports."""
    whole, pieces, tokens = render(native)
    first_start = whole.index("def headerPiece_000_chars")
    join_start = whole.index("def headerJoin_000_chars")
    starts = [whole.index(f"def headerPiece_{i:03d}_chars") for i in range(pieces)]
    ends = starts[1:] + [join_start]
    prefix = whole[:first_start]
    segment_prefix = prefix.replace(
        "import Mettapedia.GSLT.LanguageDef.NativeOpsCGuestHeaderLayout\n", "").replace(
        "Original header characters, complete lexing/parsing and declaration admission.",
        "An original native header character block and its exact lexer transition.")
    outputs = {}
    imports = []
    for index, (begin, end) in enumerate(zip(starts, ends)):
        module = f"NativeOpsCGuestHeaderSegment{index:03d}"
        outputs[candidate.DESTINATION / (module + ".lean")] = (
            segment_prefix + whole[begin:end] +
            "end Mettapedia.GSLT.LanguageDef.NativeOpsCGuest\n")
        imports.append("import Mettapedia.GSLT.LanguageDef." + module)
    prefix = prefix.replace(
        "import Mettapedia.GSLT.LanguageDef.NativeOpsCGuestHeaderLayout",
        "import Mettapedia.GSLT.LanguageDef.NativeOpsCGuestHeaderLayout\n" + "\n".join(imports))
    outputs[DEST] = prefix + whole[join_start:]
    return outputs, pieces, tokens


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, default=candidate.NATIVE_ROOT)
    modes = parser.add_mutually_exclusive_group(required=True)
    modes.add_argument("--write", action="store_true")
    modes.add_argument("--check", action="store_true")
    parser.add_argument("--probe", type=Path)
    parser.add_argument("--probe-pieces", type=int, default=64)
    args = parser.parse_args()
    outputs, pieces, tokens = artifacts(args.native)
    for path, source in outputs.items():
        if args.write:
            path.write_text(source)
        elif not path.exists() or path.read_text() != source:
            raise SystemExit(f"stale original-character header certificate: {path.name}")
    if args.probe:
        if args.probe_pieces <= 0:
            raise SystemExit("probe piece count must be positive")
        args.probe.write_text(render(args.native, args.probe_pieces)[0])
    print(f"header certificate source: {pieces} blocks / {tokens} tokens; kernel checks required")


if __name__ == "__main__":
    main()
