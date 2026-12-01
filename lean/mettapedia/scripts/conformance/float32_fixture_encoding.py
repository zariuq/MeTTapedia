"""Pack generated binary32 rows and recover the canonical theorem source bytes."""

from collections.abc import Iterable, Mapping
import argparse
from hashlib import sha256
from pathlib import Path
import re
import sys


ROW_MODULE = "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureRows"
ROW_IMPORT = f"import {ROW_MODULE}\n".encode()
ROW_ELABORATOR = Path(*ROW_MODULE.split(".")).with_suffix(".lean")
ROW_ELABORATOR_SHA256 = "86640715081d835cdfae8f94aa554a4d92c73f40ba44273440923da6f6c8bc6b"
WORD_MODULE = "Mettapedia.MachineLearning.NeuralNetworks.CreditTransport.Float32FixtureWords"
WORD_IMPORT = f"import {WORD_MODULE}\n".encode()
WORD_ELABORATOR = Path(*WORD_MODULE.split(".")).with_suffix(".lean")
WORD_ELABORATOR_SHA256 = "4138cd693f246f8b50a834f4d0b02effd5cc1da03edc16ec6b992c2268e99c65"
LEGACY_WORD = (
    b"def {name} : FiniteFloat32Word where\n"
    b"  word := {word}\n"
    b"  word_lt_two_pow_32 := by norm_num\n"
    b"  exponent_lt_255 := by norm_num [float32Exponent]\n\n"
)
LEGACY_ROW = LEGACY_WORD + (
    b"@[simp] theorem {name}_toRat :\n"
    b"    {name}.toRat = {rat} := by\n"
    b"  norm_num [FiniteFloat32Word.toRat,\n"
    b"    {name}, float32Exponent, float32Mantissa]\n\n"
)
COMPACT_ROW = b"finite_float32_row {name} := {word} decodes {rat}\n"
COMPACT_WORD = b"finite_float32_word {name} := {word}\n"
_FIELDS = ((b"name", rb"word[0-9]+"), (b"word", rb"[0-9]+"), (b"rat", rb"[^\n]+"))
_WORD_FIELDS = ((b"name", rb"[A-Za-z_][A-Za-z0-9_]*"), (b"word", rb"[0-9]+"))


def _row_pattern(template: bytes, fields=_FIELDS) -> re.Pattern[bytes]:
    pattern = re.escape(template)
    for field, contents in fields:
        token = rb"\{" + field + rb"\}"
        pattern = pattern.replace(token, b"(?P<" + field + b">" + contents + b")", 1)
        pattern = pattern.replace(token, b"(?P=" + field + b")")
    return re.compile(b"^" + pattern, re.MULTILINE)


_LEGACY = _row_pattern(LEGACY_ROW)
_COMPACT = _row_pattern(COMPACT_ROW)
_ROW_COMMAND = re.compile(rb"^finite_float32_row\b", re.MULTILINE)
_LEGACY_WORD = _row_pattern(LEGACY_WORD, _WORD_FIELDS)
_COMPACT_WORD = _row_pattern(COMPACT_WORD, _WORD_FIELDS)
_WORD_COMMAND = re.compile(rb"^finite_float32_word\b", re.MULTILINE)


def _render(template: bytes, row: re.Match[bytes]) -> bytes:
    # Interpolate each placeholder once so contents remain literal source bytes.
    return re.sub(rb"\{(name|word|rat)\}", lambda field: row[field[1].decode()], template)


def canonical_source(source: bytes) -> bytes:
    """Recover the original byte stream used by the fixture's source digest."""
    if source.startswith(WORD_IMPORT):
        source, count = _COMPACT_WORD.subn(
            lambda row: _render(LEGACY_WORD, row), source[len(WORD_IMPORT):]
        )
        if count == 0 or _WORD_COMMAND.search(source):
            raise ValueError("malformed compact binary32 word fixture")
    if not source.startswith(ROW_IMPORT):
        return source
    expanded, count = _COMPACT.subn(lambda row: _render(LEGACY_ROW, row), source[len(ROW_IMPORT):])
    if count == 0 or _ROW_COMMAND.search(expanded):
        raise ValueError("malformed compact binary32 fixture")
    return expanded


def compact_source(source: bytes) -> bytes:
    canonical = canonical_source(source)
    rows, row_count = _LEGACY.subn(lambda row: _render(COMPACT_ROW, row), canonical)
    compact, word_count = _LEGACY_WORD.subn(lambda row: _render(COMPACT_WORD, row), rows)
    return (WORD_IMPORT if word_count else b"") + (ROW_IMPORT if row_count else b"") + compact


def require_theorem_hashes(root: Path, entries: Iterable[Mapping[str, str]]) -> None:
    encodings = (
        (WORD_IMPORT, WORD_ELABORATOR, WORD_ELABORATOR_SHA256, "word"),
        (ROW_IMPORT, ROW_ELABORATOR, ROW_ELABORATOR_SHA256, "row"),
    )
    checked = set()
    for entry in entries:
        storage = entry.get("stored_file", entry["file"])
        path = root / storage
        if not path.is_file():
            raise AssertionError(f"missing theorem file: {storage}")
        source = path.read_bytes()
        header = source
        for prefix, module, expected, label in encodings:
            if not header.startswith(prefix):
                continue
            header = header[len(prefix):]
            if module not in checked:
                elaborator = root / module
                if not elaborator.is_file() or sha256(elaborator.read_bytes()).hexdigest() != expected:
                    raise AssertionError(f"binary32 {label} elaborator does not match the fixture encoding")
                checked.add(module)
        observed = sha256(canonical_source(source)).hexdigest()
        if observed != entry["sha256"]:
            raise AssertionError(f"theorem file hash mismatch for {entry['file']}: {observed}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("layout", choices=("pack", "expand"))
    parser.add_argument("source", type=Path)
    arguments = parser.parse_args()
    render = compact_source if arguments.layout == "pack" else canonical_source
    sys.stdout.buffer.write(render(arguments.source.read_bytes()))
