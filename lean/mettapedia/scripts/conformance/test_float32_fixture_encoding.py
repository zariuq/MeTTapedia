from hashlib import sha256
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from float32_fixture_encoding import (
    ROW_ELABORATOR,
    ROW_IMPORT,
    WORD_ELABORATOR,
    WORD_IMPORT,
    canonical_source,
    compact_source,
    require_theorem_hashes,
)


ORIGINAL = b"""namespace Fixture

def word7 : FiniteFloat32Word where
  word := 1065353216
  word_lt_two_pow_32 := by norm_num
  exponent_lt_255 := by norm_num [float32Exponent]

@[simp] theorem word7_toRat :
    word7.toRat = 1 := by
  norm_num [FiniteFloat32Word.toRat,
    word7, float32Exponent, float32Mantissa]

end Fixture
"""
COMPACT = ROW_IMPORT + b"namespace Fixture\n\nfinite_float32_row word7 := 1065353216 decodes 1\nend Fixture\n"
STANDALONE_WORD = b"""def activation0 : FiniteFloat32Word where
  word := 1065353216
  word_lt_two_pow_32 := by norm_num
  exponent_lt_255 := by norm_num [float32Exponent]

"""
COMPACT_WORD = b"finite_float32_word activation0 := 1065353216\n"
ENTRIES = [{"file": "fixture.lean", "sha256": sha256(ORIGINAL).hexdigest()}]


class Float32FixtureEncodingTests(unittest.TestCase):
    def setUp(self):
        self.directory = TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.fixture = self.root / "fixture.lean"
        self.elaborator = self.root / ROW_ELABORATOR

    def install_elaborator(self, module=ROW_ELABORATOR):
        package = Path(__file__).resolve().parents[2]
        elaborator = self.root / module
        elaborator.parent.mkdir(parents=True, exist_ok=True)
        elaborator.write_bytes((package / module).read_bytes())
        return elaborator

    def test_canonical_round_trip_and_regeneration(self):
        self.assertEqual(compact_source(ORIGINAL), COMPACT)
        self.assertEqual(canonical_source(COMPACT), ORIGINAL)
        self.assertEqual(compact_source(COMPACT), COMPACT)

    def test_old_and_compact_sources_have_the_same_authenticated_content(self):
        self.fixture.write_bytes(ORIGINAL)
        require_theorem_hashes(self.root, ENTRIES)
        self.install_elaborator()
        self.fixture.write_bytes(COMPACT)
        require_theorem_hashes(self.root, ENTRIES)

    def test_manifest_can_identify_the_archive_location(self):
        self.install_elaborator()
        archive = self.root / "retained" / self.fixture.name
        archive.parent.mkdir()
        archive.write_bytes(COMPACT)
        with self.assertRaisesRegex(AssertionError, "missing theorem file"):
            require_theorem_hashes(self.root, ENTRIES)
        entries = [{**ENTRIES[0], "stored_file": "retained/fixture.lean"}]
        require_theorem_hashes(self.root, entries)
        archive.write_bytes(COMPACT.replace(b"decodes 1", b"decodes 2"))
        with self.assertRaisesRegex(AssertionError, "theorem file hash mismatch"):
            require_theorem_hashes(self.root, entries)

    def test_changing_a_word_or_its_value_breaks_the_digest(self):
        self.install_elaborator()
        for edited in (COMPACT.replace(b"1065353216", b"0"), COMPACT.replace(b"decodes 1", b"decodes 2")):
            self.fixture.write_bytes(edited)
            with self.assertRaisesRegex(AssertionError, "theorem file hash mismatch"):
                require_theorem_hashes(self.root, ENTRIES)

    def test_compact_source_authenticates_its_elaborator(self):
        self.fixture.write_bytes(COMPACT)
        with self.assertRaisesRegex(AssertionError, "row elaborator"):
            require_theorem_hashes(self.root, ENTRIES)
        self.install_elaborator()
        self.elaborator.write_bytes(self.elaborator.read_bytes() + b"\n")
        with self.assertRaisesRegex(AssertionError, "row elaborator"):
            require_theorem_hashes(self.root, ENTRIES)

    def test_malformed_row_and_missing_theorem_file_are_refused(self):
        with self.assertRaisesRegex(ValueError, "malformed compact"):
            canonical_source(COMPACT.replace(b"decodes", b"decode"))
        with self.assertRaisesRegex(AssertionError, "missing theorem file"):
            require_theorem_hashes(self.root, ENTRIES)

    def test_standalone_word_round_trip(self):
        packed = WORD_IMPORT + COMPACT_WORD
        self.assertEqual(compact_source(STANDALONE_WORD), packed)
        self.assertEqual(canonical_source(packed), STANDALONE_WORD)
        self.assertEqual(compact_source(packed), packed)
        with self.assertRaisesRegex(ValueError, "malformed compact binary32 word"):
            canonical_source(packed.replace(b" := ", b" = "))

    def test_mixed_source_authenticates_both_elaborators_and_every_literal(self):
        original = ORIGINAL.replace(b"end Fixture", STANDALONE_WORD + b"end Fixture")
        packed = WORD_IMPORT + COMPACT.replace(b"end Fixture", COMPACT_WORD + b"end Fixture")
        self.assertEqual(compact_source(original), packed)
        self.assertEqual(canonical_source(packed), original)
        self.assertEqual(compact_source(packed), packed)

        entries = [{"file": self.fixture.name, "sha256": sha256(original).hexdigest()}]
        self.fixture.write_bytes(packed)
        with self.assertRaisesRegex(AssertionError, "word elaborator"):
            require_theorem_hashes(self.root, entries)
        self.install_elaborator(WORD_ELABORATOR)
        with self.assertRaisesRegex(AssertionError, "row elaborator"):
            require_theorem_hashes(self.root, entries)
        self.install_elaborator()
        require_theorem_hashes(self.root, entries)
        self.fixture.write_bytes(packed.replace(COMPACT_WORD, COMPACT_WORD.replace(b"1065353216", b"0")))
        with self.assertRaisesRegex(AssertionError, "theorem file hash mismatch"):
            require_theorem_hashes(self.root, entries)


if __name__ == "__main__":
    unittest.main()
