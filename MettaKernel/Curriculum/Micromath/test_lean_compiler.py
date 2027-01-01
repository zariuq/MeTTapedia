"""Controls for the Lean-to-Micromath driver and its optional proof producer."""

import struct
import subprocess
import tempfile
import unittest
from pathlib import Path

from check_lean_compiler import compile_export, diagnostic
from check_micromath_cetta import RefusedSolution, observe
from repack_micromath import read_proof, schedule_input, write_proof


class ProducerTests(unittest.TestCase):
    def test_missing_inputs_cannot_count_as_declines(self):
        with tempfile.TemporaryDirectory() as folder:
            root = Path(folder)
            export = root / "bad.ndjson"
            args = root, None, export, root / "evidence", None, ()
            with self.assertRaisesRegex(FileNotFoundError, "Missing export"):
                list(compile_export(*args))
            export.write_text('{"bad":"syntax"}\n')
            with self.assertRaisesRegex(FileNotFoundError, "Missing evidence"):
                list(compile_export(*args))

    def test_exit_and_reason_must_match(self):
        labels = {1: "REJECT", 2: "DECLINE"}

        def result(code, text):
            return diagnostic(subprocess.CompletedProcess(["reader"], code, "", text), labels)

        for code, tag in labels.items():
            line = f"{tag}: example"
            self.assertEqual(result(code, line + "\n"), line)
            for other in (0, 3 - code, 3, -9):
                with self.assertRaises(RuntimeError):
                    result(other, line)
        for message in ("", "file not found", "REJECT:", "REJECT: x\nDECLINE: y"):
            with self.assertRaises(RuntimeError):
                result(1, message)

    def test_explicit_default_read(self):
        # Only the slot count matters to the occurrence pass. Use the
        # first destination that takes two bytes to encode.
        n = 128
        snapshot = b"MiMATH\0\4" + struct.pack("<QQ", 1, n) + bytes(32 * (n + 1))
        use = (6, (n, 0, n, 0, n))
        assign = (5, (0, n))

        def stream(*steps):
            return write_proof(b"MiPROOF\1", steps)

        source = stream(use, assign, use)
        explicit = schedule_input(snapshot, source)
        self.assertEqual(read_proof(explicit)[1], [(3, (0, 0, n)), use, assign, use])
        self.assertEqual(schedule_input(snapshot, explicit), explicit)
        assigned = stream(assign, use)
        self.assertEqual(schedule_input(snapshot, assigned), assigned)
        self.assertIsNone(schedule_input(snapshot, stream((6, (n + 1, 0, 0, 0, n)))))
        self.assertIsNone(schedule_input(snapshot, stream((5, (1 << 32, n)))))


class ConsumerTests(unittest.TestCase):
    receipt = "(receipt 0 key1 () (EQ 0 0 0 1))\n"

    def read(self, text):
        with tempfile.TemporaryDirectory() as folder:
            path = Path(folder) / "readout"
            path.write_text(text)
            return observe(path, [("REFL", [0, 1])], path.with_name("journal"))

    def test_complete_verdict(self):
        result = self.read(self.receipt + "(verdict proven 1 1 (EQ 0 0 0 1))\n")
        self.assertEqual(result, ("challenge proven", (0, 0, 0, 1), 1))
        for text in ("refused\n", self.receipt + "(verdict refused 1 1 (EQ 0 0 0 1))\n"):
            with self.assertRaises(RefusedSolution):
                self.read(text)

    def test_damaged_result_is_not_a_refusal(self):
        for text in ("", "refused\nanother answer\n", "(verdict refused ",
                     self.receipt + "(verdict refused 2 1 (EQ 0 0 0 1))\n",
                     self.receipt + "(verdict refused 1 1 (EQ 0 0 0 0))\n"):
            with self.assertRaises(ValueError) as raised:
                self.read(text)
            self.assertNotIsInstance(raised.exception, RefusedSolution)


if __name__ == "__main__":
    unittest.main()
