"""Decisions at the process boundary of the export tests."""
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import check_hostile_exports as exports


class HostileVerdicts(unittest.TestCase):
    def result(self, status):
        completed = subprocess.CompletedProcess(["checker"], status)
        with patch.object(exports.subprocess, "run", return_value=completed):
            return exports.run(["checker"], Path("sample.ndjson"), 10)

    def test_decisions(self):
        for status, expected in ((0, "accept"), (1, "refuse")):
            seen = self.result(status)
            self.assertEqual(seen, expected)
            self.assertTrue(exports.agrees(expected, seen))
            self.assertTrue(exports.agrees("either", seen))
            self.assertFalse(exports.agrees("refuse" if expected == "accept" else "accept", seen))

    def test_no_decision(self):
        for status, message in ((2, "decline"), (3, "error"), (4, "resource"), (124, "exit 124"), (-9, "signal 9")):
            with self.subTest(status=status):
                seen = self.result(status)
                self.assertEqual(seen, message)
                for expected in ("accept", "refuse", "either"):
                    self.assertFalse(exports.agrees(expected, seen))

    def test_failure_to_finish(self):
        for exc in (OSError(2, "unavailable"), subprocess.TimeoutExpired("checker", 10)):
            with patch.object(exports.subprocess, "run", side_effect=exc):
                seen = exports.run(["checker"], Path("sample.ndjson"), 10)
            self.assertFalse(exports.agrees("refuse", seen))
            self.assertFalse(exports.agrees("either", seen))


if __name__ == "__main__":
    unittest.main()
