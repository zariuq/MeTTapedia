"""Tests for comparing the dependency traces of captured Lean artifacts."""

import json
from pathlib import Path
import tempfile
import unittest

from freeze_lean_imports import stamp
from report_lean_trace_mismatches import audit


class TraceMismatches(unittest.TestCase):
    def setUp(self):
        directory = tempfile.TemporaryDirectory()
        self.addCleanup(directory.cleanup)
        self.directory = Path(directory.name)
        self.manifest = {"files": [], "modules": []}

    def add_reader(self, name, fingerprint, *, facet="importAllArts", trace_output="a" * 16):
        artifact = self.directory / (name + ".olean")
        artifact.write_bytes(name.encode())
        artifact.with_suffix(".olean.hash").write_text("a" * 16)
        artifact.with_suffix(".trace").write_text(json.dumps({
            "outputs": {"o": [trace_output + ".olean"]},
            "inputs": [["dependencies", [["Provider:" + facet, fingerprint]]]],
        }))
        self.manifest["files"].append({
            "root": str(self.directory), "path": artifact.name, "identity": list(stamp(artifact)),
        })
        self.manifest["modules"].append({
            "name": name, "object": str(artifact), "imports": ["Provider"],
        })
        return artifact

    def test_reports_different_fingerprints_for_the_same_facet(self):
        self.add_reader("ReaderA", "b" * 16)
        self.add_reader("ReaderB", "c" * 16)
        self.add_reader("ReaderC", "b" * 16)
        self.add_reader("PublicReader", "d" * 16, facet="importArts")
        result = audit(self.manifest)
        self.assertEqual(result["observed_facets"], 2)
        self.assertEqual(result["mixed_import_fingerprints"], [{
            "module": "Provider", "facet": "importAllArts",
            "readers_by_fingerprint": {"b" * 16: ["ReaderA", "ReaderC"], "c" * 16: ["ReaderB"]},
        }])

    def test_linked_download_without_input_records_is_explicit(self):
        reader = self.add_reader("Reader", "a" * 16)
        trace = reader.with_suffix(".trace")
        record = json.loads(trace.read_text())
        del record["inputs"]
        trace.write_text(json.dumps(record))
        self.assertEqual(audit(self.manifest)["coverage"], {"unrecorded_inputs": 1})

    def test_ignores_a_trace_for_a_different_output(self):
        self.add_reader("ReaderA", "b" * 16)
        self.add_reader("ReaderB", "c" * 16, trace_output="d" * 16)
        result = audit(self.manifest)
        self.assertEqual(result["coverage"], {"matched_trace": 1, "unlinked_trace": 1})
        self.assertEqual(result["mixed_import_fingerprints"], [])

    def test_ignores_an_artifact_replaced_after_capture(self):
        self.add_reader("ReaderA", "b" * 16)
        displaced = self.add_reader("ReaderB", "c" * 16)
        displaced.write_bytes(b"a different artifact")
        result = audit(self.manifest)
        self.assertEqual(result["coverage"], {"matched_trace": 1, "displaced": 1})
        self.assertEqual(result["mixed_import_fingerprints"], [])


if __name__ == "__main__":
    unittest.main()
