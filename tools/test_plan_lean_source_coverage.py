import itertools
import os
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch

from plan_lean_source_coverage import coverage, header_batches, saved_headers, saved_reachable_headers


def header(deps, errors=()):
    return {"errors": list(errors), "result": {"imports": [
        {"module": n, "isExported": False, "isMeta": True, "importAll": False} for n in deps]}}


class CoverageTest(unittest.TestCase):
    def test_persistent_headers_reparse_changed_sources_and_keep_siblings(self):
        with TemporaryDirectory() as work:
            package = Path(work)
            (package / "P").mkdir()
            a, b = [package / "P" / (name + ".lean") for name in ("A", "B")]
            a.write_text("Old.Dependency")
            b.write_text("Sibling.Dependency")
            cache = package / "cache"
            with patch("plan_lean_source_coverage.read_header_batch",
                       side_effect=lambda root, _, paths: [header([(root / f).read_text()]) for f in paths]) as read, patch(
                       "plan_lean_source_coverage.names_for_files",
                       side_effect=lambda files, *_: ["P." + f.stem for f in files]), patch(
                       "plan_lean_source_coverage.subprocess.check_output", return_value="Lean version"):
                old = saved_headers(package, "P", "lean", cache_directory=cache)
                self.assertEqual(saved_headers(package, "P", "lean", cache_directory=cache), old)
                a.write_text("Changed.Dependency")
                new = saved_headers(package, "P", "lean", cache_directory=cache)
            self.assertEqual(new, {"P.A": header(["Changed.Dependency"]), "P.B": old["P.B"]})
            self.assertEqual([call.args[2] for call in read.call_args_list],
                             [[Path("P/A.lean"), Path("P/B.lean")], [Path("P/A.lean")]])

    def test_header_batches_preserve_path_order_with_count_and_byte_limits(self):
        short = [Path(f"Source{i}.lean") for i in range(1025)]
        self.assertEqual(list(map(len, header_batches(short))), [1024, 1])

        long = [Path(f"{'š' * 100}{i}.lean") for i in range(1025)]
        batches = list(header_batches(long))
        self.assertEqual(list(itertools.chain.from_iterable(batches)), long)
        self.assertLess(len(batches[0]), 1024)
        for batch in batches:
            self.assertLessEqual(sum(len(os.fsencode(path)) + 1 for path in batch), 128 * 1024)

    def test_selected_header_capture_follows_replacements_without_visiting_unrelated_sources(self):
        package = Path("/project")
        rows = {Path("P/Reader.lean"): header(["P.Provider", "External.Dep"]),
                Path("P/Provider.lean"): header(["P.Original"]),
                Path("P/Original.lean"): header([]),
                Path("P/Replacement.lean"): header([])}

        def identity(path):
            relative = path.relative_to(package)
            self.assertIn(relative, rows)
            return (relative, 1)

        def collect(_package, _lean, files):
            return [rows[file] for file in files]

        with patch("plan_lean_source_coverage.stamp", side_effect=identity), patch(
                "plan_lean_source_coverage.read_header_batch", side_effect=collect):
            captured = saved_reachable_headers(package, "P", "lean", ["P.Reader"],
                                               {"P.Provider": ["P.Replacement"]})
        self.assertEqual(captured, {"P.Reader": rows[Path("P/Reader.lean")],
                                   "P.Provider": rows[Path("P/Provider.lean")],
                                   "P.Original": header([]), "P.Replacement": header([])})

    def test_selected_header_capture_retries_changed_inputs(self):
        package = Path("/project")
        version = 0

        def collect(_package, _lean, files):
            nonlocal version
            self.assertEqual(files, [Path("P/Reader.lean")])
            if not version:
                version = 1
                return [header(["P.Removed"])]
            return [header(["External.Final"])]

        with patch("plan_lean_source_coverage.stamp", side_effect=lambda path:
                   version if path.name == "Reader.lean" else None), patch(
                "plan_lean_source_coverage.read_header_batch", side_effect=collect) as read:
            captured = saved_reachable_headers(package, "P", "lean", ["P.Reader"])
        self.assertEqual(read.call_count, 2)
        self.assertEqual(captured, {"P.Reader": header(["External.Final"])})

    def test_selected_header_capture_routes_replacement_imports_to_their_packages(self):
        project = Path("/project")
        library = Path("/library")
        reader = header(["Library.Provider", "Mathlib.Other"])
        provider = header([])
        rows = {project / "P/Reader.lean": reader,
                library / "Library/Provider.lean": provider,
                library / "Library/Replay.lean": header([])}

        with patch("plan_lean_source_coverage.stamp", side_effect=lambda path: (path, 1)
                   if path in rows else None), patch(
                "plan_lean_source_coverage.read_header_batch",
                side_effect=lambda package, _lean, files: [rows[package / file] for file in files]) as read:
            captured = saved_reachable_headers(
                project, "P", "lean", ["P.Reader"], {"Library.Provider": ["Library.Replay"]},
                package_roots={"Library": library})
        self.assertEqual(captured, {"P.Reader": reader, "Library.Provider": provider, "Library.Replay": header([])})
        self.assertEqual([call.args[0] for call in read.call_args_list], [project, library, library])

    def test_minimum_agrees_with_exhaustive_subsets_of_every_four_node_dag(self):
        names = [f"P.{letter}" for letter in "ABCD"]
        subsets = [set(s) for k in range(5) for s in itertools.combinations(names, k)]
        edges = list(itertools.combinations(names, 2))
        for mask in range(1 << len(edges)):
            deps = {n: set() for n in names}
            for i, (caller, provider) in enumerate(edges):
                if mask & (1 << i):
                    deps[caller].add(provider)
            rows = {n: header(d) for n, d in deps.items()}
            for fixed in subsets:
                result = coverage(rows, fixed, "P")
                for additional in subsets:
                    reached = fixed | additional
                    for n in names:
                        if n in reached:
                            reached.update(deps[n])
                    if len(reached) == 4:
                        self.assertEqual(len(result["additionalRoots"]), len(additional))
                        break

    def test_broken_branches_are_accounted_for_separately(self):
        rows = {"P.Good": header(["Mathlib.External"]), "P.Unpublished": header(["P.Good"]),
                "P.Broken": header(["P.Missing"]), "P.Reader": header(["P.Broken"]),
                "P.Cycle": header(["P.Other"]), "P.Other": header(["P.Cycle"]),
                "P.Stuck": header(["P.Cycle"]), "P.BadHeader": header([], ["invalid header"])}
        result = coverage(rows, {"P.Good", "P.Retired", "P.Broken"}, "P")
        self.assertEqual(result["additionalRoots"], ["P.Unpublished"])
        self.assertEqual(result["receiptNamesPresent"], 2)
        self.assertEqual(result["currentReachFromReceiptNames"], 1)
        self.assertEqual(result["missingLocalImports"], {"P.Broken": ["P.Missing"]})
        self.assertEqual(result["cyclicOrDependent"], ["P.Cycle", "P.Other", "P.Stuck"])
        self.assertEqual(set(result["blockedSources"]), rows.keys() - {"P.Good", "P.Unpublished"})


if __name__ == "__main__":
    unittest.main()
