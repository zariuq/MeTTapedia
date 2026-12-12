"""Cross-check import edits against direct graph traversal, including cycles."""

import itertools
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import unittest

from lean_import_impact import import_cone, import_impact, reverse_import_graph
from lean_index import build_parser, connect_db, dispatch, init_schema


def header_from(names):
    def header(name):
        if name not in names:
            return None, "absent"
        return [dict(module=b, order=i) for i, b in enumerate(names[name])], "compiled"
    return header


class ImportImpactTests(unittest.TestCase):
    def test_reverse_cone_preserves_unrelated_targets_and_honors_all_import_modes(self):
        names = {"R": ["A", "B"], "A": ["D", "D"], "B": ["D"],
                 "D": ["A"], "MetaOnly": ["D"], "PrivateOnly": ["D"],
                 "Clean": ["Other"], "PackageUser": ["NoHeader"]}
        rows = [dict(name=name, imports=deps, importEdges=[
            dict(module=dep, order=i, isExported=i == 0 and name not in {"MetaOnly", "PrivateOnly"},
                 isMeta=i > 0 or name == "MetaOnly", importAll=name == "PrivateOnly")
            for i, dep in enumerate(deps)]) for name, deps in names.items()]
        reverse = reverse_import_graph({"modules": rows})
        self.assertEqual(reverse["D"], {"A", "B", "MetaOnly", "PrivateOnly"})
        self.assertEqual(import_cone(reverse, ["D", "D"]),
                         dict.fromkeys(("D", "A", "B", "R", "MetaOnly", "PrivateOnly"), "D"))
        self.assertEqual(import_cone(reverse, ["NoHeader"]), {"NoHeader": "NoHeader", "PackageUser": "NoHeader"})
        self.assertEqual(import_cone(reverse, ["D", "B"])["R"], "B")
        self.assertEqual(import_cone(reverse, []), {})

    def test_all_three_vertex_directed_graphs(self):
        names = ("A", "B", "C")
        arcs = list(itertools.product(names, repeat=2))
        for mask in range(1 << len(arcs)):
            graph = {a: [] for a in names}
            for i, (a, b) in enumerate(arcs):
                if mask & (1 << i):
                    graph[a].append(b)
            if not graph["B"]:
                continue

            def reached(change):
                edges = {**graph, "B": change + graph["B"][1:]}
                seen = {"A"}
                for _ in names:
                    seen |= {b for a in seen for b in edges[a]}
                return seen

            original = reached(graph["B"][:1])
            for replacement in (*names, None):
                expected = reached([] if replacement is None else [replacement])
                result = import_impact(header_from(graph), "A", "B", 0, replacement)
                self.assertEqual(set(result["added_sample"]), expected - original)
                self.assertEqual(set(result["removed_sample"]), original - expected)
                self.assertEqual(result["proposed_modules"], len(expected))

    def test_parallel_slots_and_unavailable_headers(self):
        graph = {"R": ["A", "A"], "A": ["D"], "D": [], "B": ["R"]}
        result = import_impact(header_from(graph), "R", "R", 0, "B")
        self.assertEqual((result["removed_count"], result["added_sample"]), (0, ["B"]))
        self.assertTrue(result["reachable_cycle_via_replacement"])
        partial = import_impact(header_from(graph), "R", "R", 0, "M")
        self.assertEqual(partial["missing_headers"], {"M": "absent"})
        self.assertNotIn("proposed_modules", partial)
        with self.assertRaisesRegex(ValueError, "no import"):
            import_impact(header_from(graph), "R", "R", 2)


    def test_graph_and_index_modes_agree_and_refuse_stale_rows(self):
        names = {"R": ["A", "A"], "A": ["D"], "D": [], "B": ["R"]}
        with TemporaryDirectory() as directory:
            db, graph = Path(directory) / "index.sqlite", Path(directory) / "graph.json"
            connection = connect_db(db)
            try:
                init_schema(connection)
                rows = []
                for name, imports in names.items():
                    connection.execute("INSERT INTO modules(module_name,module_system,coverage_state,object_path,snapshot_id) "
                                       "VALUES(?,1,'compiled',?,'fixture')", (name, name + ".olean"))
                    edges = []
                    for i, provider in enumerate(imports):
                        edges.append(dict(module=provider, order=i, isExported=i == 0,
                                          isMeta=i == 1, importAll=False))
                        connection.execute("INSERT INTO module_imports(importer,provider,import_order,is_public,"
                                           "is_meta,import_all) VALUES(?,?,?,?,?,0)",
                                           (name, provider, i, i == 0, i == 1))
                    rows.append(dict(name=name, imports=imports, importEdges=edges, moduleSystem=True))
                graph.write_text(json.dumps(rows))

                def query(option, path):
                    args = build_parser().parse_args(["import-impact", option, str(path), "R", "R", "1",
                                                      "--replace-with", "B"])
                    return dispatch(args)["results"]

                result = query("--db", db)
                self.assertEqual(result, query("--graph", graph))
                self.assertEqual(result["added_sample"], ["B"])
                self.assertTrue(result["original"]["isMeta"])
                connection.execute("UPDATE modules SET coverage_state='stale_compiled' WHERE module_name='D'")
                partial = query("--db", db)
                self.assertFalse(partial["complete"])
                self.assertEqual(partial["missing_headers"], {"D": "stale_compiled"})
                rows[0]["importEdges"][1]["order"] = 0
                graph.write_text(json.dumps(rows))
                with self.assertRaisesRegex(ValueError, "ordered import header"):
                    query("--graph", graph)
            finally:
                connection.close()
