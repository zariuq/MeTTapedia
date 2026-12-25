"""Regression controls against a two-element generated algebra."""
import copy
from unittest import TestCase, main

import cert_format as cf
from finite_encoding import ExactFiniteModelEncoder, verify_rup_proof


def fixture():
    sig = {"constants": ["a", "b"], "functions": {}}
    task = dict(signature=sig, original_signature=sig, final_equations=[],
                inclusion={"const_map": {"a": "a", "b": "b"}, "func_map": {}},
                goal_distinctions=[[["C", "a"], ["C", "b"]]], source_obligations=[])
    task["task_hash"] = cf.sha256_json(task)
    cert = cf.make_certificate(task, 2, {"a": 0, "b": 1}, {}, provenance="test", producer_method="fixture")
    return task, cert


class Controls(TestCase):
    def test_explicit_goal(self):
        t, c = fixture()
        self.assertTrue(cf.verify_certificate_strict(t, c)[0])
        for key, value in (("name", "other"), ("kind", "unknown"), ("lhs_val", False),
                           ("rhs_val", 1.0), ("holds", 1), ("lhs", ["C", "b"])):
            with self.subTest(key=key):
                bad = copy.deepcopy(c)
                bad["observations"][0][key] = value
                self.reject(t, bad)

    def reject(self, task, cert):
        cert.pop("cert_sha256")
        cert["cert_sha256"] = cf.sha256_json(cert)
        self.assertFalse(cf.verify_certificate_strict(task, cert)[0])

    def test_incomplete_generation(self):
        t, c = fixture()
        c["original_reachability_dag"].pop()
        c["original_subalgebra_size"] = 1
        self.reject(t, c)

    def test_order_and_depth(self):
        t, c = fixture()
        c["order"] = "changed"
        self.reject(t, c)
        c["order"] = None
        c["reachability_dag"][0]["depth"] = 2
        self.reject(t, c)

    def test_nullary(self):
        table = {"unit": {(): 0}}
        dag = cf.build_generating_dag_general(1, {}, {"unit": 0}, table)
        self.assertEqual(cf.verify_dag_strict(dag, 1, {}, {"unit": 0}, table), 1)
        with self.assertRaises(ValueError):
            cf.verify_dag_strict([], 1, {}, {"unit": 0}, table, False)

    def test_rup_bound(self):
        t, _ = fixture()
        for k, expected in [(1, True), (2, False)]:
            enc = ExactFiniteModelEncoder(t, k)
            self.assertTrue(enc.encode())
            self.assertEqual(verify_rup_proof(enc.clauses, ["0"])[0], expected)


if __name__ == "__main__":
    main()
