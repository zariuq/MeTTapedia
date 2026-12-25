"""Cross-boundary tests for STAMP, independent of the corpus and ATPs."""
import hashlib
from pathlib import Path
import tempfile
import unittest

import stamp_replay as st
from gslt import check_gslt_transform_stamp210 as mixed
import vampire_extract as v
from gslt import check_gslt_transform as engine
from gslt.check_gslt_transform_stamp78 import (
    compile_law, confirm, module_for, parse_sexpr, replay_saved, translate_proof_to_ho_tcalc,
)


def row(text):
    return {"cnf_raw": text, "cnf_sha256": hashlib.sha256(text.encode()).hexdigest()}


class WitnessTests(unittest.TestCase):
    def test_projection(self):
        # The quotient has exactly two classes. Ignoring the rule would
        # falsely allow the free binary tree language as an infinite subset.
        source = row("cnf(a,axiom,m(X,Y)=X).\ncnf(b,axiom,a!=b).")
        packet = dict(cnf_sha256=source["cnf_sha256"], ray=(["a"], "m", [0, 0], [1, 0]),
                      certificate="""(OrderedCompletionCert (Sig (a b) ((m 2)))
 (LPOSpec (m b a)) ((Eq (App m ((Var X) (Var Y))) (Var X)))
 () ((GJDirectJoin 120)) 120)""")
        libs = "\n".join(st.read(st.HERE / (name + ".metta")) for name in
                         ("trs_model", "ordered_completion_cert", "quotient_cardinality", "stamp_joint")) + "\n"
        _, p = st.problem(source)
        model = v.run_cetta_metta(libs + f"!(occ:verify-certificate {p} {packet['certificate']})")
        self.assertTrue(model.startswith("(AcceptedOrderedCompletionModel "))
        with self.assertRaisesRegex(ValueError, "UnderApproxDTAMatchesLHS"):
            st.replay(source, packet, libs, v.CETTA_BIN)
        changed = row(source["cnf_raw"].replace("a!=b", "b!=a"))
        with self.assertRaisesRegex(ValueError, "wrong input"):
            st.replay(changed, packet, libs, v.CETTA_BIN)
        with self.assertRaisesRegex(ValueError, "one certificate"):
            st.replay(source, dict(packet, certificate=packet["certificate"]+" ()"), libs, v.CETTA_BIN)

    def test_row_key(self):
        lib = "\n".join(st.read(st.HERE / (name + ".metta")) for name in
                        ("trs_model", "finite_model_checker"))
        rows = ["((0 0) 0)", "((0 1) 0)", "((1 0) 1)", "((1 1) 1)"]
        q = "(FOLProblem (FOLSig (a b) ((m 2)) ()) " \
            "(((Pos (Eq (App m ((Var X) (Var Y))) (Var X)))) ((Neg (Eq (Const a) (Const b))))))"
        def verify(order):
            table = " ".join(rows[i] for i in order)
            model = f"(FiniteModelCert (0 1) ((a 0) (b 1)) ((m ({table}))) ())"
            return v.run_cetta_metta(lib + f"\n!(fmod:verify-certificate {q} {model})")
        for order in [(0,1,2,3), (3,2,1,0)]:
            self.assertEqual(verify(order), "(AcceptedFiniteModel (Size 2))")
        for order in [(0,1,2), (0,1,2,2)]:
            self.assertEqual(verify(order), "(Rejected InvalidFuncTable)")

    def test_simultaneous(self):
        proof = parse_sexpr("(FEqSubst ((X (Var Y)) (Y (Var X))) (FEqAxiom 0))")
        got = translate_proof_to_ho_tcalc(proof, "PAx", ["X", "Y"], {"X": "u", "Y": "v"}, [0])
        self.assertEqual(got, '("PAx" v u)')
        nested = parse_sexpr("(FEqSubst ((Y (Var X))) (FEqRotate X (Var X) (Var Y) (FEqAxiom 0)))")
        got = translate_proof_to_ho_tcalc(nested, "PAx", ["X", "Y"], {"X": "outer"}, [0])
        self.assertIn('(x1. ("PAx" x1 outer))', got)

    def test_diagonal_elimination(self):
        def source(law):
            text = f"cnf(ax,axiom,{law}).\ncnf(goal,negated_conjecture,a!=b)."
            return mixed.problem_view(dict(row(text), id="control"))

        chosen = source("X=m(Y,m(X,m(X,m(Y,Y))))")
        constant = source("m(X,Y)=m(Z,W)")
        x, y, w = (["slot", i] for i in range(3))

        def mul(u, v):
            return ["node", "m", [u, v]]

        step = dict(kind="introInjectiveInverse", srcIdx=0, flip=True, x0=0, y0=1,
                    w0=2, L=mul(y, x), G=mul(x, mul(x, mul(y, y))),
                    Gbody=mul(x, mul(x, w)), invName="tmp")

        def premise(item):
            lhs, rhs = item["inputs"][0]["lits"][0][1][2]
            return [{"kind": "pos", "lits": [(True, lhs, rhs)],
                     "pf": lambda bm, ctr: f'("PAx" {bm[0]} {bm[1]})'}]

        for change in ({"srcIdx": -1}, {"srcIdx": 42}, {"invName": "m"}, {"flip": False},
                       {"Gbody": y}, {"G": x}, {"w0": 1}, {"L": mul(x, y)}):
            with self.subTest(change=change), self.assertRaises(ValueError):
                mixed.diagonal_rows(step | change, premise(chosen), chosen["ops"])

        # A constant binary operation on {0,1} admits a != b but its
        # diagonal cannot have an inverse. Reject both the forged edge
        # and a submitted proof of that equation in the wrong theory.
        bad = step | dict(flip=False, L=mul(x, y), G=x, Gbody=x)
        with self.assertRaises(ValueError):
            mixed.diagonal_rows(bad, premise(constant), constant["ops"])
        with self.assertRaises(ValueError):
            mixed.validate_item(constant, chosen)
        with tempfile.TemporaryDirectory() as d:
            engine.WORK = Path(d)
            good = compile_law(mixed.make_module_for_item(chosen), engine.WORK)
            wrong = compile_law(mixed.make_module_for_item(constant), engine.WORK)
            for entry in mixed.diagonal_rows(step, premise(chosen), chosen["ops"]):
                env = {1: '("A")'}
                pf = entry["pf"](env, [0])
                left = mixed.raw_to_tcalc(entry["lits"][0][1], env)
                self.assertIn('"PRotate"', pf)
                sent, receipt = mixed.confirm_budget(good, pf, left, env[1])
                mixed.replay(good, sent, receipt, left, env[1])
                with self.assertRaises(ValueError):
                    mixed.replay(wrong, sent, receipt, left, env[1])
                with self.assertRaises(ValueError):
                    mixed.replay(good, sent, receipt + " (derive x)", left, env[1])

    def test_theory_isolation(self):
        with tempfile.TemporaryDirectory() as d:
            engine.WORK = Path(d)
            def theory(rhs):
                ax = st.parse(f"cnf(ax,axiom,m(X,Y)={rhs}).")[0][0]
                return compile_law(module_for(ax)[0], engine.WORK)
            left, right = '("M" ("A") ("B"))', '("A")'
            prog = theory("X")
            goal, proof = confirm(prog, '("PAx" ("A") ("B"))', left, right)
            script = prog + f"\n(read-judgment {proof} (conclusion {goal}))\n"
            self.assertEqual(replay_saved(prog, script, left, right), (goal, proof))
            other = theory("Y")
            with self.assertRaisesRegex(ValueError, "different theory"):
                replay_saved(other, script, left, right)
            with self.assertRaisesRegex(ValueError, "did not replay"):
                replay_saved(other, other + script[len(prog):], left, right)


if __name__ == "__main__":
    unittest.main()
