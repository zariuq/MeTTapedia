"""Stand-alone controls for the finite factor test; no ATP or dataset."""
from hashlib import sha256
import unittest

from stamp_factor import factor, image

CNF = "cnf(l,axiom,m(X,Y)=X). cnf(r,negated_conjecture,a!=b)."
DIGEST = sha256(CNF.encode()).hexdigest()
TABLE = """fof(d,interpretation-domains, ![X]:(X="d0" | X="d1")).
fof(t,interpretation-mappings,
 (a="d0" & b="d1" &
 m("d0","d0")="d0" & m("d0","d1")="d0" &
 m("d1","d0")="d1" & m("d1","d1")="d1"))."""
CERT = """(OrderedCompletionCert (Sig (a b) ((m 2) (f 2))) order
  ((Eq (App f ((Var X) (Var Y))) (App m ((Var X) (Var Y))))
   (Eq (App f ((Var X) (Const a))) (Var X))) () () 1)"""


def run(cert=CERT, table=TABLE, digest=DIGEST):
    return factor(dict(id="test", cnf_raw=CNF, cnf_sha256=DIGEST),
                  dict(cnf_sha256=digest, certificate=cert), table)


class FactorTest(unittest.TestCase):
    def test_expansion(self):
        self.assertEqual(run()["generated"], [0, 1])

    def test_larger_target(self):
        self.assertEqual(image({"a": 0}, {"m": ((0, 0), (1, 1))}), [0])

    def test_wrong_extension(self):
        # The input still holds. One extra equation fails only at X = 1.
        with self.assertRaisesRegex(ValueError, "equation failed"):
            run(CERT.replace("(Const a))) (Var X)", "(Const a))) (Const a)"))

    def test_invalid(self):
        for edit in (dict(cert=CERT + ")"), dict(digest="wrong"),
                     dict(cert=CERT.replace("(m 2)", "(m 1)")),
                     dict(cert=CERT.replace("(m 2)", "(m 2) (g 2)")),
                     dict(table=TABLE.replace('b="d1"', 'b="d0"')),
                     dict(table=TABLE.replace('b="d1"', 'a="d0" & b="d1"'))):
            with self.subTest(edit=edit), self.assertRaises(ValueError):
                run(**edit)


if __name__ == "__main__":
    unittest.main()
