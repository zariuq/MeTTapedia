"""Controls for recorded matcher registration and actual field observations."""

import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory
import unittest


HERE = Path(__file__).resolve().parent
TOOL = HERE / "probe_lean_matcher_observers.lean"
TOOLCHAIN = HERE.parent / "lean/mettapedia/lean-toolchain"

FIXTURE = """namespace Observer

structure Gate where
  run : Option Nat → Bool
  sound : ∀ i, run i = true → ∃ n, i = some n

def proofGate : Gate where
  run := Option.isSome
  sound i ok := match i with
    | none => by cases ok
    | some n => ⟨n, rfl⟩

def computationGate : Gate where
  run i := match i with
    | none => false
    | some _ => true
  sound i ok := by
    cases i with
    | none => simp at ok
    | some n => exact ⟨n, rfl⟩

def lookalike.match_1 : Bool := true

end Observer
"""


class MatcherObserversTests(unittest.TestCase):
    def test_proof_and_computational_branches(self):
        # This small package is independent of the shared production build.
        with TemporaryDirectory() as work:
            path = Path(work)
            (path / "lean-toolchain").write_bytes(TOOLCHAIN.read_bytes())
            (path / "lakefile.toml").write_text('name = "observerTest"\n[[lean_lib]]\nname = "Fixture"\n')
            (path / "Fixture.lean").write_text(FIXTURE)
            built = subprocess.run(["lake", "build", "Fixture"], cwd=path, capture_output=True, text=True)
            self.assertEqual(built.returncode, 0, built.stdout + built.stderr)

            def invoke(owner, matcher):
                return subprocess.run(["lake", "env", "lean", "--run", TOOL, "Fixture", owner, matcher],
                                      cwd=path, capture_output=True, text=True)

            proof = invoke("Observer.proofGate", "Observer.proofGate.match_1")
            self.assertEqual(proof.returncode, 0, proof.stderr + proof.stdout)
            evidence = json.loads(proof.stdout)
            self.assertEqual(evidence["status"], "owner_proof_fields_only")
            self.assertTrue(evidence["matcherProposition"])
            self.assertIsNone(evidence["fields"][0]["valueRoute"])
            self.assertTrue(evidence["fields"][1]["proof"])
            self.assertIn("Observer.proofGate.match_1", evidence["fields"][1]["valueRoute"])

            code = invoke("Observer.computationGate", "Observer.computationGate.match_1")
            self.assertEqual(code.returncode, 0, code.stderr + code.stdout)
            evidence = json.loads(code.stdout)
            self.assertIn(evidence["status"], {"type_reference", "computational_reference"})
            self.assertFalse(evidence["fields"][0]["proof"])
            self.assertIn("Observer.computationGate.match_1", evidence["fields"][0]["valueRoute"])

            fake = invoke("Observer.proofGate", "Observer.lookalike.match_1")
            self.assertNotEqual(fake.returncode, 0)
            self.assertIn("not a recorded matcher", fake.stderr)


if __name__ == "__main__":
    unittest.main()
