import unittest

from native_vector_replay_wire import expand_replay, pack_replay


OLD = """declare_private_scoped_replay [
  e0 : T 2 := .var,
  e1 : T 2 := .lamIntro (u) (e0) (higher),
  e2 : T 2 := unfoldAndCheck (e0),
  e3 : T 2 := .lamIntro (u) (e1) (higher),
  e4 : T 2 := .lamIntro (u) (e0) (higher),
  e5 : T 2 := .lamIntro (u) (e1) (higher),
  e6 : T 2 := .lamIntro (u) (e0) (higher),
  e7 : T 2 := .lamIntro (u) (e1) (higher),
  e8 : T 2 := .lamIntro (u) (e0) (higher),
  e9 : T 2 := .lamIntro (u) (e1) (higher)]

"""
OLD = OLD.replace("(higher)]", "(higher)\n]")


class ReplayWireTests(unittest.TestCase):
    def test_roundtrip_preserves_rows_and_fallback_order(self):
        packed, receipt = pack_replay(OLD)
        self.assertIn("declare_packed_private_replay", packed)
        self.assertEqual(receipt["selected"], 9)
        self.assertEqual(expand_replay(packed), OLD)

    def test_forward_reference_is_not_a_valid_incidence(self):
        packed, _ = pack_replay(OLD)
        with self.assertRaisesRegex(ValueError, "forward replay"):
            expand_replay(packed.replace("i0,qhigher", "i9,qhigher", 1))

    def test_duplicate_local_label_is_refused(self):
        packed, _ = pack_replay(OLD)
        with self.assertRaisesRegex(ValueError, "duplicate replay"):
            expand_replay(packed.replace("e1:T2:", "e0:T2:", 1))

    def test_declared_fallback_cannot_be_dropped(self):
        packed, _ = pack_replay(OLD)
        with self.assertRaisesRegex(ValueError, "missing ordinary"):
            expand_replay(packed.replace("  e2 : T 2 := unfoldAndCheck (e0)\n", ""))
