import unittest

from share_native_vector_evidence import FAST_CLOSED_DIRECTIVE, SYNTAX_SCHEDULE_HEADER
from share_native_vector_evidence import fast_closed_layout, modular_syntax_header


class ClosedRowLayoutTests(unittest.TestCase):
    def setUp(self):
        self.body = "register_tower_syntax_schedule towerRows : 0 []\n"
        self.header = modular_syntax_header(SYNTAX_SCHEDULE_HEADER)
        self.normal = self.header + self.body

    def test_roundtrip(self):
        fast = fast_closed_layout(self.normal, True)
        self.assertEqual(fast, self.header + FAST_CLOSED_DIRECTIVE + self.body)
        self.assertEqual(fast_closed_layout(fast, False), self.normal)
        self.assertEqual(fast_closed_layout(fast, True), fast)

    def test_misplaced_directive_is_refused(self):
        with self.assertRaisesRegex(ValueError, "placement"):
            fast_closed_layout(self.normal + FAST_CLOSED_DIRECTIVE, False)

    def test_legacy_header_cannot_select_fast_layout(self):
        with self.assertRaisesRegex(ValueError, "modular syntax schedule"):
            fast_closed_layout(SYNTAX_SCHEDULE_HEADER + self.body, True)
