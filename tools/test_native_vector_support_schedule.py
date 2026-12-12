import unittest

from share_native_vector_evidence import RESIDUAL_SYNTAX
from native_vector_support_schedule import expand_residual


FIXTURE = """register_tower_syntax_schedule towerRows : 4 [
  term_aaaaaaaaaaaaaaaaaaaa : 0 [
    3: syntax_bbbbbbbbbbbbbbbbbbbb @ 4
  ]
]

register_tower_residual_aliases towerRows [
  app "2:cccccccccccccccccccc@1=0,1"
]

declare_tower_syntax_from towerRows at 0 take 4 [
  syntax_dddddddddddddddddddd : 1 := .var 0,
  syntax_eeeeeeeeeeeeeeeeeeee : 1 := .var 0
]

end Fixture
"""


class ResidualScheduleTests(unittest.TestCase):
    def test_application_stays_at_its_original_position(self):
        source = expand_residual(FIXTURE, RESIDUAL_SYNTAX)
        old = "Presentation.Tm.app syntax_dddddddddddddddddddd syntax_eeeeeeeeeeeeeeeeeeee"
        self.assertIn(old, source)
        self.assertNotIn("register_tower_residual_aliases", source)

    def test_rejects_forward_read(self):
        with self.assertRaisesRegex(ValueError, "forward residual"):
            expand_residual(FIXTURE.replace("=0,1", "=0,2"), RESIDUAL_SYNTAX)

    def test_rejects_overlap_with_width_alias(self):
        with self.assertRaisesRegex(ValueError, "overlap width aliases"):
            expand_residual(FIXTURE.replace("2:cccc", "3:cccc"), RESIDUAL_SYNTAX)

    def test_rejects_noncanonical_slot(self):
        with self.assertRaisesRegex(ValueError, "invalid residual record"):
            expand_residual(FIXTURE.replace("=0,1", "=00,1"), RESIDUAL_SYNTAX)
