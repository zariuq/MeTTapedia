"""Control cases for ranking exact observed module blockers."""

import random
import unittest

from plan_lean_module_blocker_priorities import blame_sets, covered_by, failure_observations, ranking


class BlockerPrioritiesTests(unittest.TestCase):
    def test_diamond_and_joint_blockers(self):
        graph = dict(A=[], B=[], C=["A"], D=["A"], E=["C","D"], F=["C","B"], G=[])
        errors = dict(A=["unknown A"], B=["unknown B"])
        observed = ranking(graph, errors)
        self.assertEqual(observed["candidates_with_observed_blocker"],6)
        self.assertEqual(observed["candidates_with_multiple_observed_blockers"],1)
        self.assertEqual(observed["priorities"][0]["sole_observed_blocker"],4)
        self.assertEqual(observed["priorities"][0]["among_observed_blockers"],5)
        self.assertEqual(observed["common_joint_blockers"],[dict(modules=["A","B"],candidates=1)])
        self.assertEqual(covered_by(blame_sets(graph,errors),{"A"}),["A","C","D","E"])
        self.assertEqual(covered_by(blame_sets(graph,errors),{"A","B"}),["A","B","C","D","E","F"])

    def test_active_block_names_and_replays(self):
        stream = ["✖ [1/9] Building A", "error: A.lean:5:4: first",
            "error: outside.lean:5:4: foreign", "✖ [2/9] Building B",
            "error: B.lean:3:1: bad import A", "✔ [3/9] Built A (2s)",
            "✖ [4/9] Building C", "error: C.lean:3:1: Unknown identifier `ok`"]
        self.assertEqual(failure_observations(stream, dict(A="A.lean",B="B.lean",C="C.lean")),
                         dict(C=["Unknown identifier `ok`"]))

    def test_exact_comparison_to_walk(self):
        r = random.Random(17)
        for _ in range(30):
            g = {n: [i for i in range(n) if r.random()<0.20] for n in range(24)}
            targets = {n for n in g if r.random()<0.28}
            results = blame_sets(g, targets)
            for n in g:
                seen=set()
                pending=[n]
                while pending:
                    v=pending.pop()
                    if v not in seen:
                        seen.add(v)
                        pending.extend(g[v])
                self.assertEqual(results[n],seen & targets)


if __name__ == "__main__":
    unittest.main()
