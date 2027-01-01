#!/usr/bin/env python3
"""How much must a later question pay when an earlier one is kept steady?

A question with two answers is followed by one with n answers.  A source excludes the 2n pictures one by one,
in the worst order, until one is left.  A mind holds a probability for each picture.  Given a bound on the total
movement of the first answer, a linear program finds the least possible movement of the whole picture.

The probabilities may depend on what is still possible or, with memory=True, on the whole order of the exclusions.

    python3 price_of_coherence_tradeoff.py
"""

from __future__ import annotations

import math

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix


def harmonic(n: int) -> float:
    return sum(1 / i for i in range(1, n + 1))


def least_movement(n: int, first: float, memory: bool = False) -> float | None:
    """Least movement of the whole picture if the first answer moves at most `first`; None if impossible."""
    start = "" if memory else (n, n)

    def sizes(state):
        return (n - state.count("0"), n - state.count("1")) if memory else state

    def without(state, side):
        if memory:
            return state + str(side)
        return (state[0] - 1, state[1]) if side == 0 else (state[0], state[1] - 1)

    states, seen, columns = [start], {start}, 0
    for state in states:
        for side in (0, 1):
            if sizes(state)[side] > 0 and sum(sizes(state)) > 1:
                following = without(state, side)
                if following not in seen:
                    seen.add(following)
                    states.append(following)

    def column() -> int:
        nonlocal columns
        columns += 1
        return columns - 1

    # each[s, i]: probability of one picture on side i.  rest[s, 0], rest[s, 1]: what the first answer and the
    # whole picture may still have to move.
    each = {(s, i): column() for s in states for i in (0, 1) if sizes(s)[i] > 0}
    rest = {(s, level): column() for s in states for level in (0, 1)}
    upper, total = [], []
    for s in states:
        total.append({each[s, i]: sizes(s)[i] for i in (0, 1) if sizes(s)[i] > 0})
        if sum(sizes(s)) == 1:
            continue
        for side in (0, 1):
            left, other = sizes(s)[side], sizes(s)[1 - side]
            if left == 0:
                continue
            t = without(s, side)
            answer, picture = {}, {}
            if other > 0:  # what every picture on the other side loses
                loss = column()
                upper.append({each[s, 1 - side]: 1, each[t, 1 - side]: -1, loss: -1})
                answer[loss] = picture[loss] = other
            if left > 1:
                side_loss, loss = column(), column()
                upper.append({each[s, side]: left, each[t, side]: 1 - left, side_loss: -1})
                upper.append({each[s, side]: 1, each[t, side]: -1, loss: -1})
                answer[side_loss] = 1
                picture[loss] = left - 1
                picture[each[s, side]] = 1
            else:
                answer[each[s, side]] = picture[each[s, side]] = 1
            for level, moved in enumerate((answer, picture)):
                upper.append({rest[t, level]: 1, rest[s, level]: -1} | moved)

    def matrix(rows):
        entries = [(x, i, j) for i, row in enumerate(rows) for j, x in row.items()]
        values, i, j = zip(*entries)
        return coo_matrix((values, (i, j)), shape=(len(rows), columns)).tocsr()

    objective = np.zeros(columns)
    objective[rest[start, 1]] = 1
    bounds = [(0, None)] * columns
    bounds[rest[start, 0]] = (0, first)
    result = linprog(objective, A_ub=matrix(upper), b_ub=np.zeros(len(upper)),
                     A_eq=matrix(total), b_eq=np.ones(len(total)), bounds=bounds, method="highs")
    return result.fun if result.status == 0 else None


def main() -> None:
    # Known values: V1 + 2 V2 = 3 for two questions (theorem one_and_two_questions), and H(2n) - 1 without a bound.
    for memory in (False, True):
        for first in (1 / 2 + 1e-9, 0.6, 0.75, 5 / 6):
            assert math.isclose(first + 2 * least_movement(2, first, memory), 3, abs_tol=1e-6)
        assert math.isclose(least_movement(4, 10, memory), harmonic(8) - 1, abs_tol=1e-6)
        assert least_movement(2, 0.49, memory) is None
    print("extra movement of the whole picture, compared with H(2n) - 1")
    print("first answer moves at most" + "".join(f"{f'n = {n}':>10}" for n in (4, 8, 16, 32, 48)))
    for first in (0.75, 1, 1.5):
        extra = [least_movement(n, first) - harmonic(2 * n) + 1 for n in (4, 8, 16, 32, 48)]
        print(f"{first:>26}" + "".join(f"{e:>10.3f}" for e in extra))
    print("\nwhat an agent gains at most that remembers the order (first answer from 0.55 to 1.45)")
    for n in (2, 3, 4, 5):
        gain = 0.0
        for step in range(19):
            free, same = (least_movement(n, 0.55 + step / 20, memory) for memory in (True, False))
            gain = max(gain, 1 - free / same)
        print(f"{f'n = {n}':>26}{100 * gain:>9.2f} %")


if __name__ == "__main__":
    main()
