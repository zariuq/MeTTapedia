"""Synthesize a separating experiment, or close the predictive span.

World[action][state] is a nonempty tuple of equally weighted (letter, successor)
occurrences. A fork is simulated by conditionally independent future draws
from one state. It is not a request to clone the physical experimenter.
"""
from collections import deque
from fractions import Fraction as Q


def machines():
    tick = {
        "early": (("-", "black"), ("-", "white")),
        "late": (("-", "fresh"),),
        "black": (("0", "done"),),
        "white": (("1", "done"),),
        "fresh": (("0", "done"), ("1", "done")),
        "done": (("-", "done"),)
    }
    return {"tick":tick, "wait":{s:(("-",s),) for s in tick}}


def evaluate(world, s, tree):
    if tree == "pass":
        return Q(1)
    op, x, y = tree
    if op == "fork":
        return evaluate(world,s,x) * evaluate(world,s,y)
    row = world[op][s]
    return sum((evaluate(world,t,y) for o,t in row if o == x), Q(0)) / len(row)


def discover(world, start, other, copy=False):
    """Retain the original tests alongside an exact rational echelon basis.

    Prefixing is linear; independent pairing is bilinear. Closure of the
    span under both operations therefore needs only products of basis tests.
    """
    states = list(next(iter(world.values())))
    index = {s:i for i,s in enumerate(states)}
    for rows in world.values():
        if rows.keys() != index.keys() or any(not row for row in rows.values()):
            raise ValueError("specify every action, including refusal")
    if "fork" in world:
        raise ValueError("fork is a test operator")
    pending = deque([("pass", [Q(1)]*len(states))])
    pivots = {}
    basis = []
    while pending:
        tree, values = pending.popleft()
        if values[index[start]] != values[index[other]]:
            return tree, len(basis)
        v = values
        for i, old in pivots.items():
            v = [x-v[i]*y for x,y in zip(v,old)]
        pivot = next((i for i,x in enumerate(v) if x),None)
        if pivot is None:
            continue
        pivots[pivot] = [x/v[pivot] for x in v]
        basis.append((tree,values))
        for a, rows in world.items():
            for o in sorted({b for row in rows.values() for b,_ in row}):
                child = [sum((values[index[t]] for b,t in rows[s] if b == o), Q(0))
                         / len(rows[s]) for s in states]
                pending.append(((a,o,tree), child))
        if copy:
            for prev, old in basis:
                pending.append((("fork",prev,tree),[x*y for x,y in zip(old,values)]))
    return None, len(basis)


if __name__ == "__main__":
    world = machines()
    for can_copy in (False,True):
        test, rank = discover(world,"early","late",can_copy)
        print("Fork permitted:",can_copy)
        if test is None:
            print("No separation; closed span dimension:",rank)
        else:
            print("Discovered:",test)
            for s in ("early","late"):
                print(s,evaluate(world,s,test))
