#!/usr/bin/env python3
"""Evaluate the two tables directly: the law at every triple, and for each of the 78 equations an assignment
under which it fails. Law 1486 uses the table, Law 2126 the table with its arguments exchanged."""
import itertools
import json
import pathlib
import sys

HERE = pathlib.Path(__file__).resolve().parent
LAW = {1486: lambda m, x, y, z: m[m[y][x]][m[x][m[z][z]]], 2126: lambda m, x, y, z: m[m[m[z][z]][x]][m[x][y]]}


def fail(text):
    print("FAILED:", text)
    sys.exit(1)


def evaluate(m, t, env):
    return env[t[1]] if t[0] == "v" else m[evaluate(m, t[1], env)][evaluate(m, t[2], env)]


def variables(t):
    return {t[1]} if t[0] == "v" else variables(t[1]) | variables(t[2])


def main():
    data = json.loads((HERE / "tables.json").read_text())
    models = {}
    for size in (18, 11):
        t = data[f"table{size}"]
        r = range(size)
        if len(t) != size or any(len(row) != size or any(type(v) is not int or v not in r for v in row) for row in t):
            fail(f"table{size} is not a {size}-element table")
        models[1486, size], models[2126, size] = t, [[t[y][x] for y in r] for x in r]
        for law in LAW:
            m = models[law, size]
            bad = sum(LAW[law](m, x, y, z) != x for x in r for y in r for z in r)
            print(f"law {law}, {size} elements: {size ** 3 - bad} of {size ** 3} triples")
            if bad:
                fail("the law does not hold")
    count = {}
    if len({(g["law"], g["equation"]) for g in data["goals"]}) != 78:
        fail("78 different equations expected")
    for g in data["goals"]:
        k = max(variables(g["left"]) | variables(g["right"])) + 1
        falsified = [size for size in (11, 18) if any(
            evaluate(models[g["law"], size], g["left"], e) != evaluate(models[g["law"], size], g["right"], e)
            for e in itertools.product(range(size), repeat=k))]
        if not falsified or falsified[0] != g["least"]:
            fail(f"equation {g['equation']} under law {g['law']}: fails in {falsified}, recorded {g['least']}")
        count[g["least"]] = count.get(g["least"], 0) + 1
    print("equations by smallest table in which they fail:", count)


if __name__ == "__main__":
    main()
