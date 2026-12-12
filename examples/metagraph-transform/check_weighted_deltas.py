"""Full-round and full-proof reference for bounded, positive, ground instances."""
import argparse
from collections import Counter
import itertools
import json
import math

from pathlib import Path
import random
import subprocess
import tempfile


def clause(reads, makes, coefficient=1):
    return dict(reads=reads, makes=makes, coefficient=coefficient)


def checked(name, size, seeds, clauses, depth):
    base = [0] * size
    for atom, weight in seeds:
        base[atom] += weight
    previous, changed = base, None
    stages = []
    for _ in range(depth):
        total = base.copy()
        for rule in clauses:
            price = rule["coefficient"] * math.prod(previous[r] for r in rule["reads"])
            for atom in rule["makes"]:
                total[atom] += price
        delta = [new-old for new, old in zip(total, previous)]  # natural-valued oracle only
        stages.append(dict(total=total, delta=delta, steady=previous == total,
                           visited=[n for n, c in enumerate(clauses)
                                    if changed is None or any(changed[r] for r in c["reads"])]))
        previous, changed = total, delta

    # Start with no proofs. A source tree includes its seed ordinal or the
    # pair (rule ordinal, output port) and the ordered premise witnesses.
    old = [[] for _ in base]
    forests = []
    for _ in range(depth):
        estimates = [1 for _ in seeds] + [
            len(c["makes"])*math.prod(len(old[r]) for r in c["reads"]) for c in clauses]
        if sum(estimates) > 160 or sum(len(s) for bag in old for s in bag) > 24000:
            break
        full = [[] for _ in base]
        for i, (r, w) in enumerate(seeds):
            full[r].append(f"s{i}:{w}")
        for i, c in enumerate(clauses):
            for args in itertools.product(*(old[r] for r in c["reads"])):
                for port, r in enumerate(c["makes"]):
                    full[r].append(f'f{i}.{port}:{c["coefficient"]}({",".join(args)})')
        fresh = []
        for all_, prev in zip(full, old):
            if Counter(prev) - Counter(all_):
                raise AssertionError("proof disappeared in a positive unchanged program")
            fresh.append(list((Counter(all_) - Counter(prev)).elements()))
        forests.append(dict(old=old, newProofs=fresh))
        old = full

    known = {r for r, _ in seeds}  # public rounds give each seed and rule weight one
    reachable = [(sorted(known), False)]
    for _ in range(depth):
        after = known.union(*(c["makes"] for c in clauses if set(c["reads"]) <= known))
        reachable.append((sorted(after), known == after))
        known = after
    return dict(name=name, size=size, seeds=seeds, clauses=clauses, stages=stages,
                forests=forests, reachable=reachable)


def examples():
    yield checked("occupied",4,[(0,1)], [clause([0],[1],10),clause([0],[2]),
                    clause([2],[1]),clause([1,1],[3])],5)
    yield checked("two-fresh",2,[(0,1),(0,1)],[clause([0,0],[1])],3)
    yield checked("duplicate-outputs",3,[(0,1),(0,0)],[clause([0],[1,1])]*2+
                  [clause([],[0,2]),clause([0,1],[])],4)
    yield checked("empty",1,[],[],3)
    yield checked("no-seed-nullary",2,[],[clause([],[0]),clause([0],[1])],4)
    yield checked("zero-weight-cycle",3,[(2,0)],[clause([],[1],0),clause([1],[1])],4)
    yield checked("self-count",2,[(0,1)],[clause([0],[0]),clause([0,0],[1])],5)
    rng = random.Random(61205)
    for idx in range(90):
        size = rng.randint(1,8)
        draws = lambda n: [rng.randrange(size) for _ in range(n)]
        seeds = [(k,rng.randrange(4)) for k in draws(rng.randrange(6))]
        rules = [clause(draws(rng.randrange(4)), draws(rng.randrange(4)), rng.randrange(4))
                 for _ in range(rng.randrange(7))]
        yield checked(f"seeded-{idx}",size,seeds,rules,4)


def check_controls(cases):
    occupied = cases[0]["stages"]
    assert occupied[1]["total"][1] == 11 and occupied[1]["delta"][1] == 1
    assert occupied[2]["delta"][3] == 21 and occupied[2]["total"][3] == 121
    assert cases[1]["stages"][0]["total"][1] == 4
    assert sum([1*(1+1), (1+1)*1]) == 4 != (1+1)**2-1**2 == 3
    assert cases[5]["stages"][0]["steady"] and cases[5]["forests"][1]["newProofs"][1]
    assert cases[5]["reachable"][1] == ([1,2], False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean-root",type=Path,required=True,help="Lake package directory")
    parser.add_argument("--work-dir",type=Path)
    args = parser.parse_args()
    cases = list(examples())
    check_controls(cases)
    src = Path(__file__).resolve().with_name("WeightedDeltaCheck.lean")
    with tempfile.TemporaryDirectory(dir=args.work_dir) as work:
        path = Path(work).resolve()/"examples.json"
        path.write_text(json.dumps(cases))
        subprocess.run(["lake","env","lean","-DwarningAsError=true","--run",src,path],
                       cwd=args.lean_root,check=True)
    print(f'{sum(len(c["stages"]) for c in cases)} scalar rounds; '
          f'{sum(len(c["forests"]) for c in cases)} separately enumerated proof layers; '
          f'{sum(len(c["reachable"]) for c in cases)} set budgets.')


if __name__ == "__main__":
    main()

