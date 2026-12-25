"""Revise the fresh clause problems that have a conjecture and a checked model, and answer again.

  python3 -I -B fresh_revise.py DIR --eprover E --vampire V --tptp TPTP --instructions N [--jobs 2]

The frozen plan has this step for the first pool, where no problem has a conjecture. It is applied here to the
second pool, whose clause problems mark the clauses of the negated conjecture. A checked model of such a problem
shows that the other clauses do not entail the conjecture. Two revisions of each problem:

  withdrawn   the marked clauses are removed
  negated     they are replaced by the negation of their conjunction

For both, the old model is checked again without a prover (reuse). For "negated" the provers run again: E with
the four negative selections (5 CPU seconds each) on the complete clausal form, and Vampire's finite model builder
(N million instructions). A new model counts only if it passes the same checks as before. An old and a new checked
model together show that the marked clauses are independent of the others. This is a statement about the clauses
as given: they may contain Skolem constants, and then their negation is weaker than the original conjecture. A
refutation is recorded as the prover's claim and is not checked here. If every clause is marked, there are no other
clauses and nothing to revise; such a problem gets a line that says so and counts as no result.

One line per problem goes to DIR/revised.ndjson.
"""
import argparse, collections, json, os, re, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fresh_check import capped, complete_clauses, finite_check, negsel
from tptp import read_output, read_problem, show_clause
from eqlogic import variables

ROUTES = [(s, o) for s in ("SelectSmallestNegLit", "SelectLargestNegLit") for o in ("LPO4", "KBO6")]


def closed(clause):
    names = sorted({v for _, at in clause for v in variables(at)})
    return (f"! [{','.join(names)}] : " if names else "") + f"({show_clause(clause)})"


def revisions(src, tptp):
    """The two revised problems as text, or the reason why there is nothing to revise."""
    given = read_problem(src, tptp)
    goal = [c for _, role, c, _ in given if role == "negated_conjecture"]
    rest = "".join(f"cnf(c_{i}, axiom, ({show_clause(c)})).\n" for i, (_, role, c, _) in enumerate(given) if role != "negated_conjecture")
    if not goal or not rest:
        return ("every" if goal else "no") + " clause is marked as negated conjecture"
    return {"withdrawn": rest, "negated": rest + f"fof(negated_marked_clauses, axiom, ~ ({' & '.join(f'({closed(c)})' for c in goal)})).\n"}


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--readout", type=Path, help="default DIR/readout.ndjson")
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--instructions", type=int, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", nargs="*")
    ap.add_argument("--out", type=Path, help="default DIR/revised.ndjson")
    a = ap.parse_args()
    out, env = a.dir / "out", {**os.environ, "TPTP": str(a.tptp)}
    items = {i["name"]: i for i in json.loads((a.dir / "manifest.json").read_text())["items"]}
    file_of = {}
    for f in ("runs.ndjson", "rerun.ndjson"):
        for r in map(json.loads, (a.dir / f).read_text().splitlines()):
            if "output" in r:
                file_of[r["item"], r["route"], bool(r.get("rerun"))] = out / r["output"]
    old = collections.defaultdict(dict)
    for r in map(json.loads, (a.readout or a.dir / "readout.ndjson").read_text().splitlines()):
        if r["pool"] != "A2" or not r["conjecture"]:
            continue
        for kind in ("mixed", "finite"):
            if r.get(kind, {}).get("result") == "checked":
                f = file_of[r["item"], r["route"], bool(r.get("rerun"))]
                units = f.with_name(f.name + ".with-definitions")
                old[r["item"]].setdefault(kind, units if kind == "mixed" and units.exists() else f)

    def one(name):
        row, texts = {"item": name, "old models": sorted(old[name])}, revisions(a.tptp / items[name]["file"], a.tptp)
        if isinstance(texts, str):
            return {**row, "result": texts}
        for rev, text in texts.items():
            p = out / f"{name}.{rev}.p"
            p.write_text(text)
            full = complete_clauses(a, {"pool": "revised", "name": f"{name}.{rev}"}, p, "eprover")
            row[rev] = {}
            for kind, f in old[name].items():
                t = time.monotonic()
                v = finite_check(p, f, a.tptp) if kind == "finite" else negsel(full, f, a.tptp) if full else {"result": "no complete clause list"}
                row[rev][f"old {kind} model"] = v["result"]
                row[rev][f"old {kind} model, seconds"] = round(time.monotonic() - t, 2)
        new = row["negated"]["new"] = {}
        for s, o in ROUTES if full else []:
            t = time.monotonic()
            text = subprocess.run(capped([a.eprover, "--tptp3-format", "--memory-limit=2048", "--cpu-limit=5", "--no-eq-unfolding", "--silent",
                                          "--print-saturated=eigEIG", f"--literal-selection-strategy={s}", f"--term-ordering={o}", str(full)], 2560, 60),
                                  capture_output=True, text=True, env=env).stdout
            f = out / f"{name}.negated--E-{s}-{o}.out"
            f.write_text(text)
            szs = re.search(r"SZS status (\w+)", text)
            new[f"E {s} {o}"] = {"status": szs[1] if szs else None, "seconds": round(time.monotonic() - t, 2),
                                 **({"model": negsel(full, f, a.tptp)["result"]} if szs and szs[1] == "Satisfiable" else {})}
        t = time.monotonic()
        text = subprocess.run(capped([a.vampire, "--mode", "vampire", "-sa", "fmb", "-t", "180", "-i", str(a.instructions), "-m", "2048",
                                      "--include", str(a.tptp), str(p)], 2560, 300), capture_output=True, text=True, env=env).stdout
        f = out / f"{name}.negated--Vampire-fmb.out"
        f.write_text(text)
        szs = re.search(r"SZS status (\w+)", text)
        new["Vampire fmb"] = {"status": szs[1] if szs else None, "seconds": round(time.monotonic() - t, 2),
                              **({"model": finite_check(p, f, a.tptp)["result"]} if szs and szs[1] == "Satisfiable" else {})}
        kept = [v for k, v in row["negated"].items() if k.endswith("model")]
        row["old model refused"] = bool(kept) and all(v == "false" for v in kept)
        row["result"] = ("independent" if row["old model refused"] and any(v.get("model") == "checked" for v in new.values()) else
                         "refuted by a prover" if any(v["status"] in ("Unsatisfiable", "ContradictoryAxioms") for v in new.values()) else "undetermined")
        return row

    todo = [n for n in items if n in old and (not a.only or n in a.only)]
    with open(a.out or a.dir / "revised.ndjson", "w") as log, ThreadPoolExecutor(a.jobs) as pool:
        rows = []
        for r in pool.map(one, todo):
            rows.append(r)
            log.write(json.dumps(r) + "\n")
            log.flush()
            print(r["item"], r["result"], flush=True)
    print(len(rows), "problems revised:", dict(collections.Counter(r["result"] for r in rows)), "- old model refused in", sum(r.get("old model refused", False) for r in rows))


if __name__ == "__main__":
    main()
