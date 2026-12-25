"""Read the fresh runs: one row per item and route, then tables with separate denominators.

  python3 -I -B fresh_check.py DIR --eprover E --vampire V --tptp TPTP [--jobs 2]

Every model is checked against the complete clauses of the problem: the problem file itself for clause
problems, otherwise the prover's clausal form with its removals switched off. The usual clausal forms are
shorter. E drops tautologies and unfolds equational definitions, a universal fact p(X) included; Vampire drops
predicate definitions. A run on the shorter list says nothing about the removed symbols, so its positive units
alone are then not a model. The removed definitions are added to the units as further proposals; the complete
list decides. For first-order problems the clausal form itself is trusted.

Routes read here:

  unit-only    the survey's reader (horn_survey/negative_selection.unit_model): positive units, a few simple
               orders, syntactic joinability, no narrowing; on the E runs with a negative selection
  mixed        negsel.py: convergent orientation found by search, narrowing over normalized substitutions,
               disjunctive conclusions; on the same E runs
  avatar       the positive units of Vampire's AVATAR saturation as a candidate model, checked by negsel.py
  finite       Vampire's finite model, checked by fol.py against the original problem with its includes, in its
               own process (2 GB, 120 CPU seconds); a time-out is reported as such, never as a refusal
  query        a checked model justifies "the conjecture is not entailed" (items with a conjecture) or "the
               axioms are consistent" (items without)

If fresh_rerun.py has written rerun.ndjson, a second table (tables-rerun.json) replaces each repeated Vampire
run by its repetition under a load-independent limit; tables.json keeps the frozen runs only.

A satisfiable status is never counted as a model; a model counts only when every clause was checked. The revision
step is fresh_revise.py.
"""
import argparse, json, os, re, signal, subprocess, sys
from collections import Counter, defaultdict
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "recognizable_saturation" / "horn_survey"))
import fol
from eqlogic import is_var
from tptp import read_output, read_problem, show_clause


def capped(cmd, mem=3072, seconds=300):
    """cmd with a memory cap and a limit of CPU seconds; the wall-clock guard is ten times as long, so that
    other work on the machine does not decide the outcome. The soft limit ends the process with SIGXCPU,
    which `stopped` can tell from the SIGKILL of the memory cap."""
    return ["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={mem}M", "-p", "MemorySwapMax=0", "--",
            "timeout", str(10 * seconds), "prlimit", f"--cpu={seconds}:{seconds + 5}", *cmd]


def stopped(code):
    """Why a capped process ended without an answer, or None."""
    return {124: "time limit", 152: "time limit", -24: "time limit", 137: "memory limit", -9: "memory limit"}.get(code)


def negsel(problem, output, tptp, seconds=300):
    p = subprocess.run(capped([sys.executable, "-I", "-B", str(HERE / "negsel.py"), str(problem), str(output),
                               "--tptp", str(tptp)], 3072, seconds), capture_output=True, text=True)
    first = p.stdout.splitlines()[0] if p.stdout else ""
    try:
        d = json.loads(first)
    except json.JSONDecodeError:
        return {"result": stopped(p.returncode) or "error", "detail": (p.stderr or "")[-200:]}
    if "holds" in d:
        return {"result": "checked" if not d["false"] and not d["open"] else ("false" if d["false"] else "open"),
                "holds": d["holds"], "clauses": d["input clauses"], "false": d["false"][:3], "open": d["open"][:3]}
    return {"result": d.get("result"), "why": d.get("why")}


REMOVALS_OFF = {"eprover": ["--cnf", "--no-preprocessing", "--no-eq-unfolding", "--tptp3-format"],
                "vampire": ["--mode", "clausify", "-updr", "off", "-fde", "none", "-bce", "off"]}


def complete_clauses(a, item, src, prover):
    """A file with every clause of the problem, or None if the clausifier did not finish."""
    if item["pool"] == "A2":
        return src
    f = a.dir / "out" / f"{item['name']}.{prover}-complete-cnf"
    if not f.exists():
        p = subprocess.run(capped([getattr(a, prover), *REMOVALS_OFF[prover], *(["--include", str(a.tptp)] if prover == "vampire" else []),
                                   str(src)], 4096, 300), capture_output=True, text=True, env={**os.environ, "TPTP": str(a.tptp)})
        if p.returncode or not read_output(p.stdout):
            return None
        f.write_text(p.stdout)
    return f


def symbols(t, acc):
    if not is_var(t):
        acc.add(t[0])
        for u in t[1:]:
            symbols(u, acc)
    return acc


def removed_definitions(prover, complete, used, output):
    """The positive units that the clausifier removed: for E the units of the complete list that define a symbol absent
    from the list it ran on, for Vampire the predicates it prints as true everywhere."""
    if prover == "vampire":
        return re.findall(r"^\s*define (.+?) := \$true\s*$", output, re.M)
    known, out = set(), []
    for _, _, lits in used:
        for _, at in lits:
            symbols(at, known)
    for c in complete:
        if len(c) == 1 and c[0][0]:
            at = c[0][1]
            heads = [at] if at[0] != "=" else [u for u in at[1:] if not is_var(u) and all(map(is_var, u[1:])) and len(set(u[1:])) == len(u) - 1]
            if any(h[0] not in known for h in heads):
                out.append(show_clause(c))
    return out


def proposal(a, prover, complete, used, output):
    """The run's output with the removed definitions as further units: the file to read, and how many were added."""
    text = output.read_text()
    lits = [c[2] for c in read_problem(complete, a.tptp)]
    defs = removed_definitions(prover, lits, read_output(used.read_text()) if used else [], text)
    if not defs:
        return output, 0
    f = output.with_name(output.name + ".with-definitions")
    f.write_text(text + "\n% definitions removed by the clausifier, added as proposals\n"
                 + "".join(f"cnf(definition_{i}, plain, ({d})).\n" for i, d in enumerate(defs)))
    return f, len(defs)


def unit_only(problem, output_text, tptp):
    """The survey's reader, in a child process with a time limit."""
    code = ("import sys, json; sys.path.insert(0, %r); sys.path.insert(0, %r)\n"
            "from negative_selection import clauses, unit_model\nfrom bottom_up import NotCovered\n"
            "from survey import read_problem\n"
            "final = clauses(open(%r).read())\ngiven = read_problem(*map(__import__('pathlib').Path, (%r, %r)))\n"
            "try:\n    print(json.dumps(unit_model(final, given)))\n"
            "except NotCovered as e:\n    print(json.dumps({'not covered': str(e)}))\n"
            "except Exception as e:\n    print(json.dumps({'error': type(e).__name__ + ': ' + str(e)[:100]}))\n")
    tmp = Path(output_text)
    p = subprocess.run(capped([sys.executable, "-I", "-B", "-c", code % (str(HERE.parent / "recognizable_saturation" / "horn_survey"),
                                                                       str(HERE), str(tmp), str(problem), str(tptp))], 3072, 300),
                       capture_output=True, text=True)
    try:
        d = json.loads(p.stdout.splitlines()[-1])
    except (json.JSONDecodeError, IndexError):
        return {"result": stopped(p.returncode) or "error"}
    if "false input clauses" in d:
        return {"result": "checked" if d["false input clauses"] == 0 else "false", **d}
    return {"result": "not covered", "why": d.get("not covered") or d.get("error")}


def finite_check(problem, fmb_output, tptp, seconds=120):
    """fol.py in its own process with a memory cap and a time limit; a time-out is its own result."""
    if "output start FiniteModel" not in Path(fmb_output).read_text(errors="replace"):
        # preprocessing removed every clause; the model is given by definitions, which are not read here
        return {"result": "no finite model printed"}
    cmd = capped([sys.executable, "-I", "-B", str(HERE / "fol.py"), str(problem), str(fmb_output), "--tptp", str(tptp)],
                 2048, seconds)
    p = subprocess.run(cmd, capture_output=True, text=True)
    try:
        d = json.loads(p.stdout.strip().splitlines()[-1])
    except (ValueError, IndexError):
        if stopped(p.returncode):
            return {"result": "check timed out" if stopped(p.returncode) == "time limit" else "memory limit", "cpu seconds": seconds}
        return {"result": "unreadable", "why": (p.stderr.strip().splitlines() or ["?"])[-1][:160]}
    return {"result": "checked" if d["false"] is None else "false", **d}


CONJ = re.compile(r"(fof|tff|cnf)\(\s*[^,]+,\s*(conjecture|negated_conjecture)\s*,")


def item_rows(a, item, runs):
    name = item["name"]
    src = (a.tptp / item["file"]) if item["pool"] != "B" else (a.dir / item["file"])
    out = a.dir / "out"
    rows, described = [], {}

    def describe(f):
        """Clause count, Horn, equality of E's clause list in the file f."""
        if f not in described:
            try:
                cl = read_output((out / f).read_text())
                described[f] = {"cnf clauses": len(cl), "horn": all(sum(1 for pos, _ in c if pos) <= 1 for _, _, c in cl) if cl else None,
                                "equality": any(at[0] == "=" for _, _, c in cl for _, at in c) if cl else None}
            except Exception:
                described[f] = {"cnf clauses": 0, "horn": None, "equality": None}
        return described[f]
    try:
        conj = bool(CONJ.search(Path(src).read_text()))
    except OSError:
        conj = None
    base = {"item": name, "pool": item["pool"], "conjecture": conj}
    for r in runs:
        route, status = r["route"], r.get("status")
        cnf = out / r.get("cnf", f"{name}.cnf")
        row = {**base, **describe(cnf.name), "route": route, "status": status, "rerun": bool(r.get("rerun"))}
        if route.startswith("E ") and not row["cnf clauses"]:
            # E calls an empty clause list satisfiable; that says nothing about the problem
            row["status"], status = "not clausified", None
        if status == "Satisfiable" and route.startswith("E Select"):
            full = complete_clauses(a, item, src, "eprover")
            if full:
                units, row["definitions added"] = proposal(a, "eprover", full, cnf, out / r["output"])
                row["unit-only"] = unit_only(full, units, a.tptp)
                row["mixed"] = negsel(full, units, a.tptp)
            else:
                row["unit-only"] = row["mixed"] = {"result": "no complete clause list"}
        elif status == "Satisfiable" and route == "Vampire AVATAR":
            full = complete_clauses(a, item, src, "vampire")
            if full:
                units, row["definitions added"] = proposal(a, "vampire", full, None, out / r["output"])
                row["avatar"] = negsel(full, units, a.tptp)
            else:
                row["avatar"] = {"result": "no complete clause list"}
        elif status == "Satisfiable" and route == "Vampire fmb":
            row["finite"] = a.finite.get((name, row["rerun"])) or finite_check(src, out / r["output"], a.tptp)
        rows.append(row)
    return rows


def with_reruns(rows):
    """The rows with each rerun in place of the frozen run of the same item and route."""
    redone = {(r["item"], r["route"]) for r in rows if r.get("rerun")}
    return [r for r in rows if r.get("rerun") or (r["item"], r["route"]) not in redone]


def tables(rows, manifest):
    out = {}
    for pool in ("A1", "A2", "B"):
        items = [i["name"] for i in manifest["items"] if i["pool"] == pool]
        rs = [r for r in rows if r["pool"] == pool]
        by = defaultdict(list)
        for r in rs:
            by[r["item"]].append(r)
        t = {"items": len(items), "clausified": sum(1 for n in items if any(r["cnf clauses"] for r in by[n])),
             "horn": sum(1 for n in items if any(r["horn"] for r in by[n])),
             "with equality": sum(1 for n in items if any(r["equality"] for r in by[n]))}
        for route in ["E SelectSmallestNegLit lpo", "E SelectSmallestNegLit kbo", "E SelectLargestNegLit lpo",
                      "E SelectLargestNegLit kbo", "E NoSelection kbo", "Vampire AVATAR", "Vampire fmb"]:
            rr = [r for r in rs if r["route"] == route]
            t[route] = dict(Counter(r["status"] for r in rr))
        neg = [r for r in rs if r["route"].startswith("E Select") and r["status"] == "Satisfiable"]
        t["E negative selection: items finished"] = len({r["item"] for r in neg})
        for kind, horn in (("Horn", True), ("not Horn", False)):
            k = [r for r in neg if r["horn"] is horn]
            t[f"E negative selection, {kind}: finished / unit-only / mixed"] = [len({r["item"] for r in k})] + [
                len({r["item"] for r in k if r.get(x, {}).get("result") == "checked"}) for x in ("unit-only", "mixed")]
        for reader in ("unit-only", "mixed"):
            t[f"{reader}: items with a checked model"] = len({r["item"] for r in neg if r.get(reader, {}).get("result") == "checked"})
            t[f"{reader}: results by run"] = dict(Counter(r.get(reader, {}).get("result") for r in neg))
        t["mixed: of these only with definitions added"] = len(
            {r["item"] for r in neg if r.get("mixed", {}).get("result") == "checked"}
            - {r["item"] for r in neg if r.get("mixed", {}).get("result") == "checked" and not r["definitions added"]})
        av = [r for r in rs if r["route"] == "Vampire AVATAR" and r["status"] == "Satisfiable"]
        t["avatar: items finished"] = len(av)
        t["avatar: checked candidate"] = sum(1 for r in av if r.get("avatar", {}).get("result") == "checked")
        t["avatar: of these only with definitions added"] = sum(
            1 for r in av if r.get("avatar", {}).get("result") == "checked" and r["definitions added"])
        t["avatar: results"] = dict(Counter(r.get("avatar", {}).get("result") for r in av))
        fm = [r for r in rs if r["route"] == "Vampire fmb" and r["status"] == "Satisfiable"]
        t["finite: finished"] = len(fm)
        t["finite: models found"] = sum(1 for r in fm if r.get("finite", {}).get("result") != "no finite model printed")
        t["finite: verified"] = sum(1 for r in fm if r.get("finite", {}).get("result") == "checked")
        t["finite: results"] = dict(Counter(r.get("finite", {}).get("result") for r in fm))
        anymodel = {r["item"] for r in rs if r.get("mixed", {}).get("result") == "checked" or
                    r.get("avatar", {}).get("result") == "checked" or r.get("finite", {}).get("result") == "checked"}
        t["items with some checked model"] = len(anymodel)
        conj_items = {n for n in items if by[n] and by[n][0].get("conjecture")}
        t["items with a conjecture"] = len(conj_items)
        t["justified query: conjecture not entailed (a checked model of the axioms and its negation)"] = len(anymodel & conj_items)
        t["justified query: axioms consistent (a checked model, no conjecture)"] = len(anymodel - conj_items)
        t["items with a checked infinite or term model (mixed or avatar)"] = len(
            {r["item"] for r in rs if r.get("mixed", {}).get("result") == "checked" or r.get("avatar", {}).get("result") == "checked"})
        ok = lambda x: {r["item"] for r in rs if r.get(x, {}).get("result") == "checked"}
        t["a checked term model and no verified finite model"] = len((ok("mixed") | ok("avatar")) - ok("finite"))
        out[pool] = t
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("dir", type=Path)
    ap.add_argument("--eprover", required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--limit", type=int, help="only the first N items with runs (a dry run)")
    ap.add_argument("--out-dir", type=Path, help="where readout.ndjson and tables.json go (default DIR)")
    ap.add_argument("--keep-finite", action="store_true", help="take the finite models' verdicts from the readout.ndjson of DIR")
    ap.add_argument("--tables-only", action="store_true", help="recompute the tables from readout.ndjson; only "
                    "finite models that could not be read are looked at again")
    a = ap.parse_args()
    outdir = a.out_dir or a.dir
    outdir.mkdir(parents=True, exist_ok=True)
    kept = (a.dir / "readout.ndjson").read_text().splitlines() if a.keep_finite else []
    a.finite = {(r["item"], bool(r.get("rerun"))): r["finite"] for r in map(json.loads, kept) if "finite" in r}
    manifest = json.loads((a.dir / "manifest.json").read_text())
    runs = defaultdict(list)
    for line in (a.dir / "runs.ndjson").read_text().splitlines():
        r = json.loads(line)
        if r["route"] != "cnf":
            runs[r["item"]].append(r)
    redo = a.dir / "rerun.ndjson"
    for f in (redo, a.dir / "rerun-cnf.ndjson"):
        for line in f.read_text().splitlines() if f.exists() else []:
            r = json.loads(line)
            if r["route"] != "cnf":
                runs[r["item"]].append(r)
    items = [i for i in manifest["items"] if i["name"] in runs][:a.limit]
    rows = []
    if a.tables_only:
        rows = [json.loads(l) for l in (outdir / "readout.ndjson").read_text().splitlines()]
        where = {i["name"]: (a.tptp if i["pool"] != "B" else a.dir) / i["file"] for i in items}
        output = {(r["item"], r["route"], bool(r.get("rerun"))): r["output"] for rs in runs.values() for r in rs}
        for r in rows:
            if r.get("finite", {}).get("result") == "unreadable":
                r["finite"] = finite_check(where[r["item"]], a.dir / "out" / output[(r["item"], r["route"], r["rerun"])], a.tptp)
        (outdir / "readout.ndjson").write_text("".join(json.dumps(r) + "\n" for r in rows))
    else:
        with open(outdir / "readout.ndjson", "w") as log, ThreadPoolExecutor(a.jobs) as pool:
            for rs in pool.map(lambda it: item_rows(a, it, runs[it["name"]]), items):
                for r in rs:
                    log.write(json.dumps(r) + "\n")
                log.flush()
                rows.extend(rs)
    t = tables([r for r in rows if not r.get("rerun")], manifest)
    (outdir / "tables.json").write_text(json.dumps(t, indent=1) + "\n")
    print(json.dumps(t, indent=1))
    if redo.exists():
        t = tables(with_reruns(rows), manifest)
        (outdir / "tables-rerun.json").write_text(json.dumps(t, indent=1) + "\n")
        print("with Vampire's time-outs repeated under an instruction limit (rerun.ndjson):")
        print(json.dumps(t, indent=1))


if __name__ == "__main__":
    main()
