"""Regression checks for the two branches of guarded symmetry breaking."""
import itertools
import json
from pathlib import Path
import sys
import tempfile

sys.path.insert(0, str(Path(__file__).resolve().parent))
import blind_discover as bd


def require(ok, reason):
    if not ok:
        raise ValueError(reason)


def check_four():
    task = {"signature": {"constants": ["a", "b"]}}
    meta = {"fn": "m", "norm_goals": [[["C", "a"], ["C", "b"]]], "extra_eqs": [],
            "transposed": False, "p_lt_c_witness": None}
    for solver in (bd.solve_law1486_sat, bd.solve_law1486_asp):
        for symmetry in (False, True):
            result = solver(task, meta, 4, wall_s=10, use_sym_break=symmetry)
            require(result["status"] == "SAT", (solver.__name__, symmetry, result))
            op, points = result["table"], result["const_tab"]
            require(points["a"] != points["b"], "collapsed constants")
            require({op[x][x] for x in range(4)} == set(range(4)), "not all squares")
            for x, y, z in itertools.product(range(4), repeat=3):
                require(x == op[op[y][x]][op[x][op[z][z]]], (x, y, z))
    print("4/4 SAT and ASP runs checked on the all-square control")


def check_archived(base):
    rows = json.loads((base / "exclusion_results.json").read_text())
    seen = set()
    for row in rows:
        key = row.get("proof_prefix") or ""
        if not key.startswith("struct_transport_"):
            continue
        path = bd.BASELINE_DIR / "producer_inputs" / ("task_" + row["task_hash"] + ".json")
        task = json.loads(path.read_text())
        meta = bd.detect_single_binary_rect_law(task, use_final_e=False)
        witness = meta["p_lt_c_witness"]
        require(witness and witness["is_square_goal"], key)
        cnf, _ = bd.encode_law1486_cnf(row["n"], task["signature"]["constants"],
                                      meta["norm_goals"], meta["extra_eqs"], meta["fn"],
                                      p_lt_c_witness=witness)
        with tempfile.TemporaryDirectory() as td:
            out = Path(td) / "transport.cnf"
            cnf.write_dimacs(out)
            require(out.read_bytes() == (base / "rup_exclusions" / (key + ".cnf")).read_bytes(), key)
        seen.add((meta["law_kind"], row["n"]))
    require(seen == set(itertools.product(("law1486", "law2126"), range(2, 8))), seen)
    print("12 structural CNFs reproduced from square-obstruction tasks")


if __name__ == "__main__":
    for lines, rc in (([], 20), (["UNKNOWN"], 0), (["UNSAT"], 1), (["SAT"], 10)):
        require(bd.minisat_status(lines, rc) == "SOLVER_ERROR", (lines, rc))
    require(bd.minisat_status(["UNSAT"], 20) == "UNSAT", "negative status")
    check_four()
    check_archived(Path(sys.argv[1]) if len(sys.argv) > 1 else bd.WORK_ROOT / "trackC_runs")
