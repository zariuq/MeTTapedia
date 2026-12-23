#!/usr/bin/env python3
"""Replay a fixed corpus without invoking a search engine. See REPLAY.txt for scope."""
from collections import Counter
import hashlib
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT if (ROOT / "cert_format.py").exists() else ROOT.parent / "finite_images"))
import cert_format as cf
import finite_encoding as fe


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def read(path):
    return json.loads(path.read_text(encoding="utf-8"))


def parse_dimacs(path, row):
    """The saved encoder writes exactly one clause per line."""
    clauses = []
    header = False
    for line in path.read_text().splitlines():
        fields = line.split()
        if not fields or fields[0] == "c":
            continue
        if not header:
            require(fields == ["p", "cnf", str(row["nvars"]), str(row["nclauses"])], path)
            header = True
            continue
        values = list(map(int, fields))
        require(values[-1] == 0 and all(0 < abs(x) <= row["nvars"] for x in values[:-1]), path)
        clauses.append(values[:-1])
    require(header and len(clauses) == row["nclauses"], path)
    return clauses


def traces(base):
    data = read(base / "trackA3_results.json")
    runs = data["runs"]
    require(len(runs) == len({r["id"] for r in runs}) == 29, "run count")
    require({p.stem for p in (base / "raw").glob("*.txt")} == {r["id"] for r in runs}, "log set")
    for r in runs:
        problem = r["problem"]
        require(problem == Path(problem).name, problem)
        require(digest(base / "inputs" / problem) == r["input_sha256"] == data["input_hashes"][problem], problem)
        raw = base / "raw" / (r["id"] + ".txt")
        require(digest(raw) == r["raw_sha256"], raw)
        if r["qualification_class"] == "UNMODIFIED_SATURATION":
            text = raw.read_text()
            require(not ("Definitions and Model Updates" in text and "define " in text), raw)
            if r["prover"] == "vampire":
                args = r["args"]
                for flag in ("-av", "-updr"):
                    require(args[args.index(flag) + 1] == "off", raw)
    print("29 trace/input bindings checked (not proofs of saturation)")


def task(base, key):
    path = base / "producer_inputs" / f"task_{key}.json"
    obj = read(path)
    require(obj["task_hash"][:16] == key, path)
    return obj


def check_tables(base, label, expected, count):
    directory = base / label
    require(len(expected) == count and {p.name for p in directory.glob("*.json")} == set(expected), label)
    for name, (key, size, cert_hash) in expected.items():
        cert = read(directory / name)
        require(cert["cert_sha256"] == cert_hash and cert["carrier_size"] == size, name)
        ok, msg = cf.verify_certificate_strict(task(base, key[:16]), cert)
        require(ok and cert["task_hash"].startswith(key), f"{name}: {msg}")
    print(f"{label}: {count} tables checked")


def tables(base):
    rows = read(base / "trackC_summary.json")["per_task_records"]
    keys = sorted(r["task_hash"] for r in rows)
    require(hashlib.sha256("".join(keys).encode()).hexdigest() ==
            "b5c786bbb99f7a7051c74ec393a770bcbdd263209d0ccd01d635f9d4a6cc6212", "wrong STAMP questions")
    require(Counter(r["min_k"] for r in rows) == {11: 68, 21: 10}, "best-found size split")
    for label, field in (("certs_size21_78", "cert21_sha256"), ("certs_min_78", "certmin_sha256")):
        expected = {"cert_" + r["task_hash"][:16] + ".json":
                    (r["task_hash"], 21 if field == "cert21_sha256" else r["min_k"], r[field]) for r in rows}
        check_tables(base, label, expected, 78)
    transfer = read(base / "transfer_results.json")
    require(len(transfer) == len({r["task_hash"] for r in transfer}) == 60, "transfer denominator")
    expected = {}
    for r in transfer:
        key = r["task_hash"]
        for mode in ("P_only", "P_plus_E"):
            result = r[mode]
            if result["status"] == "DISCOVERED_VERIFIED":
                expected[f"cert_{mode}_{key}.json"] = (key, result["k"], result["cert_sha256"])
    check_tables(base, "certs_transfer", expected, 64)


def exclusions(base):
    directory = base / "rup_exclusions"
    rows = [r for r in read(base / "exclusion_results.json") if r.get("proof_prefix")]
    names = {f"{kind}_law{law}_hard_n{n}" for law in (1486, 2126)
             for kind, stop in (("raw_nosym", 6), ("struct_transport", 8)) for n in range(2, stop)}
    require(len(rows) == 20 and {r["proof_prefix"] for r in rows} == names, "proof set")
    require({p.name for p in directory.iterdir()} == {n + ext for n in names for ext in (".cnf", ".rup")},
            "proof files")
    for row in rows:
        key = row["proof_prefix"]
        require(key.endswith(f"_{row['target']}_n{row['n']}") and row["status"] == "UNSAT", key)
        clauses = parse_dimacs(directory / (key + ".cnf"), row)
        obj = task(base, row["task_hash"])
        if key.startswith("raw_"):
            eqs = fe.get_task_equations(obj, include_source=True, include_final=False)
            enc = fe.ExactFiniteModelEncoder(obj, row["n"], sym_break=False, equations_override=eqs)
            enc.encode()
            require(enc.clauses == clauses and enc.next_var - 1 == row["nvars"], key)
        proof = (directory / (key + ".rup")).read_text().splitlines()
        ok, msg = fe.verify_rup_proof(clauses, proof)
        require(ok and len(proof) == row["rup_lines"], f"{key}: {msg}")
    print("20 RUP proofs checked; 8 raw encodings regenerated, 12 structural CNFs as supplied")


def main():
    lines = (ROOT / "SHA256SUMS").read_text().splitlines()
    files = {p.relative_to(ROOT).as_posix() for p in ROOT.rglob("*") if p.is_file()} - {"SHA256SUMS"}
    require(len(lines) == len(files), "manifest size")
    for line in lines:
        expected, rel = line.split("  ", 1)
        require(rel in files and digest(ROOT / rel) == expected, rel)
        files.remove(rel)
    print(f"{len(lines)} manifest entries checked", flush=True)
    fx = ROOT / "exchange_fixture"
    subprocess.run([sys.executable, "-I", "-B", fx / "verify_exchange_and_receipts.py", fx], check=True)
    traces(ROOT / "trackA3")
    tables(ROOT / "trackC")
    exclusions(ROOT / "trackC")
    print("ALL INDEPENDENT REPLAY CHECKS PASSED.")


if __name__ == "__main__":
    main()
