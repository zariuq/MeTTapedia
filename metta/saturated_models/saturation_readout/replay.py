"""Replay every check of the saturation readout without running a prover.

  python3 -I -B replay.py [--lean-root LEAN] --cetta CETTA --tptp TPTP [--runs RUNS] [--full] [--mutations]

Each step reads saved artifacts and checks them with the readers of this folder:

  controls      test_negsel, test_regular, test_second_reader, test_fol, test_branches (normal and -O)
  seven         negsel.py on the 28 saved E runs of the seven development cases        (needs --runs)
  survey        check_survey.py on all 244 saved runs with a negative selection          (with --full)
  fuzz          fuzz_regular.py, seed 7, 150 programs
  audit         audit_narrowing.py: the solver and the clause check against independent evaluation, and the
                same audit with the faulty pruning rule restored, which must fail
  cover         branches.py on the saved cover of the end-to-end transcript             (needs --runs)
  relay         test_relay_all.py (with the generated cover theory), cover_module.py (the same judgement as a
                GSLT module: derivation, a receiver, over-trusting senders, withdrawal) and test_gate_relay.py
  lean          audit_lean.py, the axioms behind the Lean theorems               (needs --lean-root)
  mutations     mutate_readout.py                                (with --mutations)

RUNS has the outputs of e_runs.py and transcript.py; the repository does not contain them.
The exit status is 0 only if every step that ran passed. Nothing here calls E or Vampire. The digest of the
CeTTa binary and of the library beside it is printed first and compared at the end: a Relay step can fail
because the engine is another one than before.
"""
import argparse, hashlib, itertools, json, subprocess, sys, tempfile, time
from pathlib import Path

HERE = Path(__file__).resolve().parent


def step(name, cmd, cwd=HERE, ok=lambda p: p.returncode == 0):
    t = time.monotonic()
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    good = ok(p)
    tail = (p.stdout.strip().splitlines() or [""])[-1][:150]
    print(f"{'ok  ' if good else 'FAIL'} {name:34s} {time.monotonic() - t:7.1f} s  {tail}", flush=True)
    return good


def engine(cetta):
    """Digests of the binary and of the MeTTa library beside it."""
    binary = Path(cetta).resolve()
    try:
        library = hashlib.sha256()
        files = sorted((binary.parent / "lib").rglob("*.metta"))
        for f in files:
            library.update(str(f.relative_to(binary.parent)).encode() + b"\0" + f.read_bytes())
        return f"binary {hashlib.sha256(binary.read_bytes()).hexdigest()[:16]}, " \
               f"library {library.hexdigest()[:16]} ({len(files)} files)"
    except OSError as e:
        return f"not readable ({type(e).__name__})"


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-root", type=Path)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--fixture", type=Path, default=HERE.parent / "clocked-gate-v1.json")
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--runs", type=Path)
    ap.add_argument("--full", action="store_true")
    ap.add_argument("--mutations", action="store_true")
    a = ap.parse_args()
    if a.full and not a.runs:
        ap.error("--full needs --runs")
    if a.mutations and not a.lean_root:
        ap.error("--mutations needs --lean-root")
    for k in ("lean_root", "fixture", "tptp", "runs"):  # the steps run in other folders
        if getattr(a, k):
            setattr(a, k, getattr(a, k).resolve())
    a.cetta = str(Path(a.cetta).resolve())
    py = [sys.executable, "-I", "-B"]
    results = []
    before = engine(a.cetta)
    print("engine:", before, flush=True)
    for t in ["test_negsel.py", "test_regular.py", "test_second_reader.py", "test_fol.py"]:
        results.append(step(t, [*py, t]))
        results.append(step(t + " -O", [sys.executable, "-O", "-I", "-B", t]))
    avatar = a.runs / "avatar-2026-12-24" / "routes-vampire-s11.txt" if a.runs else None
    extra = ["--vampire-output", str(avatar)] if avatar and avatar.exists() else []
    results.append(step("test_branches.py", [*py, "test_branches.py", *extra]))
    results.append(step("test_branches.py -O", [sys.executable, "-O", "-I", "-B", "test_branches.py", *extra]))
    if a.runs:
        e7 = a.runs / "e7-2026-12-24"
        names = ["CAT001-2", "CAT002-2", "CAT020-1", "CAT020-2", "GRP395-1", "NLP245-1", "SWV973-1"]
        required = {f"{p}-{s}-{o}.out" for p, s, o in itertools.product(
            names, ["SelectSmallestNegLit", "SelectLargestNegLit"], ["lpo", "kbo"])}
        if {f.name for f in e7.glob("*.out")} != required:
            sys.exit("Missing or unexpected runs: expected 7 problems × 2 selections × 2 orders")
        bad = 0
        for out in sorted(e7.glob("*.out")):
            name = out.stem.split("-Select")[0]
            problem = next((a.tptp / "Problems").glob(f"*/{name}.p"))
            p = subprocess.run([*py, "negsel.py", str(problem), str(out), "--tptp", str(a.tptp)], cwd=HERE,
                               capture_output=True, text=True)
            bad += p.returncode != 0
        print(f"{'ok  ' if not bad else 'FAIL'} the seven, 28 saved runs: {28 - bad} checked", flush=True)
        results.append(bad == 0)
        cover = a.runs / "transcript-2026-12-24" / "cover.json"
        if not cover.is_file():
            sys.exit("Missing transcript cover")
        results.append(step("transcript cover", [*py, "branches.py", "examples/routes.p", str(cover), "--query", "fire"],
                                ok=lambda p: p.returncode == 0 and '"fire": "entailed"' in p.stdout))
        if a.full:
            with tempfile.TemporaryDirectory() as work:
                out = Path(work) / "survey.ndjson"
                results.append(step("survey, 244 runs", [*py, "check_survey.py", str(a.runs / "e-survey-2026-12-24"), str(out),
                                                         "--tptp", str(a.tptp), "--clocked", "../recognizable_saturation/clocked_machine/out/family/problems",
                                                         "--previous", "../recognizable_saturation/horn_survey/out/negative.ndjson", "--jobs", "2", "--expect-all", "244"]))
    results.append(step("fuzz, seed 7", [*py, "fuzz_regular.py", "--programs", "150", "--seed", "7"]))
    audit = [*py, "audit_narrowing.py", "--goals", "5", "--clauses", "600"]
    results.append(step("narrowing audit", [*audit, "--systems", "60", "--seed", "1"]))
    results.append(step("narrowing audit finds the old rule", [*audit, "--systems", "5", "--seed", "5", "--without", "release"],
                        ok=lambda p: p.returncode == 1 and "has a false instance" in p.stdout))
    results.append(step("relay clients", [*py, "test_relay_all.py", "--cetta", a.cetta], cwd=HERE / "relay"))
    results.append(step("cover module", [*py, "cover_module.py", "--cetta", a.cetta], cwd=HERE / "relay"))
    results.append(step("relay gate", [*py, "test_gate_relay.py", "--cetta", a.cetta, "--fixture", str(a.fixture)], cwd=HERE / "relay"))
    if a.lean_root:
        results.append(step("lean audit", [*py, "audit_lean.py", "--lean-root", str(a.lean_root)]))
        if a.mutations:
            results.append(step("lean mutations", [*py, "mutate_readout.py", "--lean-root", str(a.lean_root)]))
    after = engine(a.cetta)
    if after != before or before.startswith("not readable"):
        results.append(False)
        print("the engine changed during this replay:", after)
    print(f"{sum(results)} of {len(results)} steps passed")
    sys.exit(0 if all(results) else 1)


if __name__ == "__main__":
    main()
