"""One end-to-end run on examples/routes.p, with each step's artifact consumed by the next.

  python3 -I -B transcript.py OUT --vampire V --cetta C [--tptp TPTP --e-runs E7_RUNS_DIR]

  1 fresh prover output     Vampire with AVATAR; the saturation and the split trace are kept
  2 checked model           the branch of the run is read from its units; make_cover.py builds a cover,
                            branches.py checks it against routes.p (not against the saturation)
  3 Relay observation       e2e.metta checks the branch certificates in Relay and asks about fire
  4 challenge               "odd(z) is entailed" meets a countermodel: branch b's least model
  5 withdrawal              the derivation of fire on branch b is withdrawn: no claim, not the opposite
  6 repaired observation    a fresh derivation for branch b
  7 ablation                answers by raw lookup in the saturation, against the checked answers
  8 cost                    times of each step, and replay against recomputation
"""
import argparse, hashlib, json, re, shutil, subprocess, sys, time
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE / "relay"))
from branches import answer, check
from regular import Certificate, Program, parse_atom
from tptp import read_output, read_problem, show
from to_metta import certificate as cert_metta, program as prog_metta


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()[:16]


def timed(f):
    t = time.monotonic()
    r = f()
    return r, round(time.monotonic() - t, 3)


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--tptp", type=Path, help="TPTP root, for the cost comparison on CAT020-1")
    ap.add_argument("--e-runs", type=Path, help="folder with CAT020-1-SelectLargestNegLit-lpo.out")
    a = ap.parse_args()
    if a.out.exists():
        ap.error("choose a new output directory")
    a.out.mkdir(parents=True)
    vampire = shutil.which(a.vampire)
    cetta = shutil.which(a.cetta)
    if not vampire or not cetta:
        ap.error("could not locate both executables")
    problem = HERE / "examples" / "routes.p"
    log = [f"# End-to-end transcript: routes.p", "", f"problem sha256 {sha(problem)}", ""]

    # 1 fresh prover output
    cmd = [str(Path(vampire).resolve()), "--mode", "vampire", "-t", "10", "-m", "1024", "-av", "on", "-s", "11",
           "--show_splitting", "on", "-p", "tptp", problem.name]
    out, t1 = timed(lambda: subprocess.run(cmd, cwd=problem.parent, timeout=60, check=True, capture_output=True, text=True).stdout)
    (a.out / "vampire.txt").write_text(out)
    status = re.search(r"SZS status (\w+)", out)
    if not status or status[1] != "Satisfiable":
        sys.exit("Vampire did not report a satisfiable saturation")
    log += ["## 1 Prover output", f"`vampire -av on -s 11 --show_splitting on -p tptp routes.p` ({t1} s): "
            f"{status[1] if status else 'no status'}; kept as vampire.txt (sha256 {sha(a.out / 'vampire.txt')})", ""]
    sat = out.split("SZS output start Saturation.")[1].split("SZS output end Saturation.")[0]
    units = {lits[0] for _, _, lits in read_output(sat) if len(lits) == 1}
    split = ["route_a", "route_b"]
    assignment = [(True, parse_atom(s)) in units for s in split]
    log += [f"split assignment read from the units of the saturation: {dict(zip(split, assignment))}", ""]

    # 2 checked model
    cover = a.out / "cover.json"
    _, t2a = timed(lambda: subprocess.run([sys.executable, "-I", "-B", str(HERE / "make_cover.py"), str(problem), str(cover),
                                           "--split", *split, "--upper", "pair"], check=True, capture_output=True))
    report = json.loads(cover.read_text())
    (sp, done), t2b = timed(lambda: check(problem, report))
    branches = [k for k, _ in done]
    log += ["## 2 Checked model", f"make_cover.py ({t2a} s) and branches.py ({t2b} s): cover with branches {branches}, "
            f"eliminated {[e['assignment'] for e in report['eliminated']]}; the AVATAR branch is "
            f"{'a listed branch' if tuple(assignment) in branches else 'NOT listed'}", ""]

    # 3-6 Relay
    names = {(False, True): "b", (True, False): "a"}
    clauses = read_problem(problem)
    from branches import reduce
    lines = []
    for b in report["branches"]:
        key = tuple(b["assignment"])
        value = dict(zip([parse_atom(s) for s in split], key))
        left = reduce(clauses, [parse_atom(s) for s in split], value)
        tmp = a.out / f"branch-{names[key]}.p"
        tmp.write_text("\n".join(f"cnf({n}, {r}, ( {' | '.join(('' if pos else '~') + show(at) for pos, at in c)} ))."
                                 for n, r, c, o in left) + "\n")
        lines.append(f"(= (e2e:program {names[key]}) {prog_metta(tmp)})")
        lines.append(f"(= (e2e:certificate {names[key]}) {cert_metta(b['certificate'])})")
    lines.append(f"(= (e2e:avatar) (Branch {names.get(tuple(assignment), 'unlisted')}))")
    # Never overwrite the library fixture, even when two transcripts run together.
    for source in ("readout.metta", "e2e.metta", "modules.metta"):
        shutil.copyfile(HERE / "relay" / source, a.out / source)
    data = a.out / "e2e_data.metta"
    data.write_text("\n".join(lines) + "\n")
    rel, t3 = timed(lambda: subprocess.run([str(Path(cetta).resolve()), "--quiet", "--lang", "relay", "e2e.metta"],
                                           cwd=a.out, timeout=300, check=True,
                                           capture_output=True, text=True).stdout)
    (a.out / "relay.txt").write_text(rel)
    log += ["## 3-6 Relay", f"e2e.metta ({t3} s), data e2e_data.metta (sha256 {sha(data)}):", "", "```", rel.strip(), "```", ""]

    # 7 ablation: raw lookup in the saturation
    raw = {}
    for q in ["even(s(z))", "odd(z)", "route_b", "fire"]:
        at = parse_atom(q)
        raw[q] = "true" if (True, at) in units else "false" if (False, at) in units else "absent"
    checked = {q: answer(done, parse_atom(q), sp)[0] for q in raw}
    log += ["## 7 Ablation: raw lookup in the saturation against the checked cover", "", "| atom | raw lookup | checked over all models |", "|---|---|---|"]
    log += [f"| {q} | {raw[q]} | {checked[q]} |" for q in raw]
    log += ["", "The raw answers repeat the branch assumptions of one AVATAR branch as if they were consequences.", ""]

    # 8 cost: replay of the cover against recomputation from scratch
    _, t_replay = timed(lambda: check(problem, report))
    _, t_recompute = timed(lambda: subprocess.run([sys.executable, "-I", "-B", str(HERE / "make_cover.py"), str(problem),
                                                   str(a.out / "cover2.json"), "--split", *split, "--upper", "pair"],
                                                  check=True, capture_output=True))
    log += ["## 8 Cost", f"prover {t1} s; cover construction {t2a} s; cover check {t2b} s; Relay {t3} s; "
            f"replaying the checked cover again {t_replay} s; recomputing it {t_recompute} s.", ""]
    # where recomputation wins: one closed query against checking a whole certificate
    import negsel
    runs, tptp = a.e_runs, a.tptp
    if runs and tptp and runs.exists() and tptp.exists():
        text = (runs / "CAT020-1-SelectLargestNegLit-lpo.out").read_text()
        (res, model), t_check = timed(lambda: negsel.check(tptp / "Problems/CAT/CAT020-1.p", text, tptp))
        q = parse_atom("product(compose(a,b),domain(compose(a,b)),compose(a,b))")
        model.sig.setdefault("a", 0); model.sig.setdefault("b", 0)
        val, t_one = timed(lambda: model.holds_ground(q))
        log += [f"One closed query in the designated model of CAT020-1, evaluated directly: {val} in {t_one} s; "
                f"checking the model against all {res['input clauses']} input clauses first: {t_check} s. "
                "For one query, evaluation wins; the check pays when the model answers many questions or "
                "negative ones, which evaluation alone cannot justify.", ""]
    (a.out / "transcript.md").write_text("\n".join(log) + "\n")
    print("\n".join(log))
    if tuple(assignment) not in branches:
        sys.exit("the prover branch is missing")
    expected = [
        "[(Closed a Closed)]", "[(Closed b Closed)]",
        f"[(AvatarBranch (Branch {names[tuple(assignment)]}))]",
        "[(FireA (Release Holds (By deriv-a)))]", "[(FireB (Release Holds (By deriv-b)))]",
        "[(Challenge (Answer Fails (By oddz-b)))]",
        "[(Withdrawn (AskForEvidence ", "[(Repaired (Release Holds (By deriv-b2)))]",
    ]
    rows = rel.splitlines()
    if (len(rows) != len(expected) or rows[:6] != expected[:6] or rows[7] != expected[7]
            or not rows[6].startswith(expected[6]) or "(Insufficient (Accepted fire))" not in rows[6]):
        sys.exit("unexpected Relay answers; see relay.txt")


if __name__ == "__main__":
    main()
