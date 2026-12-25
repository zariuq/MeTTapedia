"""Controls for cert_to_lean.py: the kernel accepts the checked cover's certificates and rejects forged ones.

  python3 -I -B test_cert_to_lean.py --lean-root LEAN_ROOT

Each case writes a Lean file to a temporary directory and compiles it with `lake env lean` against the built
modules. The forged certificates: a closed over-approximation (odd accepted in the even state of route a),
which only the justification check can refuse, and a wrong transition, which breaks a representative. The last
cases change the translated evidence of the cover judgement (CoverRunModule.lean): another conclusion, the
evidence of route a offered for route b, and an assumption used outside its branch.
"""
import argparse, copy, json, re, subprocess, sys, tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
failures = 0


def expect(name, ok, detail=""):
    global failures
    failures += not ok
    print(("ok   " if ok else "FAIL ") + name + ("" if ok else f"  {detail}"))


def lean(root, path):
    return subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", "MemoryMax=8G", "-p", "MemorySwapMax=0", "--",
                           "lake", "env", "lean", "-DwarningAsError=true", str(path)], cwd=root, capture_output=True, text=True)


def compile_report(root, report, work, name):
    rp = work / f"{name}.json"
    rp.write_text(json.dumps(report))
    text = subprocess.run([sys.executable, "-I", "-B", str(HERE / "cert_to_lean.py"), str(HERE / "examples/routes.p"),
                           str(rp), "--name", "routes", "--atom", "fire"], capture_output=True, text=True)
    path = work / f"{name}.lean"
    path.write_text(text.stdout)
    r = lean(root, path)
    text = path.read_text()
    errs = [int(m[1]) for m in re.finditer(rf"{re.escape(path.name)}:(\d+):\d+: error", r.stdout + r.stderr)]
    first = None
    if errs:
        lines = text.splitlines()
        for i in range(errs[0] - 1, -1, -1):
            m = re.match(r"(theorem|def) (\S+)", lines[i])
            if m:
                first = m[2]
                break
    return r.returncode, first


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-root", type=Path, required=True)
    a = ap.parse_args()
    report = json.loads((HERE / "examples/routes-cover.json").read_text())
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        rc, first = compile_report(a.lean_root, report, work, "clean")
        expect("the checked cover's certificates are accepted by the kernel", rc == 0, f"first error in {first}")
        over = copy.deepcopy(report)
        ba = next(b for b in over["branches"] if b["assignment"] == [True, False])
        ba["certificate"]["accept"]["odd"].append(["{even}"])
        rc, first = compile_report(a.lean_root, over, work, "over")
        expect("a closed over-approximation is refused by the justification check",
               rc != 0 and first == "check_route_a", f"rc={rc}, first error in {first}")
        wrong = copy.deepcopy(report)
        ba = next(b for b in wrong["branches"] if b["assignment"] == [True, False])
        ba["certificate"]["delta"] = [d if d[:2] != ["s", ["{odd}"]] else ["s", ["{odd}"], "{odd}"]
                                      for d in ba["certificate"]["delta"]]
        rc, first = compile_report(a.lean_root, wrong, work, "wrong")
        expect("a wrong transition is refused at its first failing obligation (a representative no longer runs to its state)",
               rc != 0 and first == "reps_route_a", f"rc={rc}, first error in {first}")
        source = (a.lean_root / "Mettapedia/Validation/SaturatedModels/SaturationReadout/CoverRunModule.lean").read_text()
        start = source.index("theorem module_fire :"), source.index("theorem module_carried :")
        for name, old, new, where in [
                ("evidence for fire is refused for odd(z)", "Entailed (fun b => (b, Fact.fire)) :=",
                 "Entailed (fun b => (b, Fact.oddz)) :=", start[0]),
                ("route a's evidence is refused on route b", "Holds.b_fire", "Holds.a_fire", start[0]),
                ("an assumption is refused outside its branch", "Holds.a_fire", "h", start[1])]:
            i = source.index(old, where)
            path = work / "forged.lean"
            path.write_text(source[:i] + new + source[i + len(old):])
            r = lean(a.lean_root, path)
            errs = re.findall(r"forged\.lean:(\d+):", r.stdout + r.stderr)
            line = source[:i].count("\n") + 1
            expect(name, r.returncode != 0 and errs and abs(int(errs[0]) - line) <= 1, f"{r.returncode} {errs[:3]} {line}")
    print("failures:", failures)
    sys.exit(1 if failures else 0)


if __name__ == "__main__":
    main()
