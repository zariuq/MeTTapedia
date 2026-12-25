"""The axioms behind the Lean theorems of the saturation readout.

  python3 -I -B audit_lean.py [--lean-root LEAN]

Builds the modules in `Mettapedia/Logic/SaturatedModels/SaturationReadout` and follows every declaration
below that namespace down to the axioms it uses. Only propext, Classical.choice and Quot.sound are allowed.
"""
import argparse, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
SPACE = "Mettapedia.Logic.SaturatedModels.SaturationReadout"
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
LEAN = """
open Lean Elab Command
partial def reach (env : Environment) (c : Name) (seen ax : NameSet) : NameSet × NameSet :=
  if seen.contains c then (seen, ax) else
  let seen := seen.insert c
  match env.checked.get.find? c with
  | none => (seen, ax)
  | some i =>
    let ax := if i.isAxiom then ax.insert c else ax
    let used := i.type.getUsedConstants ++ (i.value? (allowOpaque := true)).elim #[] (·.getUsedConstants)
    let more := match i with
      | .inductInfo v => v.ctors.toArray | .ctorInfo v => #[v.induct] | .recInfo v => v.all.toArray | _ => #[]
    (used ++ more).foldl (fun (s, a) d => reach env d s a) (seen, ax)
run_cmd liftCoreM do
  let env ← getEnv
  let mut n := 0; let mut m := 0; let mut seen : NameSet := {}; let mut ax : NameSet := {}
  for (c, i) in env.constants.toList do
    if (`SPACE).isPrefixOf (privateToUserName c) then
      n := n + 1
      if i matches .thmInfo _ then m := m + 1
      let (s, a) := reach env c seen ax
      seen := s; ax := a
  IO.println s!"{n} declarations, {m} theorems; axioms: {", ".intercalate (ax.toList.map toString)}"
"""


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--lean-root", type=Path, default=HERE.parents[2] / "lean" / "mettapedia")
    a = ap.parse_args()
    folder = a.lean_root / SPACE.replace(".", "/")
    mods = [f"{SPACE}.{f.stem}" for f in sorted(folder.glob("*.lean"))]
    b = subprocess.run(["lake", "build", *mods], cwd=a.lean_root, capture_output=True, text=True)
    if b.returncode:
        sys.exit(b.stdout[-2000:] + "build failed")
    src = "".join(f"import {m}\n" for m in mods) + LEAN.replace("SPACE", SPACE)
    r = subprocess.run(["lake", "env", "lean", "--stdin"], input=src, cwd=a.lean_root, capture_output=True, text=True)
    m = re.search(r"(\d+) declarations, (\d+) theorems; axioms: (.*)", r.stdout)
    if r.returncode or not m or not int(m[2]):
        sys.exit(r.stderr + r.stdout)
    bad = sorted(set(m[3].split(", ")) - STANDARD - {""})
    print(f"{len(mods)} modules, {m[0]}" + (f"; NOT ALLOWED: {bad}" if bad else ""))
    sys.exit(1 if bad else 0)


if __name__ == "__main__":
    main()
