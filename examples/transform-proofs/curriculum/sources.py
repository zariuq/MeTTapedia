"""Run the appendix's actual foundation files in isolated output directories."""

import os
from pathlib import Path
import shutil
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
WORKSPACE = PROJECT.parent
COURSE = PROJECT / "MettaKernel/Curriculum"
LEAN_ROOT = PROJECT / "lean/mettapedia"
HOL = Path(os.environ.get("HOLDIR", WORKSPACE / "CakeML/HOL4"))
MM0 = WORKSPACE / "repos/mm0"
MEG = WORKSPACE / "repos/megalodon-1.13/bin/megalodon"
DK = WORKSPACE / "repos/dedukti/_build/default/commands/main.exe"
AGDA = Path(os.environ.get("AGDA", WORKSPACE / "repos/agda-2.8.0.2/bin/agda"))


def run(cmd, cwd, *, expect=True, errors=(), data=None, env=None):
    p = subprocess.run(list(map(str, cmd)), cwd=cwd, input=data, capture_output=True, env=env)
    text = (p.stdout + p.stderr).decode(errors="replace")
    if (p.returncode == 0) != expect or (
        not expect and not any(e.lower() in text.lower() for e in errors)
    ):
        raise ValueError(f"{cmd[0]} returned {p.returncode}: {text[-1600:]}")
    return text


def holmake(scripts, work, *, expect=True, errors=()):
    work.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ)
    cake = WORKSPACE / "CakeML"
    env.update(
        HOLDIR=str(HOL),
        PATH=os.pathsep.join(
            map(str, [cake / "hol-shims", cake / "polyml-local/bin", HOL / "bin", env["PATH"]])
        ),
    )
    for p in scripts:
        shutil.copyfile(p, work / p.name)
    targets = [p.name.removesuffix("Script.sml") + "Theory.uo" for p in scripts]
    return run(
        [
            HOL / "bin/Holmake",
            "-j1",
            f"HOLDIR={HOL}",
            f"POLY={cake}/polyml-local/bin/poly",
            *targets,
        ],
        work,
        expect=expect,
        errors=errors,
        env=env,
    )


def foundation_verdicts():
    results = []

    def record(path, verdict, detail=""):
        results.append((str(path.relative_to(COURSE)), verdict, detail))

    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        for f in sorted((COURSE / "Coq").glob("*.v")):
            shutil.copyfile(f, work / f.name)
            run(["rocq", "c", f.name], work)
            inline = sum(line.lstrip().startswith("Fail ") for line in f.read_text().splitlines())
            record(f, "accept", f"{inline} inline refusals" if inline else "")
        for f in sorted((COURSE / "Lean").glob("*.lean")):
            if not (f.name[:2].isdigit() or f.name.startswith("neg_")):
                continue
            ok = not f.name.startswith("neg_")
            run(["lean", f], LEAN_ROOT, expect=ok, errors=("error:", "error(lean."))
            record(f, "accept" if ok else "refuse")
        for f in sorted((COURSE / "Megalodon").glob("*.mg")):
            args = [MEG]
            side = f.with_suffix(".mg.pre")
            if side.exists():
                args.extend(
                    [
                        "-I",
                        MEG.parents[1] / "examples/egal" / side.read_text().splitlines()[0].strip(),
                    ]
                )
            ok = not f.name.startswith("neg_")
            problems = {
                "neg_type_mismatch.mg": "unknown proof x",
                "neg_unproved_goal.mg": "incomplete",
                "neg_wrong_exact.mg": "expected to prove",
            }
            run([*args, f], work, expect=ok, errors=(problems.get(f.name, ""),))
            record(f, "accept" if ok else "refuse")
        hs = sorted((COURSE / "HOL").glob("HOL[0-9][0-9]*Script.sml"))
        holmake(hs, work / "hol")
        for f in hs:
            record(f, "accept")
        for f in sorted((COURSE / "HOL/neg").glob("*Script.sml")):
            holmake(
                [f], work / f.stem, expect=False, errors=("type", "unsolved", "tactic", "proof")
            )
            record(f, "refuse")
        for f in sorted((COURSE / "DeduktiLambdapi").glob("*.dk")):
            ok = not f.name.startswith("neg_")
            run([DK, "check", "--coc", f], work, expect=ok, errors=("error", "convertible", "type"))
            record(f, "accept" if ok else "refuse")
        mm = work / "mm0-c"
        run(["cc", "-O2", MM0 / "mm0-c/main.c", "-o", mm], work)
        theory = COURSE / "MM0/EqualitySharing.mm0"
        run([mm, theory.with_suffix(".mmb")], work, data=theory.read_bytes())
        record(theory, "accept", "paired with the published EqualitySharing.mmb")
        for f in sorted((COURSE / "ProgramVerification/CoqPLF").glob("*.v")):
            shutil.copyfile(f, work / f.name)
            run(["rocq", "c", f.name], work)
            inline = sum(line.lstrip().startswith("Fail ") for line in f.read_text().splitlines())
            record(f, "accept", f"{inline} inline refusals" if inline else "")
        for f in sorted((COURSE / "ProgramVerification/Lean").glob("*.lean")):
            ok = not f.name.startswith("neg_")
            run(["lean", f], LEAN_ROOT, expect=ok, errors=("termination", "decreasing"))
            record(f, "accept" if ok else "refuse")
        smoke = COURSE / "ProgramVerification/HOL4CakeML/smokeScript.sml"
        holmake([smoke], work / "hol-smoke")
        record(smoke, "accept", "HOL4 theory built; separate from compiling the program to CakeML")
        bad = COURSE / "ProgramVerification/HOL4CakeML/neg/neg_typeerrorScript.sml"
        holmake([bad], work / "hol-smoke-negative", expect=False, errors=("type", "exception"))
        record(bad, "refuse")
        cross = COURSE / "CrossSmoke"
        for name, cmd, cwd in [
            ("smoke.v", ["rocq", "c"], work),
            ("smoke.lean", ["lean"], LEAN_ROOT),
            ("smoke.mg", [MEG], work),
        ]:
            f = cross / name
            shutil.copyfile(f, work / name)
            run([*cmd, work / name], cwd)
            record(f, "accept", "cross-system smoke")
        # PLFA is a book source with its own module flags. Check the original
        # chapter, rather than importing it under a more restrictive policy.
        plfa = WORKSPACE / "repos/itp-curriculum-sources/agda_plfa/src"
        std = Path(os.environ.get("AGDA_STDLIB", WORKSPACE / "repos/agda-stdlib-2.4/src"))
        run(
            [AGDA, "--no-libraries", "-i", plfa, "-i", std, plfa / "plfa/part1/Induction.lagda.md"],
            work,
        )
        results.append(
            (
                "PLFA/plfa.part1.Induction",
                "accept",
                "original book chapter, including +-identityʳ and +-comm",
            )
        )
    return results


if __name__ == "__main__":
    for row in foundation_verdicts():
        print("\t".join(row))
