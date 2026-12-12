"""Reproduce the probes with the workspace toolchains."""

import json
from pathlib import Path
import subprocess
import os
from tempfile import TemporaryDirectory

work = Path(__file__).resolve().parent
project = work.parents[2]
workspace = project.parent
kernel = Path(os.environ.get("TCALC_ROOT", workspace / "tcalc")).resolve()
cetta = Path(
    os.environ.get("CETTA", workspace / "hyperon/cetta-megalodon-source-20261104/cetta")
).resolve()
lean_project = project / "lean/mettapedia"


def run(args, cwd=workspace):
    p = subprocess.run(args, cwd=cwd, capture_output=True, text=True, timeout=180)
    if p.returncode:
        raise RuntimeError(p.stdout + p.stderr)
    return p.stdout


def states(program):
    report = run([cetta, "--lang", "tcalc", "--profile", "budget=20", work / program])
    assert "(finished true)" in report
    return [s for s in report.splitlines() if s.startswith("(state ")]


with TemporaryDirectory() as d:
    d = Path(d)
    binary, emitted = d / "probe", d / "result.json"
    run(
        [
            "cc",
            "-std=gnu11",
            "-O1",
            "-Wall",
            "-Wextra",
            "-Werror",
            "-I",
            kernel,
            kernel / "tcalc.c",
            work / "scoped_conversion.c",
            kernel / "compiled/ordinary_flat_cesta_runtime.o",
            "-o",
            binary,
        ]
    )
    print(run([binary, emitted]).strip())
    assert json.loads(emitted.read_text()) == json.loads((work / "conv.json").read_text())
    bad = [
        work / (s + ".json")
        for s in ("wrong-address", "wrong-rewrite", "wrong-common", "escaped-binder")
    ]
    print(
        run(
            ["lake", "env", "lean", "--run", work / "ReplayScoped.lean", emitted, *bad],
            lean_project,
        ).strip()
    )
    print(run(["lake", "env", "lean", work / "KernelFormProbe.lean"], lean_project).strip())

read, take = states("read.tcalc"), states("take.tcalc")
assert read[0] == take[0] and read[-1] == take[-1] and (len(read), len(take)) == (2, 3)
answer = states("explicit-links.tcalc")[-1]
assert answer.count("(answer ") == 4
for tag, rhs in [
    ("port-shared", "a"),
    ("port-split", "a"),
    ("node-shared", "b"),
    ("node-split", "a"),
]:
    assert f"(answer {tag} b {rhs})" in answer
print("Four explicit-link results and the two citation schedules matched.")
