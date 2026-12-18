"""Compare reusable Aczel laws in stock Micromath on identical public questions.

Run with --micromath pointing to the upstream source (tested at ff301a4)
and --output a fresh directory. Pass --cetta to also replay the proofs
through the existing MeTTa presentation. All compilation output is local
to the output directory. The trusted inputs are the selected axiom dump,
the definitions and the question in each .umd. The C prover produces
untrusted proof instructions. Check-solution decides the stated result.

--with-mm0 also runs the Lean relational witness example (build its imports
first and put mm0-c and mm0-rs on PATH). It specializes two different
libraries of proved implications to the same MM0 applications. The third
question tests a consequence available only in the inclusion semantics.
It also derives formation and typing questions for tutorial 013 from the
independent MM0 statement generator. Build arenaMM0 and
Mettapedia.Languages.MM0.LeanLogic.StatementReading in the Lean package first.
--compare-laws runs all combinations of model recipe sharing for both
example declarations and, when requested, for their generated questions. The stock checker replays every proof. With --cetta,
the smallest and largest variants also receive a second replay.
"""

import argparse
import hashlib
import itertools
import json
import os
import re
import runpy
import statistics
import time
from pathlib import Path
import shlex
import subprocess

from check_micromath_native import compile_adapter, decode
from check_micromath_cetta import replay_wire
from repack_micromath import read_proof

MODEL = Path(__file__).resolve().parent / "LeanModel"
QUESTIONS = (
    "aczel-beta", "aczel-eta", "app-rule", "lam-rule",
    "prop-member", "prop-intro", "prop-truth", "proof-irrel", "pi-prop",
    "power-context", "app-context", "lam-context", "pi-context",
    "pImpliesP-formation", "pImpliesP-typing", "pImpliesP-statement", "pImpliesP-reading",
    "thmProof-formation", "thmProof-typing",
)
SWITCHES = {
    "pImpliesP-typing": ("beta", "lam"),
    "thmProof-typing": ("beta", "app", "lam", "member", "intro", "pi", "power", "context"),
}


def build(upstream, work, with_mm0=False):
    """Use the upstream dependency list, leaving its checkout untouched."""
    flags = shlex.split(os.environ.get("CC", "cc")) + ["-O2", "-I.", "-Isat", "-I", str(MODEL)]
    common = ["kernel.c", "snapshot.c"]
    defs = ["theorem-dump.c", "definitions/definition.c", "definitions/auxiliary.c"]
    snapshot = ["proof-stream.c", "proof-file.c"]

    def compile_to(target, files):
        subprocess.run([*flags, *files, "-o", work / target], cwd=upstream, check=True)

    compile_to("check-solution", [*common, *snapshot, "check-solution.c"])
    compile_to("build-axioms", [*common, "axiom-declarations.c", "axioms.c",
                                "theorem-dump.c", "build-axioms.c"])
    questions = [*common, *defs, "definitions/challenge-cli.c", MODEL / "lean-model.c",
                 MODEL / "build-main.c"]
    compile_to("build-challenge", questions)
    compile_to("print-dump", [*common, "theorem-dump.c", "print-context.c",
                             "print-numerals.c", "print-dump.c"])
    # The upstream Makefile alone determines which kernel calls are recorded.
    make = """model-print:
	@echo $(RECORD_FLAGS) $(patsubst build/%.o,%.c,$(sort $(COMMON) $(DEFINITIONS)))
"""
    sources = subprocess.check_output(
        ["make", "-s", "--no-print-directory", "-f", "Makefile", "-f", "-", "model-print"],
        input=make, cwd=upstream, text=True,
    )
    files = [*shlex.split(sources), "prover/sets/theorems.c", *snapshot,
             "prover/core/export.c", "prover/core/record.c", "prover/core/theory-cli.c"]
    prover = list(dict.fromkeys(files))
    compile_to("prove", [*prover, MODEL / "lean-model.c", MODEL / "prove-lean013.c"])
    if with_mm0:
        lean = MODEL.parents[3] / "lean" / "mettapedia"
        source = work / "mm0"
        subprocess.run(["lake", "env", "lean", "--run", "scripts/check_relational_mm0.lean", source],
                       cwd=lean, check=True)
        arena_questions(compile_to, questions, lean, work)
        path_model = MODEL.parent / "path-model.c"
        compile_to("path-question", [*common, *defs, "definitions/challenge-cli.c", path_model])
        compile_to("path-proof", [*prover, "-DPROVE_PATH", "-I", str(source), path_model])


def arena_questions(compile_to, files, lean, work):
    """Use one set of public questions for two independent proof producers."""
    arena = runpy.run_path(str(MODEL.parents[3] / "metta/mm0/lean/check_arena_013.py"))
    origin = arena["INPUT_NDJSON"]
    if hashlib.sha256(origin.read_bytes()).hexdigest() != arena["EXPECTED_SHA256"]:
        raise ValueError("Arena input changed")
    core = (arena["HERE"] / "core.mm0").read_text()
    alpha = (arena["HERE"] / "alpha.mm0").read_text()
    output = work / "arena"
    output.mkdir()
    (output / "core.mm0").write_text(core)
    (output / "base.mm1").write_text(alpha)
    subprocess.run(["mm0-rs", "compile", "-W", "base.mm1", "base.mmb"], cwd=output, check=True)

    def generate(label, mutation=None, expect_error=None):
        folder = output / label
        folder.mkdir()
        source = origin
        if mutation:
            source = folder / "test.ndjson"
            rows = [json.loads(line) for line in origin.read_text().splitlines()]
            by_id = {r["ie"]: r for r in rows if "ie" in r}
            mutation(by_id)
            source.write_text("".join(json.dumps(r) + "\n" for r in rows))
        public, table = folder / "public.mm0", folder / "questions.inc"
        proc = subprocess.run(
            ["lake", "env", "lean", "--run", "scripts/export_micromath_questions.lean",
             source, public, table], cwd=lean, text=True, capture_output=True,
        )
        if expect_error:
            if (proc.returncode == 0 or expect_error not in proc.stderr or
                    public.exists() or table.exists()):
                raise ValueError(f"{label} was not declined as expected: {proc.stdout} {proc.stderr}")
            return None
        if proc.returncode:
            raise ValueError(f"generating {label} failed: {proc.stdout} {proc.stderr}")
        return arena["join_spec"](public.read_text(), core, alpha), table.read_bytes()

    questions = generate("original")
    # Change binder labels without changing their binding sites.
    renamed = generate("renamed", lambda rows: rows[5]["lam"].update(name=2))
    if renamed != questions:
        raise ValueError("binder spelling changed the public questions")
    # pImpliesP now returns the proposition rather than its inhabitant.
    # thmProof cites the resulting value. Its own type did not change.
    wrong = generate("changed", lambda rows: rows[5]["lam"].update(body=2))
    if any(bad == good for bad, good in zip(wrong, questions, strict=True)):
        raise ValueError("changed binder target escaped the public questions")
    generate("cycle", lambda rows: rows[11]["const"].update(name=4), "unsupported question")
    for label in ("original", "changed"):
        compile_to("from-" + label, ["-DMM0_QUESTIONS", "-I", str(output / label), *files])

    producer = lean / ".lake/build/bin/arenaMM0"
    binary = output / "verified" / "out.mmb"
    subprocess.run([producer, "--verify-mmb", output / "base.mmb", origin, binary.parent], check=True)
    subprocess.run([producer, "--replay-claims", binary, origin], check=True)
    subprocess.run(["mm0-c", binary], input=questions[0], text=True, check=True)
    bad = subprocess.run(["mm0-c", binary], input=wrong[0], text=True, capture_output=True)
    if bad.returncode <= 0 or "pImpliesP" not in bad.stderr + bad.stdout:
        raise ValueError(f"changed export did not fail at pImpliesP: {bad.stderr} {bad.stdout}")
    print("Arena public statements matched. Changed proof value and circular citation refused.", flush=True)


def check(checker, challenge, proof, *, expect=True):
    result = subprocess.run([checker, challenge, proof], capture_output=True, text=True)
    desired = (0, "challenge proven") if expect else (1, "invalid solution")
    if (result.returncode, result.stdout.strip()) != desired:
        raise ValueError(f"{challenge.name}, {proof.name}: {result.stdout} {result.stderr}")


def compare(work, challenge, switches, cetta):
    """Measure all subsets against one fixed challenge, without a new proof basis."""
    folder = challenge.parent / (challenge.stem + "-comparison")
    folder.mkdir()
    with (folder / "counts.jsonl").open("x") as stream:
        table = []
        for n in range(len(switches) + 1):
            for subset in itertools.combinations(switches, n):
                variant = "inline-" + "-".join(subset) if subset else "shared"
                row = measure(work, challenge, variant, None, "prove", 0,
                              inline=subset, destination=folder)
                table.append(row)
                print(json.dumps(row, sort_keys=True), file=stream)
    if len({r["challenge_sha256"] for r in table}) != 1:
        raise ValueError(f"the public question changed during {challenge.stem}")
    best = min(table, key=lambda r: (r["instructions"], r["bytes"]))
    light = min(table, key=lambda r: (r["bytes"], r["instructions"]))
    worst = max(table, key=lambda r: (r["instructions"], r["bytes"]))
    print(challenge.parent.relative_to(work), challenge.stem, len(table), "subsets",
          "fewest instructions", best["variant"], best["instructions"],
          "smallest file", light["variant"], light["bytes"],
          "most instructions", worst["variant"], worst["instructions"], flush=True)
    if cetta:
        for variant in sorted({r["variant"] for r in (best, light, worst)}):
            replay(work, challenge, folder / f"{challenge.stem}.{variant}.ump", cetta)


def replay(work, challenge, proof, cetta):
    wire = proof.with_suffix(".wire")
    decode(work / "adapter", challenge, proof, wire)
    verdict, _ = replay_wire(cetta, wire, proof.with_suffix(".replayed"))
    if verdict != "challenge proven":
        raise ValueError(f"CeTTa disagreed on {proof.name}")


def measure(work, challenge, variant, cetta, prover, samples, inline=(), destination=None):
    proof = (destination or challenge.parent) / f"{challenge.stem}.{variant}.ump"
    env = {k: v for k, v in os.environ.items() if not k.startswith("MICROMATH_INLINE_")}
    env.update({"MICROMATH_INLINE_" + key.upper(): "1" for key in inline})
    command = [work / prover, challenge, proof]
    if variant == "no-math":
        command.append("--no-math-recipes")
    with proof.with_suffix(".log").open("xb") as log:
        subprocess.run(command, env=env, stderr=log, check=True)
    check(work / "check-solution", challenge, proof)
    timings = []
    for _ in range(samples):
        start = time.perf_counter_ns()
        check(work / "check-solution", challenge, proof)
        timings.append(time.perf_counter_ns() - start)
    data = proof.read_bytes()
    _, steps = read_proof(data)
    counts = [sum(op == i for op, _ in steps) for i in range(1, 8)]
    stats = proof.with_suffix(".log").read_text()
    exported = re.search(r"^Exported (\d+) of (\d+) kernel steps", stats, re.MULTILINE)
    if not exported or int(exported[1]) != len(steps) or sum(counts) != len(steps):
        raise ValueError(f"{proof.name} has inconsistent instruction counts")
    if counts[0]:
        raise ValueError(f"{proof.name} contains an opaque symbol")
    if cetta:
        replay(work, challenge, proof, cetta)
    return {
        "fragment": challenge.parent.name, "question": challenge.stem, "variant": variant,
        "instructions": len(steps), "recorded": int(exported[2]),
        "opaque": counts[0], "definitions": counts[1],
        **({"samples": samples, "check_process_median_ns": statistics.median(timings)}
           if timings else {}),
        "inferences": sum(counts[2:]), "substitutions": sum(counts[-2:]), "bytes": len(data),
        "challenge_sha256": hashlib.sha256(challenge.read_bytes()).hexdigest(),
        "proof_sha256": hashlib.sha256(data).hexdigest(),
    }


def suite(work, fragment, cetta, with_mm0, samples, compare_laws=False):
    folder = work / fragment
    folder.mkdir()
    axioms = folder / "base.umd"
    option = [] if fragment == "default" else ["--fragment", fragment]
    subprocess.run([work / "build-axioms", *option, axioms], check=True)
    comparison = ("inclusion", "regions", "diagonal") if with_mm0 else ()
    for question in QUESTIONS + comparison:
        challenge = folder / (question + ".umd")
        builder, prover = (("path-question", "path-proof") if question in comparison else
                           ("build-challenge", "prove"))
        subprocess.run([work / builder, question, axioms, challenge], check=True)
        with challenge.with_suffix(".txt").open("xb") as text:
            subprocess.run([work / "print-dump", "--math", challenge], stdout=text, check=True)
        yield measure(work, challenge, "shared", cetta, prover, samples)
        if question in SWITCHES:
            for law in ("beta", "lam"):
                yield measure(work, challenge, "inline-" + law, cetta, prover, samples, inline=(law,))
            yield measure(work, challenge, "no-math", cetta, prover, samples)
            if compare_laws:
                compare(work, challenge, SWITCHES[question], cetta)
    # A true statement is insufficient if the proof belongs to another question.
    check(work / "check-solution", folder / "aczel-beta.umd", folder / "app-rule.shared.ump", expect=False)
    wrong = folder / "pi-unlifted.umd"
    subprocess.run([work / "build-challenge", "pi-unlifted", axioms, wrong], check=True)
    check(work / "check-solution", wrong, folder / "pi-context.shared.ump", expect=False)
    if with_mm0:
        generated = folder / "generated"
        generated.mkdir()
        for decl in ("pImpliesP", "thmProof"):
            for part in ("formation", "typing"):
                question = f"{decl}-{part}"
                challenge = generated / f"{question}.umd"
                subprocess.run([work / "from-original", question, axioms, challenge], check=True)
                with challenge.with_suffix(".txt").open("xb") as text:
                    subprocess.run([work / "print-dump", "--math", challenge], stdout=text, check=True)
                row = measure(work, challenge, "from-mm0", cetta, "prove", samples)
                yield dict(row, fragment=fragment)
                if compare_laws and question in SWITCHES:
                    compare(work, challenge, SWITCHES[question], cetta)
                wrong = generated / f"{question}.changed.umd"
                subprocess.run([work / "from-changed", question, axioms, wrong], check=True)
                if part == "formation" and challenge.read_bytes() != wrong.read_bytes():
                    raise ValueError(f"irrelevant proof changed the type of {decl}")
                check(work / "check-solution", wrong, generated / f"{question}.from-mm0.ump",
                      expect=part == "formation")
        for question, other in (("regions", "inclusion"), ("inclusion", "regions")):
            check(work / "check-solution", folder / f"{question}.umd",
                  folder / f"{other}.shared.ump", expect=False)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--micromath", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cetta", type=Path)
    parser.add_argument("--with-mm0", action="store_true")
    parser.add_argument("--compare-laws", action="store_true")
    parser.add_argument("--time-check", type=int, default=0, metavar="N",
                        help="report median wall time over N fresh checker processes after validation")
    args = parser.parse_args()
    if args.time_check < 0:
        parser.error("--time-check must be nonnegative")
    upstream = args.micromath.resolve()
    work = args.output.resolve()
    work.mkdir(parents=True)
    build(upstream, work, args.with_mm0)
    if args.cetta:
        compile_adapter(upstream, work / "adapter")
    with (work / "counts.jsonl").open("x") as results:
        for fragment in ("default", "finitary"):
            for record in suite(work, fragment, args.cetta, args.with_mm0, args.time_check, args.compare_laws):
                print(json.dumps(record, sort_keys=True), file=results, flush=True)
                print(record["fragment"], record["question"], record["variant"],
                      record["instructions"], record["bytes"], flush=True)


if __name__ == "__main__":
    main()
