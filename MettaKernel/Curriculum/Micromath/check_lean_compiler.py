"""Compile Lean declarations to Micromath proofs and check them.

For each Lean export (lean4export NDJSON):

1. CeTTa's higher-order evaluator checks the export and writes a packet of proof
   steps for each declaration, which the evidence reader checks; the same run
   writes the MMB receipt (tools/lean_evidence.py --mmb). Pass
   --evidence DIR to reuse recorded packets instead.
2. The public questions come from the export alone
   (scripts/lean_micromath.lean questions): NAME-typing says the value belongs
   to the type, NAME-formation that a theorem's type belongs to Prop.
3. For each axiom profile and question: build the question dump, prove the law
   library on it once (LeanModel/prove-lean-laws.c), compile the checked
   graphs with one law instance per inference (scripts/lean_micromath.lean
   compile), and check the proof with stock check-solution. With --cetta the
   proof is also replayed by the CeTTa consumer of check_micromath_cetta.py.

Optionally pass --compact-with SCHEDULE COMPOSE and --cetta to try the
Four Colour producers on each checked answer. Build schedule.cpp and
compose.cpp from tools/fourcolor/micromath/full on goertzel/proofs in
godelclaw/MeTTapedia (tested at fbcf6950d2). The original .umd and .ump
stay in place. A smaller .compact.ump must pass both checkers on the
original question and give the same final equation. See the compact
field in counts.jsonl for each outcome.

Exports given after --no-proof must yield no proof: the evaluator refuses
them, or the question catalog or the compiler declines each of their
questions. When the evaluator refuses an export, the compiler still runs on
evidence without proof graphs, so that its own verdict is recorded.

--mutations runs controls on the typing question of each export's last
declaration: a renamed binder gives identical questions and proofs; a changed
value changes the question, the compiler declines the old evidence, and the
old proof fails the new question. Each controlled proof is also refused, by
stock Micromath and by CeTTa, against the question of another export with a
different statement. An export with levels also gets level controls: a guard
one level weaker, a forged level in a declared type and swapped levels in a
use of a constant each give a question that the compiler declines and that
the genuine proof does not solve.

An unsupported question is recorded as declined. A missing input, failed
tool or failed mutation control makes the command fail. A compact answer
must also fail the changed question in both checkers.

Classification: executable gate. It runs the untrusted producers (CeTTa's
evaluator, the Lean compiler, the C law prover) and accepts a question only on
the verdict of stock check-solution, replayed again in CeTTa. Acceptance by
stock Micromath on each run establishes that each emitted proof is valid. It
does NOT establish that the compiler is correct; that needs a theorem about
the compiler.

Run with --micromath pointing to the upstream source (tested at d871177),
--output a fresh directory, mm0-rs and mm0-c on PATH, and leanEvidence built
in the Lean package. The gate builds the executable leanMicromath, the native
compilation of scripts/lean_micromath.lean, once at the start.
"""

import argparse
import hashlib
import json
import os
import shlex
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
MODEL = HERE / "LeanModel"
LEAN = HERE.parents[2] / "lean" / "mettapedia"
EXE = LEAN / ".lake" / "build" / "bin" / "leanMicromath"   # scripts/lean_micromath.lean, compiled
PROFILES = ("default", "finitary")

sys.path.insert(0, str(HERE))
from check_micromath_native import compile_adapter, decode  # noqa: E402
from check_micromath_cetta import RefusedSolution, replay_wire  # noqa: E402
from repack_micromath import read_proof, schedule_input  # noqa: E402


def run(cmd, **kw):
    return subprocess.run([str(c) for c in cmd], check=True, **kw)


def prover_sources(upstream):
    """The upstream Makefile alone decides which prover files are compiled."""
    make = "model-print:\n\t@echo $(RECORD_FLAGS) $(patsubst build/%.o,%.c,$(sort $(COMMON) $(DEFINITIONS)))\n"
    sources = subprocess.check_output(
        ["make", "-s", "--no-print-directory", "-f", "Makefile", "-f", "-", "model-print"],
        input=make, cwd=upstream, text=True)
    files = [*shlex.split(sources), "prover/sets/theorems.c", "proof-stream.c", "proof-file.c",
             "prover/core/export.c", "prover/core/record.c", "prover/core/theory-cli.c"]
    return list(dict.fromkeys(files))


def build_tools(upstream, work):
    cc = shlex.split(os.environ.get("CC", "cc")) + ["-O2", "-I.", "-Isat", "-I", str(MODEL)]
    common = ["kernel.c", "snapshot.c"]

    def compile_to(target, files, *flags):
        run([*cc, *flags, *files, "-o", work / target], cwd=upstream)

    compile_to("check-solution", [*common, "proof-stream.c", "proof-file.c", "check-solution.c"])
    compile_to("build-axioms", [*common, "axiom-declarations.c", "axioms.c", "theorem-dump.c", "build-axioms.c"])
    compile_to("print-dump", [*common, "theorem-dump.c", "print-context.c", "print-numerals.c", "print-dump.c"])
    model = [MODEL / "lean-model.c", MODEL / "lean-universes.c", MODEL / "lean-menagerie.c", MODEL / "lean-levels.c"]
    compile_to("prove-laws", [*prover_sources(upstream), *model, MODEL / "lean-laws.c", MODEL / "prove-lean-laws.c"])
    defs = [*common, "theorem-dump.c", "definitions/definition.c", "definitions/auxiliary.c",
            "definitions/set-theory.c", "definitions/functions.c", "definitions/pairs.c",
            "definitions/challenge-cli.c", *model, MODEL / "build-main.c"]
    return lambda target, include: compile_to(target, defs, "-DMM0_QUESTIONS", "-I", include)


def diagnostic(proc, labels):
    """Require the producer's verdict as well as the corresponding exit status."""
    messages = [s for s in proc.stderr.splitlines() if s.startswith(("DECLINE:", "REJECT:"))]
    if proc.returncode in labels and len(messages) == 1:
        tag, _, reason = messages[0].partition(":")
        if tag == labels[proc.returncode] and reason.strip():
            return messages[0]
    raise RuntimeError(f"{Path(proc.args[0]).name} exited {proc.returncode} without a matching verdict: "
                       f"{last_line(proc.stderr)}")


def lean(*args):
    """The compile script, as the native executable built at the start."""
    proc = subprocess.run([str(EXE), *map(str, args)], cwd=LEAN, capture_output=True, text=True)
    if proc.returncode:
        diagnostic(proc, {1: "DECLINE"})
    return proc.returncode, proc.stdout, proc.stderr


def last_line(*texts):
    """The last line of the first nonempty text: a step's own message."""
    for text in texts:
        if text and text.strip():
            return text.strip().splitlines()[-1]
    return "no message"


def names_of(export):
    """The declarations of an export in order: name components and number of universe parameters. The four
    records of the quotient are one declaration, with the name of the first."""
    names, decls = {0: []}, []
    for line in export.read_bytes().splitlines():
        if not line.strip():
            continue
        record = json.loads(line)
        if "in" in record:
            part = record["str"] if "str" in record else record["num"]
            names[record["in"]] = names[part["pre"]] + [part["str"] if "str" in part else part["i"]]
        for kind in ("def", "thm", "axiom", "opaque", "quot"):
            if kind in record and (kind != "quot" or record["quot"]["kind"] == "type"):
                decls.append((names[record[kind]["name"]], len(record[kind]["levelParams"])))
        if "inductive" in record:
            head = record["inductive"]["types"][0]
            decls.append((names[head["name"]], len(head["levelParams"])))
    return decls


def no_graphs(export, out):
    """Evidence without proof graphs, so that the compiler alone answers an export the evaluator refused."""
    out.mkdir()
    with (out / "applications.ndjson").open("w") as evidence:
        for name, levels in names_of(export):
            print(json.dumps([name, levels, [], []], separators=(",", ":")), file=evidence)
    return out / "applications.ndjson"


def evidence_for(export, folder, cetta):
    """CeTTa evaluates the export and writes its checked graphs and MMB receipt.
    Returns the evaluator's refusal (None when it accepts), the graphs and the receipt size."""
    out = folder / "evidence"
    tool = Path(cetta).resolve().parent / "tools" / "lean_evidence.py"
    proc = subprocess.run([sys.executable, str(tool), str(Path(cetta).resolve()), str(LEAN.parents[1]), str(export),
                           "--mmb", str(out)],
                          cwd=tool.parents[1], stdout=subprocess.DEVNULL, stderr=subprocess.PIPE, text=True)
    if proc.returncode:
        verdict = diagnostic(proc, {1: "REJECT", 2: "DECLINE"})
        try:
            graphs = no_graphs(export, folder / "no-graphs")
        except (ValueError, KeyError, IndexError, TypeError):
            graphs = None
        return verdict, graphs, None
    return None, out / "applications.ndjson", (out / "proof.mmb").stat().st_size


def questions_of(include):
    return [line.split('"')[1] for line in include.read_text().splitlines() if line.startswith('  {"')]


def counts(proof):
    data = proof.read_bytes()
    _, steps = read_proof(data)
    return len(steps), len(data)


def check(work, challenge, proof, expect=True):
    r = subprocess.run([work / "check-solution", challenge, proof], capture_output=True, text=True)
    ok = (r.returncode, r.stdout.strip()) == ((0, "challenge proven") if expect else (1, "invalid solution"))
    if not ok:
        raise ValueError(f"{proof.name} against {challenge.name}: {r.stdout} {r.stderr}")


def cetta_replay(work, challenge, proof, cetta):
    wire = proof.with_suffix(".wire")
    decode(work / "adapter", challenge, proof, wire)
    verdict, root = replay_wire(cetta, wire, proof.with_suffix(".cetta"))
    if verdict != "challenge proven":
        raise ValueError(f"CeTTa disagreed on {proof.name}: {verdict}")
    return root


def compact_answer(work, question, proof, cetta, root, tools):
    """Try untrusted proof transformations after the original passed both checkers."""
    snapshot, source = question.read_bytes(), proof.read_bytes()
    stream = schedule_input(snapshot, source)
    if stream is None:
        return {"status": "unsupported"}
    schedule, compose = tools
    with tempfile.TemporaryDirectory(dir=work) as directory:
        folder = Path(directory)
        # Give the producers their own copy. Only the original question
        # supplies assumptions and the requested conclusion to the checkers.
        local = folder / "question.umd"
        local.write_bytes(snapshot)
        candidate = folder / "candidate.ump"
        if stream != source:
            candidate.write_bytes(stream)
            check(work, question, candidate)
        for program, options in ((schedule, ("65536", "0")), (compose, ("20", "--commute"))):
            proc = subprocess.run([program, local, *options], input=stream, capture_output=True, cwd=folder)
            if proc.returncode:
                reason = last_line(proc.stderr.decode(errors="replace"))
                raise RuntimeError(f"{program.name} exited {proc.returncode}: {reason}")
            stream = proc.stdout
            if local.read_bytes() != snapshot:
                raise ValueError("the proof producer changed the question")
            candidate.write_bytes(stream)
            check(work, question, candidate)
        if cetta_replay(work, question, candidate, cetta) != root:
            raise ValueError("compaction changed the final equation")
        if question.read_bytes() != snapshot or proof.read_bytes() != source:
            raise ValueError("the original proof or question changed during compaction")
        if len(stream) >= len(source):
            return {"status": "unchanged"}
        instructions, size = counts(candidate)
        output = proof.with_suffix(".compact.ump")
        with output.open("xb") as f:
            f.write(stream)
        return {"status": "checked", "file": output.name, "instructions": instructions,
                "bytes": size, "root": root, "sha256": hashlib.sha256(stream).hexdigest()}


def compile_export(work, build_question, export, evidence, cetta, laws, compact_with=None):
    if not export.is_file():
        raise FileNotFoundError(f"Missing export: {export}")
    folder = work / export.stem
    folder.mkdir()
    if evidence is None:
        refusal, graphs, mmb = evidence_for(export, folder, cetta)
        if refusal is not None:
            yield {"export": export.stem, "evaluator": refusal}
            if graphs is None:
                yield {"export": export.stem, "declined": "the export cannot be read"}
                return
    else:
        graphs, mmb = evidence / export.stem / "applications.ndjson", None
    # A missing input cannot count as a successful negative control, even
    # when the question catalogue would decline this export before compilation.
    if not graphs.is_file():
        raise FileNotFoundError(f"Missing evidence for {export.stem}: {graphs}")
    include = folder / "questions"
    include.mkdir()
    code, out, err = lean("questions", export, include / "questions.inc")
    if code:
        yield {"export": export.stem, "declined": err.strip()}
        return
    # a question whose bound falls back to the collected levels may have a guard wider than its proof needs
    yield {"export": export.stem, "bound_fallbacks": [line.split(": ", 1)[1] for line in out.splitlines()
                                                      if line.startswith("bound fallback: ")]}
    build_question(f"build-question-{export.stem}", include)
    for profile in PROFILES:
        base = work / f"{profile}.umd"
        for q in questions_of(include / "questions.inc"):
            # Question names may contain dots (BoolProp.a-typing): append, never replace, suffixes.
            stem = f"{profile}-{q}"
            question, library, proof = (folder / f"{stem}.umd", folder / f"{stem}.laws.ump", folder / f"{stem}.ump")
            row = {"export": export.stem, "question": q, "profile": profile}
            built = subprocess.run([work / f"build-question-{export.stem}", q, base, question],
                                   capture_output=True, text=True)
            if built.returncode:
                # A sort above Prop needs the universe axioms, which the finitary profile lacks.
                if not (profile == "finitary" and built.returncode == 1
                        and built.stderr.strip().startswith("Definition: missing foundation symbol universe.")):
                    raise RuntimeError(f"Could not build {stem}: {last_line(built.stderr)}")
                yield dict(row, declined=built.stderr.strip())
                continue
            run([work / "prove-laws", question, library, *laws], stderr=subprocess.DEVNULL)
            start = time.perf_counter()
            code, out, err = lean("compile", export, graphs, question, library, q, proof)
            seconds = time.perf_counter() - start
            if code:
                yield dict(row, declined=err.strip())
                continue
            check(work, question, proof)
            if cetta:
                root = cetta_replay(work, question, proof, cetta)
                if compact_with:
                    row["compact"] = compact_answer(work, question, proof, cetta, root, compact_with)
            instructions, size = counts(proof)
            line = out.strip().splitlines()[-1]
            yield dict(row, instructions=instructions, bytes=size, mmb_bytes=mmb, compile_seconds=round(seconds, 2),
                       compiler=line, cetta=bool(cetta),
                       sha256=hashlib.sha256(proof.read_bytes()).hexdigest())


def binder_renamed(rows):
    """Rename the first binder to another existing name. False if there is no binder."""
    names = [r["in"] for r in rows if "in" in r]
    for r in rows:
        for key in ("lam", "forallE"):
            if "ie" in r and key in r:
                other = next((n for n in names if n != r[key]["name"]), None)
                if other is None:
                    return False
                r[key]["name"] = other
                return True
    return False


def value_changed(rows):
    """The last declaration's value becomes its type: another public question."""
    for r in reversed(rows):
        for key in ("def", "thm"):
            if key in r and "value" in r[key] and r[key]["value"] != r[key]["type"]:
                r[key]["value"] = r[key]["type"]
                return True
    return False


def require_cetta_refusal(work, challenge, proof, cetta, tag):
    """Crossed proofs are valid encodings. They must reach the consumer."""
    wire = proof.with_name(f"{tag}.wire")
    decode(work / "adapter", challenge, proof, wire)
    try:
        verdict, _ = replay_wire(cetta, wire, proof.with_name(f"{tag}.cetta"))
    except RefusedSolution as e:
        return f"refused ({e})"
    raise ValueError(f"{proof.name} against {challenge.name}: expected a CeTTa refusal, got {verdict}")


def controls(work, build_question, export, graphs, laws, cetta=None):
    """Mutation controls on the typing question of an export's last declaration.

    Binder names are not semantics: a renamed binder gives identical questions
    and proofs. Values are: a changed value changes the question, the compiler
    declines the old evidence, and the old proof fails the new question."""
    folder = work / "controls" / export.stem
    folder.mkdir(parents=True)
    rows = [json.loads(line) for line in export.read_text().splitlines()]
    base = work / "default.umd"
    results = {}
    for label, change in (("original", None), ("renamed", binder_renamed), ("changed", value_changed)):
        source = export
        if change is not None:
            mutated = json.loads(json.dumps(rows))
            if not change(mutated):
                results[label] = None
                continue
            source = folder / f"{label}.ndjson"
            source.write_text("".join(json.dumps(r) + "\n" for r in mutated))
        include = folder / label
        include.mkdir()
        code, _, err = lean("questions", source, include / "questions.inc")
        if code:
            raise ValueError(f"{export.stem} {label}: {err}")
        build_question(f"build-question-{export.stem}-{label}", include)
        typing = [q for q in questions_of(include / "questions.inc") if q.endswith("-typing")]
        q = typing[-1] if label != "changed" else results["original"]["question"]
        question, library, proof = folder / f"{label}.umd", folder / f"{label}.laws.ump", folder / f"{label}.ump"
        run([work / f"build-question-{export.stem}-{label}", q, base, question])
        run([work / "prove-laws", question, library, *laws], stderr=subprocess.DEVNULL)
        code, _, err = lean("compile", source, graphs, question, library, q, proof)
        results[label] = {"question": q, "include": include / "questions.inc", "dump": question,
                          "proof": proof, "code": code, "err": err}
    original, renamed, changed = results["original"], results["renamed"], results["changed"]
    if original["code"]:
        raise ValueError(f"{export.stem}: the original question does not compile: {original['err']}")
    row = {"question": original["question"]}
    if renamed is None:
        row["renamed"] = "no binder to rename"
    else:
        if original["include"].read_bytes() != renamed["include"].read_bytes():
            raise ValueError(f"{export.stem}: a renamed binder changed the questions")
        if original["proof"].read_bytes() != renamed["proof"].read_bytes():
            raise ValueError(f"{export.stem}: a renamed binder changed the proof")
        row["renamed"] = "identical questions and proof"
    if changed is None:
        # a block without a declaration after it: the block controls cover it
        row["changed_value"] = "no value to change"
        return row, original
    if original["include"].read_bytes() == changed["include"].read_bytes():
        raise ValueError(f"{export.stem}: a changed value left the questions unchanged")
    if changed["code"] == 0 or changed["proof"].exists():
        raise ValueError(f"{export.stem}: the compiler accepted evidence for another value")
    check(work, changed["dump"], original["proof"], expect=False)
    if cetta:
        row["cetta_against_changed_question"] = require_cetta_refusal(
            work, changed["dump"], original["proof"], cetta, "changed-original")
    compact = work / export.stem / f"default-{original['question']}.compact.ump"
    if compact.is_file():
        check(work, changed["dump"], compact, expect=False)
        row["compact_against_changed_question"] = require_cetta_refusal(
            work, changed["dump"], compact, cetta, "changed-compact")
    row["changed_value"] = last_line(changed["err"])
    row["old_proof_against_changed_question"] = "invalid solution"
    return row, original


def expressions(rows):
    return {r["ie"]: r for r in rows if "ie" in r}


def names(rows):
    """Lean names by index, as the export spells them."""
    table = {0: ""}
    for r in rows:
        if "in" in r:
            prefix = table.get(r["str"]["pre"] if "str" in r else r["num"]["pre"], "")
            part = r["str"]["str"] if "str" in r else str(r["num"]["i"])
            table[r["in"]] = f"{prefix}.{part}" if prefix else part
    return table


def forge_rule(rows):
    """The first computation rule's right side returns the motive instead of the
    minor premise: an ill-typed right side, so the rule's question is false.
    Returns the rule's question, or None when no recursor has a computation rule
    (a type without constructors)."""
    exprs, at = expressions(rows), next(i for i, r in enumerate(rows) if "inductive" in r)
    rec = next((r for r in rows[at]["inductive"]["recs"] if r["rules"]), None)
    if rec is None:
        return None
    rule = rec["rules"][0]
    binders = rec["numParams"] + rec["numMotives"] + rec["numMinors"] + rule["nfields"]
    chain, e = [], rule["rhs"]
    for _ in range(binders):
        chain.append(exprs[e]["lam"])
        e = exprs[e]["lam"]["body"]
    fresh = max(exprs) + 1
    new = [{"bvar": binders - 1, "ie": fresh}]
    for lam in reversed(chain):
        new.append({"ie": fresh + len(new), "lam": dict(lam, body=new[-1]["ie"])})
    rows[at:at] = new
    rule["rhs"] = new[-1]["ie"]
    table = names(rows)
    return f'{table[rec["name"]]}-iota-{table[rule["ctor"]]}'


def forge_recursor(rows):
    """The recursor's conclusion `motive t` becomes `t` itself, a proof and not a
    type: the recursor's typing question is false. Returns that question."""
    exprs, at = expressions(rows), next(i for i, r in enumerate(rows) if "inductive" in r)
    rec = rows[at]["inductive"]["recs"][0]
    e, chain = rec["type"], []
    for _ in range(rec["numParams"] + rec["numMotives"] + rec["numMinors"] + rec["numIndices"] + 1):
        chain.append(exprs[e]["forallE"])
        e = exprs[e]["forallE"]["body"]
    fresh = max(exprs) + 1
    new = [{"bvar": 0, "ie": fresh}]
    for pi in reversed(chain):
        new.append({"forallE": dict(pi, body=new[-1]["ie"]), "ie": fresh + len(new)})
    rows[at:at] = new
    rec["type"] = new[-1]["ie"]
    return f'{names(rows)[rec["name"]]}-typing'


def block_controls(work, build_question, export, graphs, laws):
    """Controls on the questions of an inductive block, in the default profile.

    A renamed binder inside the block gives identical questions and proofs, for
    every question of the block. A forged computation rule and a forged
    recursor type turn their questions into false ones: the compiler declines
    the forged block, and the genuine proof is an invalid solution of the
    forged question."""
    rows = [json.loads(line) for line in export.read_text().splitlines()]
    if not any("inductive" in r for r in rows):
        return None
    original = work / export.stem
    include = original / "questions" / "questions.inc"
    table = names(rows)
    block = []
    for r in rows:
        if "inductive" in r:
            ind = r["inductive"]
            block += [f'{table[t["name"]]}-typing' for t in ind["types"]]
            block += [f'{table[c["name"]]}-typing' for c in ind["ctors"]]
            for rec in ind["recs"]:
                block.append(f'{table[rec["name"]]}-typing')
                block += [f'{table[rec["name"]]}-iota-{table[rule["ctor"]]}' for rule in rec["rules"]]
    proof = {q: original / f"default-{q}.ump" for q in block}
    folder = work / "block-controls" / export.stem
    folder.mkdir(parents=True)
    base = work / "default.umd"

    def prepare(label, mutated):
        source = folder / f"{label}.ndjson"
        source.write_text("".join(json.dumps(r) + "\n" for r in mutated))
        inc = folder / label
        inc.mkdir()
        code, _, err = lean("questions", source, inc / "questions.inc")
        if code:
            raise ValueError(f"{export.stem} {label}: {err}")
        build_question(f"build-question-{export.stem}-block-{label}", inc)
        return source, inc / "questions.inc"

    def attempt(label, source, q):
        question, library, out = (folder / f"{label}-{q}.umd", folder / f"{label}-{q}.laws.ump",
                                  folder / f"{label}-{q}.ump")
        run([work / f"build-question-{export.stem}-block-{label}", q, base, question])
        run([work / "prove-laws", question, library, *laws], stderr=subprocess.DEVNULL)
        code, _, err = lean("compile", source, graphs, question, library, q, out)
        return question, out, code, err

    row = {"block_questions": len(block)}
    renamed = json.loads(json.dumps(rows))
    at = next(i for i, r in enumerate(renamed) if "inductive" in r)
    if binder_renamed(renamed[:at]):
        source, inc = prepare("renamed", renamed)
        if inc.read_bytes() != include.read_bytes():
            raise ValueError(f"{export.stem}: a renamed binder in the block changed the questions")
        for q in block:
            _, out, code, err = attempt("renamed", source, q)
            if code or out.read_bytes() != proof[q].read_bytes():
                raise ValueError(f"{export.stem}: a renamed binder changed the proof of {q}: {err}")
        row["renamed"] = "identical questions and proofs"
    else:
        row["renamed"] = "no binder to rename"
    for label, forge in (("rule", forge_rule), ("recursor", forge_recursor)):
        mutated = json.loads(json.dumps(rows))
        q = forge(mutated)
        if q is None:
            row[f"forged_{label}"] = f"not applicable: no {label} to forge"
            continue
        source, inc = prepare(label, mutated)
        if inc.read_bytes() == include.read_bytes():
            raise ValueError(f"{export.stem}: a forged {label} left the questions unchanged")
        question, out, code, err = attempt(label, source, q)
        if code == 0 or out.exists():
            raise ValueError(f"{export.stem}: the compiler accepted a forged {label}")
        check(work, question, proof[q], expect=False)
        row[f"forged_{label}"] = {"question": q, "compiler": last_line(err),
                                 "genuine_proof_against_forged_question": "invalid solution"}
    return row


def levels_of(rows):
    """Lean levels by index, as nested tuples."""
    table = {0: ("zero",)}
    for r in rows:
        if "il" in r:
            if "succ" in r:
                table[r["il"]] = ("succ", table[r["succ"]])
            elif "max" in r:
                table[r["il"]] = ("max", table[r["max"][0]], table[r["max"][1]])
            elif "imax" in r:
                table[r["il"]] = ("imax", table[r["imax"][0]], table[r["imax"][1]])
            elif "param" in r:
                table[r["il"]] = ("param", r["param"])
    return table


def children(r):
    for key, fields in (("app", ("fn", "arg")), ("lam", ("type", "body")), ("forallE", ("type", "body")),
                        ("letE", ("type", "value", "body"))):
        if key in r:
            return [r[key][f] for f in fields]
    if "proj" in r:
        return [r["proj"]["struct"]]
    return []


def reaches(exprs, root, target):
    seen, todo = set(), [root]
    while todo:
        e = todo.pop()
        if e == target:
            return True
        if e in seen or e not in exprs:
            continue
        seen.add(e)
        todo.extend(children(exprs[e]))
    return False


def last_value(rows):
    """The index and record of the last definition or theorem with a value."""
    for i in range(len(rows) - 1, -1, -1):
        for key in ("def", "thm"):
            if key in rows[i] and "value" in rows[i][key]:
                return i, rows[i][key]
    return None, None


def forge_type_level(rows):
    """The last declaration's type, a sort, moves one level up: a forged
    declared type. Returns the declaration's name index, or None."""
    _, decl = last_value(rows)
    exprs = expressions(rows)
    if decl is None or "sort" not in exprs[decl["type"]]:
        return None
    level, expr = max(r["il"] for r in rows if "il" in r) + 1, max(exprs) + 1
    at = next(i for i, r in enumerate(rows) if r is exprs[decl["type"]])
    rows[at + 1:at + 1] = [{"il": level, "succ": exprs[decl["type"]]["sort"]}, {"ie": expr, "sort": level}]
    decl["type"] = expr
    return decl["name"]


def swap_levels(rows):
    """The last use of a constant at two different levels swaps them. Returns
    the name index of the first declaration whose value or type uses it, or None."""
    exprs, levels = expressions(rows), levels_of(rows)
    for r in reversed(rows):
        if "const" in r and len(r["const"]["us"]) >= 2:
            us = r["const"]["us"]
            if levels[us[0]] != levels[us[1]]:
                us[0], us[1] = us[1], us[0]
                for d in rows:
                    for key in ("def", "thm"):
                        if key in d and "value" in d[key] and any(reaches(exprs, d[key][part], r["ie"])
                                                                   for part in ("value", "type")):
                            return d[key]["name"]
                return None
    return None


def level_controls(work, build_question, export, graphs, laws):
    """Controls on the level guards and the levels of an export, in the default profile.

    A guard one level weaker (`--weak-guard`), for every value: the bound of
    its chain one lower gives another question, which the compiler declines, and
    the genuine proof is an invalid solution of it; not applicable when the
    bound has no level below it or a lower one gives the same questions (no
    chain left to weaken). A forged level in a declared
    type, and swapped levels in a use of a constant, change the question: the
    compiler declines the old evidence and the genuine proof is an invalid
    solution of the new question. None when the export has no levels."""
    rows = [json.loads(line) for line in export.read_text().splitlines()]
    if not any("il" in r for r in rows):
        return None
    table = names(rows)
    folder = work / "level-controls" / export.stem
    folder.mkdir(parents=True)
    base = work / "default.umd"
    include = work / export.stem / "questions" / "questions.inc"
    row = {}

    def attempt(label, source, q, weak=()):
        inc = folder / label
        inc.mkdir()
        code, out, err = lean("questions", *weak, source, inc / "questions.inc")
        if code:
            why = last_line(err, out)
            if weak and why.endswith("the bound is not a successor"):
                return None, why
            raise ValueError(f"{export.stem} {label}: the questions step failed: {why}")
        if inc.joinpath("questions.inc").read_bytes() == include.read_bytes():
            return None, "the same questions"
        build_question(f"build-question-{export.stem}-level-{label}", inc)
        question, library, out = folder / f"{label}.umd", folder / f"{label}.laws.ump", folder / f"{label}.ump"
        run([work / f"build-question-{export.stem}-level-{label}", q, base, question])
        run([work / "prove-laws", question, library, *laws], stderr=subprocess.DEVNULL)
        code, _, err = lean("compile", *weak, source, graphs, question, library, q, out)
        if code == 0 or out.exists():
            raise ValueError(f"{export.stem}: the compiler proved the {label} question {q}")
        genuine = work / export.stem / f"default-{q}.ump"
        if not genuine.exists():
            raise ValueError(f"{export.stem}: no genuine proof of {q} to try against the {label} question")
        check(work, question, genuine, expect=False)
        return {"question": q, "compiler": last_line(err),
                "genuine_proof_against_it": "invalid solution"}, None

    weak = {}
    for r in rows:
        for key in ("def", "thm"):
            if key in r and "value" in r[key]:
                name = table[r[key]["name"]]
                result, why = attempt(f"weak-{name}", export, f"{name}-typing", ("--weak-guard", name))
                weak[f"{name}-typing"] = result if result is not None else {"not_applicable": why}
    row["weak_guards"] = weak
    for label, forge in (("forged_type_level", forge_type_level), ("swapped_levels", swap_levels)):
        mutated = json.loads(json.dumps(rows))
        at = forge(mutated)
        if at is None:
            row[label] = "not applicable"
            continue
        source = folder / f"{label}.ndjson"
        source.write_text("".join(json.dumps(r) + "\n" for r in mutated))
        result, why = attempt(label, source, f"{names(mutated)[at]}-typing")
        if result is None:
            raise ValueError(f"{export.stem}: the {label} export gave no new question: {why}")
        row[label] = result
    return row


def cross_refusals(work, cetta, compiled):
    """Each proof against the next question with another statement: stock and CeTTa refuse."""
    rows = []
    for i, (stem, own) in enumerate(compiled):
        for j in range(1, len(compiled)):
            other_stem, other = compiled[(i + j) % len(compiled)]
            r = subprocess.run([work / "check-solution", other["dump"], own["proof"]], capture_output=True, text=True)
            if (r.returncode, r.stdout.strip()) == (0, "challenge proven"):
                continue          # the same statement under another name
            if (r.returncode, r.stdout.strip()) != (1, "invalid solution"):
                raise ValueError(f"{stem} against {other_stem}: {r.stdout} {r.stderr}")
            row = {"proof": f"{stem}:{own['question']}", "question": f"{other_stem}:{other['question']}",
                   "stock": "invalid solution"}
            if cetta:
                row["cetta"] = require_cetta_refusal(work, other["dump"], own["proof"], cetta,
                                                     f"cross-{other_stem}")
            rows.append(row)
            break
    return rows


def main():
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--micromath", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--cetta", type=Path, help="CeTTa executable: evaluator for evidence and proof consumer")
    parser.add_argument("--evidence", type=Path, help="recorded graphs: DIR/STEM/applications.ndjson")
    parser.add_argument("--compact-with", type=Path, nargs=2, metavar=("SCHEDULE", "COMPOSE"),
                        help="also check and save smaller answers produced by these two executables")
    parser.add_argument("--mutations", action="store_true")
    parser.add_argument("--no-proof", type=Path, nargs="+", default=[], metavar="EXPORT",
                        help="exports that must yield no proof")
    parser.add_argument("exports", type=Path, nargs="*")
    args = parser.parse_args()
    if args.cetta is None and args.evidence is None:
        parser.error("give --cetta to produce evidence, or --evidence")
    if args.compact_with:
        if not args.cetta:
            parser.error("--compact-with requires --cetta for independent replay")
        args.compact_with = tuple(p.resolve(strict=True) for p in args.compact_with)
    if not args.exports and not args.no_proof:
        parser.error("give exports to compile, or exports that must yield no proof")
    upstream, work = args.micromath.resolve(), args.output.resolve()
    work.mkdir(parents=True)
    run(["lake", "build", "leanMicromath"], cwd=LEAN, stdout=subprocess.DEVNULL)
    build_question = build_tools(upstream, work)
    if args.cetta:
        compile_adapter(upstream, work / "adapter")
    for profile in PROFILES:
        run([work / "build-axioms", *([] if profile == "default" else ["--fragment", profile]), work / f"{profile}.umd"])
    laws = subprocess.check_output([work / "prove-laws", "--list"], text=True).split("\n")
    laws = [line.split()[0] for line in laws if line.strip()]
    proven_outside = []
    failed_controls = []
    with (work / "counts.jsonl").open("x") as results:
        for export in args.exports:
            for row in compile_export(work, build_question, export.resolve(), args.evidence, args.cetta, laws,
                                      compact_with=args.compact_with):
                print(json.dumps(row, sort_keys=True), file=results, flush=True)
                print(json.dumps(row, sort_keys=True), flush=True)
        for export in args.no_proof:
            for row in compile_export(work, build_question, export.resolve(), args.evidence, args.cetta, laws):
                row = {"no_proof": True, **row}
                if "instructions" in row:
                    proven_outside.append(f"{row['export']}:{row['question']}")
                print(json.dumps(row, sort_keys=True), file=results, flush=True)
                print(json.dumps(row, sort_keys=True), flush=True)
        if args.mutations:
            compiled = []
            for export in args.exports:
                export = export.resolve()
                graphs = (work / export.stem / "evidence" / "applications.ndjson" if args.evidence is None
                          else args.evidence / export.stem / "applications.ndjson")
                try:
                    row, original = controls(work, build_question, export, graphs, laws, args.cetta)
                except ValueError as e:
                    row, original = {"error": str(e)}, None
                    failed_controls.append(f"{export.stem}:value")
                if original is not None:
                    compiled.append((export.stem, original))
                row = {"controls": export.stem, **row}
                print(json.dumps(row, sort_keys=True), file=results, flush=True)
                print(json.dumps(row, sort_keys=True), flush=True)
                try:
                    block = block_controls(work, build_question, export, graphs, laws)
                except ValueError as e:
                    block = {"error": str(e)}
                    failed_controls.append(f"{export.stem}:block")
                if block is not None:
                    block = {"block_controls": export.stem, **block}
                    print(json.dumps(block, sort_keys=True), file=results, flush=True)
                    print(json.dumps(block, sort_keys=True), flush=True)
                try:
                    level = level_controls(work, build_question, export, graphs, laws)
                except ValueError as e:
                    level = {"error": str(e)}
                    failed_controls.append(f"{export.stem}:levels")
                if level is not None:
                    level = {"level_controls": export.stem, **level}
                    print(json.dumps(level, sort_keys=True), file=results, flush=True)
                    print(json.dumps(level, sort_keys=True), flush=True)
            for row in cross_refusals(work, args.cetta, compiled):
                row = {"cross_question": row}
                print(json.dumps(row, sort_keys=True), file=results, flush=True)
                print(json.dumps(row, sort_keys=True), flush=True)
    if proven_outside:
        sys.exit("questions proven from exports that must yield no proof: " + ", ".join(proven_outside))
    if failed_controls:
        sys.exit("failed mutation controls: " + ", ".join(failed_controls))


if __name__ == "__main__":
    main()
