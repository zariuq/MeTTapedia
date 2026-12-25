#!/usr/bin/env python3
"""Replay a generated Megalodon conversion and publish the resulting theorem."""

import argparse
import json
import os
from pathlib import Path
import re
import select
import subprocess
import time


HERE = Path(__file__).resolve().parent
LEAN_PROJECT = HERE.parents[2] / "lean/mettapedia"
SOURCE = HERE / "MegalodonPublication.lean"
# Seconds allowed for one step before it counts as hanging.
STEP_LIMIT = 600


def run(command, cwd, profile=None, *, accept=True):
    env = dict(os.environ, LEAN_NUM_THREADS="1")
    if profile is not None:
        env["CETTA_CHECK"] = profile
    result = subprocess.run(
        command, cwd=cwd, env=env, text=True, capture_output=True, timeout=STEP_LIMIT
    )
    if (result.returncode == 0) != accept:
        raise RuntimeError(f"{command[0]} returned {result.returncode}\n{result.stdout}{result.stderr}")
    return result.stdout + result.stderr


def refused(name, claim, receipt, theory="(Theory)"):
    call = f'(mg:try-prove {theory} "{name}" {claim} (Megalodon.withConversion (Proof) {receipt}))'
    return (
        f"!(case {call}\n"
        "   (((Error $operation $reason) (publication-refused $reason))\n"
        "    ($value (publication-accepted $value))))\n"
    )


def repl_phase(process, program, label):
    marker = f"conversion-check-{label}"
    process.stdin.write((program + f'\n!(println! "{marker}")\n').encode())
    process.stdin.flush()
    deadline = time.monotonic() + STEP_LIMIT
    data = b""
    markers = (marker.encode() + b"\n", json.dumps(marker).encode() + b"\n")
    while True:
        for marker_line in markers:
            offset = data.find(marker_line)
            if offset >= 0:
                return data[:offset].decode()
        remaining = deadline - time.monotonic()
        if remaining <= 0 or not select.select([process.stdout], [], [], remaining)[0]:
            raise RuntimeError(f"timed out waiting for {label}\n{data.decode(errors='replace')}")
        chunk = os.read(process.stdout.fileno(), 65536)
        if not chunk:
            raise RuntimeError(f"CeTTa ended before {label}\n{data.decode(errors='replace')}")
        data += chunk


def dispatch_packets(text):
    result = []
    for line in text.splitlines():
        try:
            packet = json.loads(line)
            if isinstance(packet, str):
                packet = json.loads(packet)
        except json.JSONDecodeError:
            continue
        if isinstance(packet, list) and len(packet) == 3 and isinstance(packet[1], bool):
            result.append(packet)
    return result


def check_dispatch(cetta, branch, work, compiler):
    work.mkdir()
    lean = ["lake", "env", "lean", "--run", SOURCE]
    setup = work / "setup.metta"
    run([*lean, "live-setup", setup], LEAN_PROJECT)
    setup_text = setup.read_text()
    claim_prefix = "(= (Claim) "
    expected_claim = next(line for line in setup_text.splitlines() if line.startswith(claim_prefix))
    expected_claim = expected_claim[len(claim_prefix):-1]
    artifact = json.dumps(str(compiler))
    owner = "(get-state &comparison-compiler)"
    theorem = "(get-state &comparison-theorem)"
    cut = "(get-state &comparison-cut)"
    attempt = f"(mg:try-conversion-trace (Theory) {owner} {theorem}"
    replica_setup = '\n'.join([
        '!(let $state (mg:new-theory-state custom) (bind! &replica-theory $state))',
        '(= (Replica) (mg:use (get-state &replica-theory)))',
        *(line.replace('(Theory)', '(Replica)', 1) for line in setup_text.splitlines()
          if line.startswith('!(mg:define (Theory) ')),
        '!(let $proof (mg:check (Replica) (mg:empty-context) (Proof)) '
        '(bind! &replica-theorem (new-state $proof)))',
        '!(println! (CutRevisions (mg:revision (Theory)) (mg:revision (Replica))))',
        '',
    ])
    replica_theorem = "(get-state &replica-theorem)"

    def observe(claim, *, live=False, proof=theorem, save_as="&comparison-cut"):
        allowance = '(Megalodon.Live 4096)' if live else '4096'
        return (
            f'!(case (mg:conversion-trace (Theory) {owner} {proof} {claim} {allowance})\n'
            '   (((Megalodon.live-conversion $cut $revision $trace)\n'
            f'     (let $_ (bind! {save_as} (new-state $cut))\n'
            '       (println! (json:stringify (JsonArray ($revision True (json:parse $trace)))))))\n'
            '    ((Megalodon.conversion-trace $revision $verdict $trace)\n'
            '     (println! (json:stringify (JsonArray ($revision $verdict (json:parse $trace))))))\n'
            '    ($other (println! $other))))\n'
        )

    def report_attempt(label, expression):
        return (f"!(case {expression}\n"
                f"   (((Error $operation $reason) (println! (CutRefused {label} $reason)))\n"
                f"    ($other (println! (CutReturned {label} $other)))))\n")

    def attached(claim, evidence):
        return f"(Megalodon.withConversion {claim} {evidence})"

    def at_cut(capsule, evidence):
        return f"(Megalodon.atCut {capsule} {evidence})"

    verified_packet = None
    for mode in ("reference", "fast", "checked"):
        for dialect in ("he", "petta"):
            directory = work / f"{mode}-{dialect}"
            directory.mkdir()
            env = dict(os.environ, CETTA_CHECK=f"kernel.mg={mode}")
            with subprocess.Popen([cetta, "--lang", dialect, "--profile", "extended", "--repl"],
                                  cwd=branch, env=env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                  stderr=subprocess.STDOUT) as process:
                try:
                    first = repl_phase(process, setup_text +
                        '!(import! &self langdef)\n!(import! &self json)\n'
                        f'!(let $compiler (langdef:load-source-compiler {artifact}) (bind! &comparison-compiler (new-state $compiler)))\n'
                        '!(let $theorem (mg:check (Theory) (mg:empty-context) (Proof)) (bind! &comparison-theorem (new-state $theorem)))\n'
                        '!(let $theorem (mg:check (Theory) (Megalodon.context 0 (types (Tp.prop)) (hypotheses)) (Proof)) '
                        '(bind! &open-comparison-theorem (new-state $theorem)))\n'
                        + observe("(Claim)") + observe("(Tm.all (Tp.prop) (Tm.db 0))", live=True)
                        + observe("(Claim)", live=True)
                        + observe("(Claim)", live=True, proof="(get-state &open-comparison-theorem)",
                                  save_as="&open-comparison-cut")
                        + report_attempt("budget", f"{attempt} (Claim) (Megalodon.Live 0))")
                        + report_attempt("work", f"{attempt} (Claim) (Megalodon.Live 100))"), "observed")
                    (directory / "observed.txt").write_text(first)
                    packets = dispatch_packets(first)
                    if (len(packets) != 4 or packets[0][:2] != [1, True] or packets[1][:2] != [1, False]
                            or packets[2] != packets[0] or packets[3][:2] != [1, True]):
                        raise ValueError(f"{mode}/{dialect} did not observe the expected verdicts\n{first}")
                    if packets[1][2][0] != "ready" or packets[1][2][2][0][0] != "No":
                        raise ValueError(f"{mode}/{dialect} did not preserve the negative verdict\n{first}")
                    if any(f'(CutRefused {label} (MegalodonExhausted "budget"))' not in first
                           for label in ("budget", "work")):
                        raise ValueError(f"{mode}/{dialect} did not report exhausted work\n{first}")
                    revision, _, packet = packets[0]
                    observed = directory / "packet.json"
                    observed.write_text(json.dumps({"live-publication": [7, revision, packet]}) + "\n")
                    receipt = directory / "receipt.metta"
                    if verified_packet is None:
                        run([*lean, "live-receipt", observed, receipt, str(revision)], LEAN_PROJECT)
                        wire = receipt.read_text().strip()
                        verified_packet = packets
                    else:
                        assert packets == verified_packet, (mode, dialect, packets)
                        receipt.write_text(wire + "\n")
                    live = at_cut(cut, wire)
                    portable_claim = attached("(Claim)", wire)
                    live_claim = attached("(Claim)", live)
                    empty = f"(Megalodon.conversion {revision})"
                    prefix = f"(Megalodon.conversion {revision} "
                    if not wire.startswith(prefix):
                        raise ValueError(f"expected a nonempty conversion at revision {revision}\n{wire}")
                    restamped = f"(Megalodon.conversion {revision + 1} " + wire[len(prefix):]
                    if dialect == "he":
                        publish = f'(mg:publish-claim (Theory) {theorem} "compiled-dispatch" {live_claim})'
                    else:
                        publish = f'(mg:prove (Theory) "compiled-dispatch" (Claim) {attached("(Proof)", live)})'

                    def try_publish(label, proposition, evidence, receiving="(Theory)", proof=theorem):
                        return report_attempt(label,
                            f'(mg:try-publish-claim {receiving} {proof} "{label}" {attached(proposition, evidence)})')

                    second = repl_phase(process, replica_setup
                        + try_publish("foreign", "(Claim)", live, "(Replica)", replica_theorem)
                        + try_publish("endpoint", "(Source)", at_cut(cut, empty))
                        + try_publish("context", "(Claim)", at_cut("(get-state &open-comparison-cut)", wire))
                        + try_publish("evidence", "(Claim)", at_cut(cut, empty))
                        + try_publish("brand", "(Claim)", at_cut("(Theory)", wire))
                        + '!(println! (CutRevisions (mg:revision (Theory)) (mg:revision (Replica))))\n'
                        + report_attempt("theorem", f"(mg:try-conversion-trace (Replica) "
                                         f"{owner} {theorem} (Claim) 4096)")
                        + f'!(langdef:close-source-compiler {owner})\n'
                        + report_attempt("compiler", f"{attempt} (Claim) 4096)")
                        + f'!{publish}\n'
                        + '!(println! (mg:statement (mg:known (Theory) "compiled-dispatch")))\n'
                        + '!(println! (mg:dependencies (Theory) "compiled-dispatch"))\n'
                        + try_publish("stale", "(Claim)", at_cut(cut, restamped))
                        + try_publish("stale-wire", "(Claim)", wire)
                        + f'!(mg:publish-claim (Replica) {replica_theorem} "portable-dispatch" {portable_claim})\n'
                        + '!(println! (mg:dependencies (Replica) "portable-dispatch"))\n'
                        + '!(println! (CutRevisions (mg:revision (Theory)) (mg:revision (Replica))))\n',
                        "published")
                    (directory / "published.txt").write_text(second)
                    refusals = (
                        ("foreign", "Refused", "live conversion cut belongs to another theory"),
                        ("endpoint", "Refused", "live conversion cut belongs to different endpoints or context"),
                        ("context", "Refused", "live conversion cut belongs to different endpoints or context"),
                        ("evidence", "Refused", "conversion endpoint differs from the claim"),
                        ("brand", "Malformed", "conversion receipt"),
                        ("stale", "Refused", "live conversion cut belongs to a different theory revision"),
                        ("stale-wire", "Refused", "conversion receipt belongs to a different theory revision"),
                        ("theorem", "Refused", "theorem belongs to another theory"),
                        ("compiler", "Malformed", "expected an owned compiler with a ranked comparison"),
                    )
                    markers = (
                        '(Megalodon.dependencies "compiled-dispatch" (term "o"))',
                        '(Megalodon.dependencies "portable-dispatch" (term "o"))',
                        *(f'(CutRefused {label} (Megalodon{kind} "{reason}"))'
                          for label, kind, reason in refusals),
                    )
                    revisions = re.findall(r'\(CutRevisions (\d+) (\d+)\)', second)
                    judgments = [line for line in second.splitlines() if "(Megalodon.judgment " in line]
                    if (not all(marker in second for marker in markers) or "(CutReturned " in second
                            or revisions != [("1", "1"), ("1", "1"), ("2", "2")]
                            or len(judgments) != 1 or expected_claim not in judgments[0]):
                        raise ValueError(f"{mode}/{dialect} changed live publication\n{second}")
                    process.stdin.write(b":quit\n")
                    process.stdin.flush()
                    if process.wait(timeout=10):
                        raise ValueError(f"{mode}/{dialect} did not close the live session")
                finally:
                    if process.poll() is None:
                        process.kill()
                        process.wait(timeout=10)
    print("Megalodon live cuts authorize HE and PeTTa publication at the recorded theory and revision")


def check_document_audit(cetta, branch, work, compiler):
    work.mkdir()
    documents = [
        "examples/tcalc_hotg_checked_source.mg",
        "tests/megalodon/verdict/checked-identity.mg",
        "tests/megalodon/verdict/transitive.mg",
        "tests/megalodon/verdict/budget.mg",
        "tests/megalodon/elab/sections_ok.mg",
        "tests/megalodon/elab/binders_ok.mg",
        "tests/megalodon/elab/tac_basic_ok.mg",
        "tests/megalodon/elab/tac_type_megaauto_ok.mg",
    ]
    program = work / "document-audit.metta"
    owner = "(get-state &comparison-compiler)"
    audit = f"(comparison-audit {owner})"
    source = [
        "!(import! &self megalodon)",
        "!(import! &self langdef)",
        f"!(let $compiler (langdef:load-source-compiler {json.dumps(str(compiler))}) "
        "(bind! &comparison-compiler (new-state $compiler)))",
        "(= (report $name $route (Megalodon.document $t $a $verdict $summary $entries)) "
        "(println! (Document $name $route $verdict $summary $entries)))",
        "!(let $state (mg:new-theory-state custom) (bind! &open-theory $state))",
        "(= (OpenTheory) (mg:use (get-state &open-theory)))",
        "(= (OpenContext) (Megalodon.context 1 (types (Tp.var 0) (Tp.var 0) (Tp.arr (Tp.var 0) (Tp.prop))) "
        "(hypotheses (Tm.app (Tm.db 2) (Tm.db 0)))))",
        "(= (open-verdict (Megalodon.conversion-trace $revision $equal $receipt)) (println! (OpenConversion $equal)))",
    ]
    for claim in ("(Tm.app (Tm.lam (Tp.var 0) (Tm.app (Tm.db 3) (Tm.db 0))) (Tm.db 0))",
                  "(Tm.app (Tm.db 2) (Tm.db 1))"):
        source.append(f"!(open-verdict (mg:conversion-trace (OpenTheory) {owner} "
                      f"(mg:hyp (OpenTheory) (OpenContext) 0) {claim} 4096))")
    for path in documents:
        for route, options in (("baseline", ""), ("audit", audit)):
            source.append(f"!(report {Path(path).stem} {route} (mg:check-document () {json.dumps(path)} ({options})))")
    for route, options in (("baseline", ""), ("audit", audit)):
        source.append(f"!(report cut {route} (mg:check-document () {json.dumps(documents[0])} "
                      f"((theorem-work 200) {options})))")
    program.write_text("\n".join(source) + "\n")
    counters = re.compile(r" \(comparison-audit \(comparisons (\d+)\) \(open (\d+)\) "
                          r"\(agreed (\d+)\) \(deferred (\d+)\) \(work (\d+)\)"
                          r"(?: \(head-evidence \(calls (\d+)\) \(steps (\d+)\) "
                          r"\(deferred (\d+)\) \(work (\d+)\)\))?"
                          r" \(scoped-evidence \(calls (\d+)\) \(checked (\d+)\) \(steps (\d+)\)\)\)")
    first = None
    for dialect in ("he", "petta"):
        output = run([cetta, "--lang", dialect, "--profile", "extended", program], branch, "kernel.mg=reference")
        (work / f"documents-{dialect}.txt").write_text(output)
        records = {(name, route): ledger for name, route, ledger in
                   re.findall(r"^\(Document (\S+) (\S+) (.+)\)$", output, re.MULTILINE)}
        if len(records) != 2 * (len(documents) + 1):
            raise ValueError(f"missing comparison-audit result\n{output}")
        if re.findall(r"^\(OpenConversion (True|False)\)$", output, re.MULTILINE) != ["True", "False"]:
            raise ValueError(f"{dialect} did not preserve the open scope\n{output}")
        calls = contextual = consumed = checked = head_calls = head_steps = head_work = 0
        scoped_calls = scoped_checked = scoped_steps = 0
        for path in documents:
            name = Path(path).stem
            native, authored = (records[name, route] for route in ("baseline", "audit"))
            hit = counters.search(authored)
            if hit is None or counters.sub("", authored) != native:
                raise ValueError(f"{dialect}/{name} changed its theorem ledger\n{native}\n{authored}")
            count, opened, agreed, deferred, work_used = map(int, hit.groups()[:5])
            if agreed != count or deferred or opened > count:
                raise ValueError(f"{dialect}/{name} missed an authored conversion\n{authored}")
            calls += count
            contextual += opened
            consumed += work_used
            checked += int(re.search(r"\(checked (\d+)\)", native)[1])
            if hit[6] is not None:
                visited, firings, skipped, charged = map(int, hit.groups()[5:9])
                if skipped or charged < firings:
                    raise ValueError(f"{dialect}/{name} missed an authored head receipt\n{authored}")
                head_calls += visited
                head_steps += firings
                head_work += charged
            invoked, replayed, steps = map(int, hit.groups()[9:])
            if replayed > invoked or invoked > count:
                raise ValueError(f"{dialect}/{name} reported inconsistent scoped evidence\n{authored}")
            scoped_calls += invoked
            scoped_checked += replayed
            scoped_steps += steps
        before, after = (records["cut", route] for route in ("baseline", "audit"))
        if not before.startswith("verified ") or "(out-of-budget 1)" not in after:
            raise ValueError(f"{dialect} did not distinguish exhausted authored work\n{before}\n{after}")
        if not calls or not contextual or not consumed or (first is not None and records != first):
            raise ValueError(f"{dialect} did not reproduce the comparison audit\n{output}")
        first = records
        print(f"{dialect}: {checked} checked theorems, {calls} agreed comparisons ({contextual} open), {consumed} charged work")
        if head_calls:
            print(f"{dialect}: {head_calls} head receipts replayed, {head_steps} primitive steps, {head_work} charged work")
        if not scoped_checked or not scoped_steps:
            raise ValueError(f"{dialect} did not consume scoped conversion evidence\n{output}")
        print(f"{dialect}: {scoped_checked} scoped receipts checked in {scoped_calls} comparisons, {scoped_steps} instructions")


def check_compiled(cetta, branch, work, observed, stage):
    work.mkdir()
    lean = ["lake", "env", "lean", "--run", SOURCE]
    setup = work / "setup.metta"
    if stage == "positioned":
        setup.write_text(
            '!(import! &self megalodon)\n'
            '!(let $state (mg:new-theory-state custom) (bind! &publication $state))\n'
            '(= (Theory) (mg:use (get-state &publication)))\n'
            '!(mg:define (Theory) "o" (Tp.arr (Tp.prop) (Tp.prop)) (Tm.lam (Tp.prop) (Tm.db 0)))\n'
            '(= (Claim) (Tm.app (Tm.named "o") (Tm.all (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 0)))))\n'
            '(= (Proof) (Pf.termLam (Tp.prop) (Pf.proofLam (Tm.db 0) (Pf.hyp 0))))\n'
            '!(mg:revision (Theory))\n'
        )
    else:
        run([*lean, f"{stage}-setup", setup], LEAN_PROJECT)
    seeded = run([cetta, "--lang", "he", setup], branch, "kernel.mg=reference")
    stamp = re.fullmatch(r"\[(\d+)\]", seeded.strip().splitlines()[-1])
    definition = re.search(r'\(Megalodon\.declared ("[^"]+")\)', seeded)
    if stamp is None or definition is None:
        raise ValueError(f"missing theory definition or revision\n{seeded}")
    rev, name = int(stamp[1]), definition[1]
    receipt = work / "compiled-receipt.metta"
    if stage == "positioned":
        [portable] = [row for row in json.loads(observed.read_text())
                      if row["label"] == "portable-publication"]
        receipt.write_text(portable["receipt"] + "\n")
    else:
        run([*lean, f"{stage}-receipt", observed, receipt, str(rev)], LEAN_PROJECT)
    wire = receipt.read_text().strip()
    extra_definition = ""
    step = "beta"
    dependencies = {name}
    if stage in ("lazy", "live", "positioned"):
        assert wire.count("(step ") == 2 and "(step unfold backward (at function)" in wire, wire
        other_type = "(Tp.prop)"
        other_body = "(Tm.all (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 0)))"
        claim = f"(Tm.app (Tm.named {name}) {other_body})"
        if stage == "live":
            packet = json.loads(observed.read_text())
            realized = [node[2][3] for node in packet["realized"][3] if node[1] == "PcDefinitionUse"]
            assert realized == [str(packet["realized-rank"])], realized
            reads = [node for node in packet["live-publication"][2][3] if node[1] == "PcDefinitionUse"]
            assert len(reads) == 1
            reads[0][2][3] = str(int(reads[0][2][3]) + 1)
            altered = work / "wrong-rank.json"
            altered.write_text(json.dumps(packet))
            declined = run([*lean, "live-receipt", altered, work / "wrong-receipt.metta", str(rev)],
                           LEAN_PROJECT, accept=False)
            assert "the definition differs from the read view" in declined, declined
    elif stage == "eta":
        step = "eta"
        assert wire.count("(step ") == 1 and "(step eta backward (at antecedent argument)" in wire, wire
        other_type = "(Tp.prop)"
        other_body = "(Tm.all (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 0)))"
        extra_definition = ('!(mg:define (OtherTheory) "i" (Tp.arr (Tp.arr (Tp.prop) (Tp.prop)) (Tp.prop)) '
                            f'(Tm.lam (Tp.arr (Tp.prop) (Tp.prop)) {other_body}))\n')
        expansion = f"(Tm.lam (Tp.prop) (Tm.app (Tm.named {name}) (Tm.db 0)))"
        claim = f'(Tm.imp (Tm.app (Tm.named "i") {expansion}) (Tm.app (Tm.named "i") (Tm.named {name})))'
        dependencies.add('"i"')
    else:
        assert wire.count("(step ") == 1, wire
        other_type = "(Tp.arr (Tp.prop) (Tp.prop))"
        other_body = "(Tm.lam (Tp.prop) (Tm.db 0))"
        claim = f"(Tm.app (Tm.lam (Tp.prop) (Tm.imp (Tm.db 0) (Tm.db 0))) (Tm.named {name}))"
    if stage != "eta":
        assert "(step beta backward (at)" in wire, wire

    program = work / "publish.metta"
    program.write_text(
        setup.read_text()
        + refused("bad_direction", "(Claim)", wire.replace(f"{step} backward", f"{step} forward", 1))
        + '!(mg:revision (Theory))\n'
        + f'!(mg:prove (Theory) "compiled" (Claim) (Megalodon.withConversion (Proof) {wire}))\n'
        + '!(mg:statement (mg:known (Theory) "compiled"))\n'
        + '!(mg:dependencies (Theory) "compiled")\n'
        + '!(mg:revision (Theory))\n'
        + refused("stale_after_publish", "(Claim)", wire)
        + '!(mg:revision (Theory))\n'
        + '!(let $state (mg:new-theory-state custom) (bind! &other-publication $state))\n'
        + '(= (OtherTheory) (mg:use (get-state &other-publication)))\n'
        + f'!(mg:define (OtherTheory) {name} {other_type} {other_body})\n'
        + extra_definition
        + '!(mg:revision (OtherTheory))\n'
        + refused("different_type_at_same_revision", "(Claim)", wire, "(OtherTheory)")
        + '!(mg:revision (OtherTheory))\n'
    )
    for mode in ("reference", "fast", "checked"):
        for dialect in ("he", "petta"):
            output = run([cetta, "--lang", dialect, program], branch, f"kernel.mg={mode}")
            (work / f"publication-{mode}-{dialect}.txt").write_text(output)
            lines = [line.removeprefix("[").removesuffix("]") for line in output.splitlines()]
            claims = [line for line in lines if line.startswith("(Megalodon.judgment ")]
            uses = [line for line in lines if line.startswith('(Megalodon.dependencies "compiled"')]
            expected = (
                "conversion step does not replay",
                "conversion receipt belongs to a different theory revision",
            )
            if (not all(marker in output for marker in expected)
                    or output.count("(publication-refused (MegalodonRefused ") != 3
                    or len(claims) != 1
                    or claim not in claims[0]
                    or len(uses) != 1 or set(re.findall(r'\(term ("[^"]+")\)', uses[0])) != dependencies
                    or [int(line) for line in lines if line.isdecimal()] != [rev, rev, rev + 1, rev + 1, rev, rev]):
                raise ValueError(f"{mode}/{dialect} changed the checked publication\n{output}")
    print(f"Compiled {stage} receipt published in HE and PeTTa on all three kernel routes")


def check(cetta, branch, work):
    work.mkdir()
    lean = ["lake", "env", "lean", "--run", SOURCE]
    setup = work / "setup.metta"
    run([*lean, "setup", setup], LEAN_PROJECT)
    seeded = run([cetta, "--lang", "he", setup], branch, "kernel.mg=reference")
    stamp = re.fullmatch(r"\[(\d+)\]", seeded.strip().splitlines()[-1])
    if stamp is None:
        raise ValueError(f"missing theory revision\n{seeded}")
    revision = stamp[1]
    declaration = re.search(r'\(Megalodon\.declared ("[^"]+")\)', seeded)
    if declaration is None:
        raise ValueError(f"missing definition on the publication snapshot\n{seeded}")
    name = declaration[1]
    run([*lean, "emit", work, revision], LEAN_PROJECT)

    question = work / "question.tcalc"
    receipt = work / "native.metta"
    for mode in ("reference", "fast"):
        observed = work / f"comparison-{mode}.txt"
        transcript = run(
            [cetta, "--lang", "tcalc", "--profile", "observe=run", question],
            branch, f"tcalc.shortcuts={mode}",
        )
        observed.write_text(transcript)
        run([*lean, "receipt", observed, receipt, revision], LEAN_PROJECT)
        if receipt.read_bytes() != (work / "reference.metta").read_bytes():
            raise ValueError(f"{mode} supplied a different conversion witness")

    fuel = run(
        [cetta, "--lang", "tcalc", "--profile", "observe=run;budget=1", question],
        branch, "tcalc.shortcuts=fast",
    )
    stopped = work / "exhausted.txt"
    stopped.write_text(fuel)
    no_receipt = work / "exhausted.metta"
    explanation = run([*lean, "receipt", stopped, no_receipt, revision], LEAN_PROJECT, accept=False)
    if "no completed native comparison" not in explanation or no_receipt.exists():
        raise ValueError("the exhausted run supplied publication evidence")

    wire = receipt.read_text().strip()
    if "(step beta " not in wire or "(step unfold " not in wire:
        raise ValueError("the generated witness must use both contraction and unfolding")
    wrong_field = wire.replace("(at forall-body antecedent", "(at forall-body consequent", 1)
    stale = wire.replace(f"Megalodon.conversion {revision} ", f"Megalodon.conversion {int(revision) + 1} ", 1)
    ill_typed = wire.replace("(Tm.lam (Tp.prop) (Tm.db 0))", "(Tm.lam (Tp.base 0) (Tm.db 0))", 1)
    if len({wire, wrong_field, stale, ill_typed}) != 4:
        raise ValueError("the emitted witness did not exercise the refusal controls")
    publication = work / "publish.metta"
    publication.write_text(
        setup.read_text()
        + refused("bad_field", "(Claim)", wrong_field)
        + refused("stale", "(Claim)", stale)
        + refused("bad_type", "(Claim)", ill_typed)
        + refused("wrong_target", "(Source)", wire)
        + '\n!(mg:revision (Theory))\n'
        + f'!(mg:prove (Theory) "converted" (Claim) (Megalodon.withConversion (Proof) {wire}))\n'
        + '!(mg:statement (mg:known (Theory) "converted"))\n'
        + '!(mg:dependencies (Theory) "converted")\n'
        + '!(mg:revision (Theory))\n'
    )

    retained = work / "publish-retained.metta"
    retained.write_text(
        setup.read_text()
        + f'!(let $proof (mg:check (Theory) (mg:empty-context) (Proof)) '
          f'(mg:publish-claim (Theory) $proof "converted" (Megalodon.withConversion (Claim) {wire})))\n'
        + '!(mg:statement (mg:known (Theory) "converted"))\n'
        + '!(mg:dependencies (Theory) "converted")\n'
        + '!(mg:revision (Theory))\n'
    )

    baseline = None
    for mode in ("reference", "fast", "checked"):
        output = run([cetta, "--lang", "he", publication], branch, f"kernel.mg={mode}")
        (work / f"publication-{mode}.txt").write_text(output)
        lines = output.splitlines()
        expected = (
            "conversion step does not replay",
            "conversion receipt belongs to a different theory revision",
            "conversion endpoint differs from the claim",
            f'(Megalodon.dependencies "converted" (term {name}))',
        )
        published = [line for line in lines if line.startswith("[(Megalodon.judgment ")]
        if (not all(marker in output for marker in expected)
                or output.count("(publication-refused (MegalodonRefused ") != 4
                or len(published) != 1
                or f"(Tm.app (Tm.named {name}) (Tm.db 0))" not in published[0]
                or [line for line in lines if re.fullmatch(r"\[\d+\]", line)]
                != [f"[{revision}]", f"[{revision}]", f"[{int(revision) + 1}]"]):
            raise ValueError(f"{mode} changed a publication outcome\n{output}")
        # The type checkers use their own diagnostic for the same ill-typed
        # argument. Preserve every other observation, including the refusal class.
        observation = output.replace('"ill-typed term"', '"ill-typed conversion result"')
        observation = observation.replace('"argument type mismatch"', '"ill-typed conversion result"')
        if baseline is not None and observation != baseline:
            raise ValueError(f"{mode} disagreed with the reference publication")
        baseline = observation
        retained_output = run([cetta, "--lang", "he", retained], branch, f"kernel.mg={mode}")
        if retained_output.splitlines()[-4:] != lines[-4:]:
            raise ValueError(f"{mode} changed the theorem when the proof was already checked")

        petta = run([cetta, "--lang", "petta", publication], branch, f"kernel.mg={mode}")
        (work / f"publication-petta-{mode}.txt").write_text(petta)
        # HE prints answer lists. PeTTa prints the same atoms directly.
        if petta.splitlines()[2:] != [line.removeprefix("[").removesuffix("]") for line in lines[2:]]:
            raise ValueError(f"PeTTa disagreed with HE on the {mode} publication\n{petta}")
    print("Megalodon publication passed in HE and PeTTa on the reference, fast and checked routes")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("cetta", type=Path, help="built CeTTa executable")
    parser.add_argument("branch", type=Path, help="CeTTa source checkout for the MeTTa libraries")
    parser.add_argument("work", type=Path, help="fresh artifact directory")
    compiled = parser.add_mutually_exclusive_group()
    compiled.add_argument("--weakhead", type=Path, help="use the compiled head observation packets")
    compiled.add_argument("--lazy", type=Path, help="use the compiled ranked comparison packets")
    compiled.add_argument("--eta", type=Path, help="use the compiled structural comparison packets")
    compiled.add_argument("--live", type=Path, help="use the comparison packet read from a live Megalodon theory")
    compiled.add_argument("--dispatch", type=Path, help="load an authored comparison in a live CeTTa session")
    compiled.add_argument("--document-audit", type=Path, help="audit conversion during ordinary document admission")
    compiled.add_argument("--positioned", type=Path, help="publish a read-back positioned comparison receipt")
    args = parser.parse_args()
    paths = args.cetta.resolve(), args.branch.resolve(), args.work.resolve()
    if args.weakhead is not None:
        check_compiled(*paths, args.weakhead.resolve(), "weakhead")
    elif args.lazy is not None:
        check_compiled(*paths, args.lazy.resolve(), "lazy")
    elif args.eta is not None:
        check_compiled(*paths, args.eta.resolve(), "eta")
    elif args.live is not None:
        check_compiled(*paths, args.live.resolve(), "live")
    elif args.dispatch is not None:
        check_dispatch(*paths, args.dispatch.resolve())
    elif args.document_audit is not None:
        check_document_audit(*paths, args.document_audit.resolve())
    elif args.positioned is not None:
        check_compiled(*paths, args.positioned.resolve(), "positioned")
    else:
        check(*paths)


if __name__ == "__main__":
    main()
