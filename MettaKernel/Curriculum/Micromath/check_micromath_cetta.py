#!/usr/bin/env python3
"""Replay a native Micromath solution in CeTTa against a separate trusted challenge."""

import argparse
import hashlib
import json
import re
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
WORKSPACE = PROJECT.parent
THEORY = PROJECT / "MettaKernel/tcalc-compiled/micromath.theory.metta"
UINT64_MAX = (1 << 64) - 1
ARITY = {"PROJ1": 3, "PROJ2": 3, "REFL": 2, "DEF": 5, "SUB1": 5, "SUB2": 5, "OPAQUE": 1}
OUTCOMES = {
    "proven": "challenge proven",
    "disproven": "challenge disproven",
    "inconsistency": "Inconsistency proven!",
}
CLAIM = r"\(EQ (\d+) (\d+) (\d+) (\d+)\)"
PARENT = re.compile(r"\((at|seed) (\d+)\)|unset")
ROW = re.compile(r"\(receipt (\d+) key(\d+) \(([^E]*)\) " + CLAIM + r"\)")
END = re.compile(r"\(verdict (\w+) (\d+) (\d+) " + CLAIM + r"\)")


def digest(path):
    with path.open("rb") as f:
        return hashlib.file_digest(f, "sha256").hexdigest()


def freeze_inputs(work, challenge, proof):
    """The source decoder and the digest inventory see the same two immutable inputs."""
    snapshot = work / "trusted.umd"
    stream = work / ("submitted.ump.zst" if proof.suffix == ".zst" else "submitted.ump")
    shutil.copyfile(challenge, snapshot)
    shutil.copyfile(proof, stream)
    return snapshot, stream


def read_row(line):
    tokens = line.split()
    if not tokens:
        raise ValueError("empty Micromath wire record")
    words = []
    for arg in tokens[1:]:
        digits = arg.lstrip("0") or "0"
        if not arg.isascii() or not arg.isdecimal() or len(digits) > 20 or int(digits) > UINT64_MAX:
            raise ValueError("Micromath operand is outside uint64")
        words.append(int(digits))
    return tokens[0], words


def authority(lines):
    tag, header = read_row(next(lines, ""))
    if tag != "SNAP" or len(header) != 5:
        raise ValueError("expected trusted snapshot header")
    slots = []
    for slot in range(header[1]):
        op, fields = read_row(next(lines, ""))
        if op != "SLOT" or len(fields) != 5 or fields[0] != slot:
            raise ValueError("missing or reordered snapshot slot")
        slots.append(fields[1:])
    return header, slots


def generate(cetta, directory):
    code = subprocess.check_output(
        [cetta, "--lang", "petta", "--no-results", THEORY, HERE / "compile_slot_rules.metta"],
        text=True,
    )
    equations = [json.loads(line) for line in code.splitlines()]
    names = [re.match(r"^\(= \(mm-infer ([a-z0-9]+) ", eq)[1] for eq in equations]
    if sorted(names) != ["def", "proj1", "proj2", "refl", "sub1", "sub2"]:
        raise ValueError("incomplete or duplicated Micromath rule presentation")
    rules = directory / "inferences.metta"
    rules.write_text("\n".join(equations) + "\n")
    return rules


def action(op, args):
    if op == "OPAQUE":
        return f"(allocate {args[0]})"
    # Stock's uint64 table uses 32 bytes per slot; one past its destination
    # must still fit a byte count. Source reads of unset slots are total.
    if args[-1] >= UINT64_MAX // 32:
        raise ValueError("destination cannot be represented in the native slot table")
    dest = f"key{args[-1]}"
    if op in ("SUB1", "SUB2"):
        keys = " ".join(f"key{x}" for x in args)
        return f"(sub {op.lower()} {keys})"
    inputs = " ".join(map(str, args[:-1]))
    if op == "DEF":
        return f"(define {inputs} {dest})"
    return f"(plain {dest} (mm-infer {op.lower()} {inputs}))"


def lower(wire, trusted_wire, program):
    with wire.open() as stream, program.open("x") as f:
        header, slots = authority(stream)
        if trusted_wire is not None:
            with trusted_wire.open() as src:
                if (header, slots) != authority(src):
                    raise ValueError("submitted snapshot differs from the supplied challenge")
        print("!(mm-init " + " ".join(map(str, header)) + ")", file=f)
        for i, claim in enumerate(slots):
            words = " ".join(map(str, claim))
            print(f"!(mm-seed {i} key{i} (EQ {words}))", file=f)
        print("!(mm-start)", file=f)
        ops = []
        for line in stream:
            op, args = read_row(line)
            if op == "END":
                if args or next(stream, None) is not None:
                    raise ValueError("invalid END or trailing proof data")
                print(f"!(mm-finish {len(ops)})", file=f)
                return header, slots, ops
            if op not in ARITY or len(args) != ARITY[op]:
                raise ValueError("unrecognized or malformed proof instruction")
            print(f"!(mm-step {len(ops)} {action(op, args)})", file=f)
            ops.append((op, args))
    raise ValueError("missing END")


def parents(text):
    result = []
    while text:
        token = PARENT.match(text)
        if not token:
            raise ValueError("invalid parent occurrence in CeTTa readout")
        result.append([token[1], int(token[2])] if token[1] else ["unset"])
        text = text[token.end() :]
        if text:
            if not text.startswith(" "):
                raise ValueError("invalid occurrence separator")
            text = text[1:]
    return result


class RefusedSolution(ValueError):
    """An explicit refusal from the proof consumer."""


def observe(readout, ops, journal):
    count = 0
    last = None
    with readout.open() as f, journal.open("x") as out:
        for line in f:
            line = line.rstrip("\n")
            if line == "refused":
                if f.readline():
                    raise ValueError("unexpected output after CeTTa refusal")
                raise RefusedSolution("CeTTa refused the Micromath solution")
            if m := END.fullmatch(line):
                root = tuple(map(int, m.groups()[3:]))
                if (
                    int(m[2]) != count
                    or count != len(ops)
                    or root != last
                    or f.readline()
                ):
                    raise ValueError("invalid CeTTa final observation")
                if m[1] == "refused":
                    raise RefusedSolution("CeTTa refused the Micromath solution")
                if m[1] not in OUTCOMES:
                    raise ValueError("unknown CeTTa verdict")
                return OUTCOMES[m[1]], root, int(m[3])
            if count >= len(ops):
                raise ValueError("unexpected CeTTa proof output")
            op, args = ops[count]
            if op == "OPAQUE":
                if line != f"(allocated {count} {args[0]})":
                    raise ValueError("wrong allocation occurrence")
                entry = {"pc": count, "op": op, "fresh": args[0]}
            else:
                m = ROW.fullmatch(line)
                if not m or int(m[1]) != count or int(m[2]) != args[-1]:
                    raise ValueError("unexpected CeTTa proof occurrence")
                ps = parents(m[3])
                if len(ps) != (4 if op in ("SUB1", "SUB2") else 0):
                    raise ValueError("wrong premise count in CeTTa readout")
                last = tuple(map(int, m.groups()[3:]))
                entry = {"pc": count, "op": op, "dest": args[-1], "parents": ps, "claim": last}
            entry["args"] = args
            out.write(json.dumps(entry, separators=(",", ":")) + "\n")
            count += 1
    raise ValueError("CeTTa did not deliver a Micromath verdict")


def replay_wire(cetta, wire_path, work_dir, *, trusted_wire=None):
    """Check normalized instructions. Source wires come from decode(TRUSTED, proof).
    For a submitted return, trusted_wire supplies the separately authenticated prefix.
    """
    work_dir = Path(work_dir)
    work_dir.parent.mkdir(parents=True, exist_ok=True)
    if work_dir.exists() and (not work_dir.is_dir() or any(work_dir.iterdir())):
        raise FileExistsError(work_dir)
    with tempfile.TemporaryDirectory(dir=work_dir.parent) as d:
        d = Path(d)
        issued = d / "issued"
        issued.mkdir()
        header, slots, ops = lower(Path(wire_path), trusted_wire, d / "commands.metta")
        rules = generate(cetta, d)
        with (d / "readout").open("xb") as out:
            subprocess.run(
                [
                    cetta,
                    "--lang",
                    "petta",
                    "--no-results",
                    rules,
                    HERE / "slot_receiver.metta",
                    d / "commands.metta",
                ],
                stdout=out,
                check=True,
            )
        verdict, root, frontier = observe(d / "readout", ops, d / "journal")
        (issued / "receipt-info.json").write_text(
            json.dumps(
                {
                    "frontier": frontier,
                    "snapshot": [header[0], *header[2:], slots],
                    "instructions": len(ops),
                    "root": root,
                    "verdict": verdict,
                    "theory_sha256": digest(THEORY),
                    "equations_sha256": digest(rules),
                }
            )
            + "\n"
        )
        (d / "journal").rename(issued / "receipts.jsonl")
        issued.rename(work_dir)
    return verdict, root


def compare_journal(work_dir, artifact):
    """Compare every native occurrence, including dormant grants and unreferenced suffixes."""
    work_dir = Path(work_dir)
    dag = json.loads(Path(artifact).read_text())
    info = json.loads((work_dir / "receipt-info.json").read_text())
    if dag.get("presentation") != "dag" or dag.get("snapshot") != info["snapshot"]:
        raise ValueError("DAG theory differs from CeTTa's imported challenge")
    zero = [0, 0, 0, 0]
    nodes = dag["nodes"]
    schedule = dag["schedule"]
    slots = dag["snapshot"][4]
    origins = {("unset",): 0}
    if not nodes or nodes[0] != [["micromath.init", 0], ["proj1", 0, 0], zero, []]:
        raise ValueError("DAG default slot is not the initial projection")
    for slot, claim in enumerate(slots):
        if nodes[1 + slot] != [["micromath.snapshot", slot], ["assume", claim], claim, []]:
            raise ValueError("DAG snapshot grants differ by occurrence")
        origins["seed", slot] = 1 + slot
    address = 1 + len(slots)
    root = None
    with (work_dir / "receipts.jsonl").open() as receipts:
        for i, (line, layout) in enumerate(zip(receipts, schedule, strict=True)):
            event = json.loads(line)
            op, args = event["op"], event["args"]
            if event["pc"] != i:
                raise ValueError("nonchronological native receipt")
            if op == "OPAQUE":
                if layout != ["alloc", event["fresh"]]:
                    raise ValueError("DAG changed a fresh allocation")
                continue
            ps = [origins[tuple(p)] for p in event["parents"]]
            source = ["micromath.step", i]
            placement = ["save", event["dest"], []]
            if op == "DEF":
                source[0] = "micromath.define"
                witness = ["def", args[0] - 2]
                placement = ["declare", args[-1], *args[:-1]]
            elif op in ("SUB1", "SUB2"):
                witness = [op.lower(), *(nodes[p][2] for p in ps)]
                placement[2] = args[:-1]
            else:
                witness = [op.lower(), *args[:-1]]
            if layout != placement or nodes[address] != [source, witness, event["claim"], ps]:
                raise ValueError(f"DAG disagrees with CeTTa at native command {i}")
            root = address
            origins["at", i] = address
            address += 1
    if address != len(nodes) or root != dag["root"] or info["root"] != dag["claim"]:
        raise ValueError("incomplete or misrooted DAG")
    return address


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument(
        "--cetta", type=Path, default=WORKSPACE / "hyperon/lean-arena/cetta"
    )
    parser.add_argument("--upstream", type=Path, default=WORKSPACE / "repos/Micromath")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    from check_micromath_native import compile_adapter, decode

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent) as d:
        d = Path(d)
        challenge, proof = freeze_inputs(d, args.challenge, args.proof)
        adapter = compile_adapter(args.upstream.resolve(), d / "native_micromath")
        wire = d / "source.wire"
        decode(adapter, challenge, proof, wire)
        verdict, root = replay_wire(args.cetta, wire, args.output)
        print(
            json.dumps(
                {
                    "verdict": verdict,
                    "root": root,
                    "challenge_sha256": digest(challenge),
                    "proof_sha256": digest(proof),
                }
            )
        )


if __name__ == "__main__":
    main()
