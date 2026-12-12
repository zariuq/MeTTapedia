#!/usr/bin/env python3
"""Check a native Micromath proof as a shared proof term in stock Dedukti."""

import argparse
import json
import shutil
import subprocess
import tempfile
from pathlib import Path

from check_micromath_cetta import (
    ARITY,
    HERE,
    WORKSPACE,
    authority,
    freeze_inputs,
    read_row,
    replay_wire,
)


def holds(claim, symbol):
    return "MmEquality.holds " + " ".join(symbol(n) for n in claim)


def write_challenge(path, header, slots, symbols, granted):
    # The source snapshot is the sole authority for the initial theorem declarations.
    with path.open("x") as f:
        for n in sorted(symbols):
            if 1 < n <= header[0]:
                print(f"s{n} : MmEquality.Op.", file=f)
        for i in sorted(granted):
            claim = slots[i]
            print(
                f"h{i} : {holds(claim, lambda n: symbol_name(n, header[0], local=True))}.", file=f
            )


def symbol_name(n, frontier, *, local=False):
    if n < 2:
        return ("MmEquality.first", "MmEquality.second")[n]
    return ("" if local or n > frontier else "Challenge.") + f"s{n}"


def delivered_goal(header, slots, verdict, root):
    _, _, truth, falsehood, goal = header
    if verdict == "Inconsistency proven!" and root == [0, 1, 0, 1]:
        return
    if (
        truth
        and falsehood
        and goal
        and any(o == goal and max(f, x, y) < goal for o, f, x, y in slots)
    ):
        if verdict == "challenge proven" and root == [truth, goal, 0, 1]:
            return
        if verdict == "challenge disproven" and root[:2] == [falsehood, goal]:
            return
    raise ValueError("the delivered sequent does not meet the external challenge")


def submission(wire, journal_dir):
    info = json.loads((journal_dir / "receipt-info.json").read_text())
    events = []
    with wire.open() as stream, (journal_dir / "receipts.jsonl").open() as receipts:
        header, slots = authority(stream)
        if [header[0], *header[2:], slots] != info["snapshot"]:
            raise ValueError("the proof and trusted challenge have different initial theories")
        if any(max(claim) > header[0] for claim in slots):
            raise ValueError("Dedukti's snapshot interpretation requires initially scoped grants")
        symbols = {n for c in slots for n in c}
        definitions = {}
        frontier = header[0]
        for pc, line in enumerate(stream):
            op, args = read_row(line)
            if op == "END":
                if args or next(stream, None) is not None or next(receipts, None) is not None:
                    raise ValueError("incorrect end of the source or proof")
                break
            if op not in ARITY or len(args) != ARITY[op]:
                raise ValueError("bad source instruction")
            event = json.loads(next(receipts))
            if (event["pc"], event["op"], event["args"]) != (pc, op, args):
                raise ValueError("proof occurrence differs from the native source")
            if op in ("DEF", "OPAQUE"):
                if frontier + 1 != args[0]:
                    raise ValueError("incorrect fresh symbol")
                if op == "DEF":
                    if max(args[1:4]) > frontier:
                        raise ValueError("definition uses an unissued symbol")
                    definitions[args[0]] = args[1:4]
                    symbols.update(args[1:4])
                frontier += 1
                symbols.add(frontier)
            if op != "OPAQUE":
                c = event["claim"]
                if len(c) != 4 or any(type(n) is not int or n < 0 or n >= 2**64 for n in c):
                    raise ValueError("malformed numeric conclusion")
                symbols.update(c)
                if op in ("PROJ1", "PROJ2", "REFL"):
                    symbols.update(args[:-1])
            events.append(event)
        else:
            raise ValueError("missing END")
    if len(events) != info["instructions"] or frontier != info["frontier"]:
        raise ValueError("wrong proof length or frontier")
    root = info["root"]
    delivered_goal(header, slots, info["verdict"], root)
    return header, slots, events, symbols, definitions, info


def root_cone(events):
    root = next(event["pc"] for event in reversed(events) if event["op"] != "OPAQUE")
    live = {root}
    grants = set()
    default_used = False
    for event in reversed(events):
        if event["pc"] not in live:
            continue
        for parent in event["parents"]:
            if parent == ["unset"]:
                default_used = True
            elif parent[0] == "seed":
                grants.add(parent[1])
            elif parent[0] == "at" and 0 <= parent[1] < event["pc"]:
                live.add(parent[1])
            else:
                raise ValueError("invalid proof edge")
    return live, grants, default_used


def support_manifest(events, slots, definitions):
    """Return the physical root-support manifest and the complete symbol vocabulary it needs."""
    live, granted, default_used = root_cone(events)
    symbols = {n for i in granted for n in slots[i]}
    for pc in live:
        symbols.update(events[pc]["claim"])
    # A symbol can require a definition whose proof occurrence was never cited.
    # Definition operands are older, so one descending pass closes the signature.
    for n in sorted(definitions, reverse=True):
        if n in symbols:
            symbols.update(definitions[n])
    return {
        "command_occurrences": sorted(live),
        "snapshot_slots": sorted(granted),
        "definitions": sorted(symbols.intersection(definitions)),
        "uses_unset": default_used,
    }, symbols


def write_modules(out, data, only_root, *, write_context=write_challenge):
    header, slots, events, symbols, definitions, info = data
    root = info["root"]
    if only_root:
        support, symbols = support_manifest(events, slots, definitions)
        live = set(support["command_occurrences"])
        granted = support["snapshot_slots"]
        default_used = support["uses_unset"]
        (out / "support.json").write_text(json.dumps(support, separators=(",", ":")) + "\n")
    else:
        live = {e["pc"] for e in events if e["op"] != "OPAQUE"}
        granted = range(len(slots))
        default_used = True
    write_context(out / "Challenge.dk", header, slots, symbols, granted)

    def sym(n):
        return symbol_name(n, header[0])

    # The separately checked context supplies grant names. Every theorem in
    # Solution has a body. Earlier commands may mention not-yet-issued names
    # by projection or reflexivity, so arrange the fresh vocabulary first.
    cells = {i: (f"Challenge.h{i}", ["seed", i], c) for i, c in enumerate(slots)}
    last = None
    with (out / "Solution.dk").open("x") as f:
        for n in sorted(s for s in symbols if s > header[0]):
            if n in definitions:
                operands = " ".join(sym(i) for i in definitions[n])
                print(f"def s{n} : MmEquality.Op := MmEquality.compose {operands}.", file=f)
            else:
                print(f"s{n} : MmEquality.Op.", file=f)
        zero = [0, 0, 0, 0]
        if default_used:
            print(
                f"thm unset : {holds(zero, sym)} := MmEquality.proj1 MmEquality.first MmEquality.first.",
                file=f,
            )
        for event in events:
            pc, op, args = event["pc"], event["op"], event["args"]
            if op == "OPAQUE":
                continue
            if args[-1] != event["dest"]:
                raise ValueError("changed destination occurrence")
            parents = (
                [cells.get(i, ("unset", ["unset"], zero)) for i in args[:-1]]
                if op in ("SUB1", "SUB2")
                else []
            )
            if event["parents"] != [origin for _, origin, _ in parents]:
                raise ValueError("proof cites a different native slot occurrence")
            if parents:
                main, left, right, result = [p[2] for p in parents]
                parameters = [*main, left[0], right[0], result[0], left[2], left[3]]
                body = f"MmEquality.{op.lower()} " + " ".join(
                    [*(sym(n) for n in parameters), *(p[0] for p in parents)]
                )
            elif op == "DEF":
                body = "MmEquality.definition " + " ".join(sym(n) for n in args[1:4])
            else:
                body = f"MmEquality.{op.lower()} " + " ".join(sym(n) for n in args[:-1])
            last = (f"p{pc}", ["at", pc], event["claim"])
            if pc in live:
                print(f"thm {last[0]} : {holds(last[2], sym)} := {body}.", file=f)
            cells[args[-1]] = last
        if last is None or last[2] != root:
            raise ValueError("deliverable must be the last established theorem")
        print(f"thm delivered : {holds(root, sym)} := {last[0]}.", file=f)
    return info["verdict"], tuple(root)


def native_check(dk, source, directory, must_accept=True):
    with (directory / (source + ".log")).open("w") as log:
        proc = subprocess.run(
            [dk, "check", "-e", source],
            cwd=directory,
            stdout=log,
            stderr=subprocess.STDOUT,
            check=False,
        )
    if (must_accept and proc.returncode != 0) or (not must_accept and proc.returncode != 255):
        raise ValueError(
            f"unexpected Dedukti status {proc.returncode} for {source}: "
            + (directory / (source + ".log")).read_text()[-1200:]
        )


def primitive(claim):
    o, f, x, y = claim
    if o == x and f == 0:
        return "proj1", [x, y]
    if o == y and f == 1:
        return "proj2", [x, y]
    if o == f and (x, y) == (0, 1):
        return "refl", [o]
    return None


def check_grant_controls(dk, sliced, data):
    header, slots, *_ = data
    support = json.loads((sliced / "support.json").read_text())
    used = support["snapshot_slots"]
    justified = {i: proof for i in used if (proof := primitive(slots[i])) is not None}
    support["discharged_slots"] = sorted(justified)
    paths = (sliced / "Challenge.dk").read_text().splitlines()

    def sym(n):
        return symbol_name(n, header[0], local=True)

    if justified:
        weaker = sliced / "discharged"
        weaker.mkdir()
        shutil.copyfile(sliced / "MmEquality.dk", weaker / "MmEquality.dk")
        shutil.copyfile(sliced / "MmEquality.dko", weaker / "MmEquality.dko")
        shutil.copyfile(sliced / "Solution.dk", weaker / "Solution.dk")
        with (weaker / "Challenge.dk").open("x") as f:
            for line in paths:
                if line.startswith("h") and (i := int(line.split()[0][1:])) in justified:
                    rule, args = justified[i]
                    line = (
                        f"thm {line[:-1]} := MmEquality.{rule} "
                        + " ".join(sym(n) for n in args)
                        + "."
                    )
                print(line, file=f)
        native_check(dk, "Challenge.dk", weaker)
        native_check(dk, "Solution.dk", weaker)
    (sliced / "support.json").write_text(json.dumps(support, separators=(",", ":")) + "\n")
    with tempfile.TemporaryDirectory(dir=sliced) as scratch:
        tmp = Path(scratch)
        # Keep the declared type of symmetry and reverse the proof direction.
        lib = (HERE / "MmEquality.dk").read_text()
        proper = "e (z => eq z a) (identical a)"
        if lib.count(proper) != 1:
            raise ValueError("could not identify the equality eliminator control")
        (tmp / "WrongDirection.dk").write_text(lib.replace(proper, "e"))
        native_check(dk, "WrongDirection.dk", tmp, must_accept=False)
        if used:
            missing = used[-1]
            shutil.copyfile(sliced / "MmEquality.dk", tmp / "MmEquality.dk")
            shutil.copyfile(sliced / "MmEquality.dko", tmp / "MmEquality.dko")
            (tmp / "Challenge.dk").write_text(
                "\n".join(l for l in paths if not l.startswith(f"h{missing} :")) + "\n"
            )
            shutil.copyfile(sliced / "Solution.dk", tmp / "Solution.dk")
            native_check(dk, "Challenge.dk", tmp)
            native_check(dk, "Solution.dk", tmp, must_accept=False)
            if f"h{missing}" not in (tmp / "Solution.dk.log").read_text():
                raise ValueError("missing-grant control failed for another reason")


def _check_journal(dk, source, journal, out, *, challenge=None, upstream=None, trace=None):
    out.mkdir(parents=True, exist_ok=True)
    data = submission(source, journal)
    # Check every submitted command before any deletion. The second checker
    # starts with a context containing exactly the cited grant occurrences.
    for directory, only_root in [(out, False), (out / "root-slice", True)]:
        directory.mkdir(exist_ok=True)
        shutil.copyfile(HERE / "MmEquality.dk", directory / "MmEquality.dk")
        result = write_modules(directory, data, only_root)
        for name in ("MmEquality.dk", "Challenge.dk", "Solution.dk"):
            native_check(dk, name, directory)
    check_grant_controls(dk, out / "root-slice", data)
    if challenge is not None:
        from check_micromath_declarations import check_registered

        check_registered(
            dk,
            challenge,
            upstream or WORKSPACE / "repos/Micromath",
            data,
            out / "builder-theory",
            trace=trace,
        )
    return result


def check_journal(dk, source, journal, out, *, challenge=None, upstream=None, trace=None):
    out.parent.mkdir(parents=True, exist_ok=True)
    if out.exists() and (not out.is_dir() or any(out.iterdir())):
        raise FileExistsError(out)
    with tempfile.TemporaryDirectory(dir=out.parent) as work:
        issued = Path(work) / "checked"
        result = _check_journal(
            dk, source, journal, issued, challenge=challenge, upstream=upstream, trace=trace
        )
        issued.rename(out)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("challenge", type=Path)
    parser.add_argument("proof", type=Path)
    parser.add_argument("--dk", default="dk")
    parser.add_argument(
        "--declarations", type=Path, help="previously captured registered builder trace"
    )
    parser.add_argument("--upstream", type=Path, default=WORKSPACE / "repos/Micromath")
    parser.add_argument(
        "--cetta", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta"
    )
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    from check_micromath_native import compile_adapter, decode

    args.output.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=args.output.parent) as work:
        work = Path(work)
        challenge, proof = freeze_inputs(work, args.challenge, args.proof)
        adapter = compile_adapter(args.upstream.resolve(), work / "reader")
        source = work / "source.wire"
        decode(adapter, challenge, proof, source)
        verdict = replay_wire(args.cetta, source, work / "journal")
        if (
            check_journal(
                args.dk,
                source,
                work / "journal",
                args.output,
                challenge=challenge,
                upstream=args.upstream,
                trace=args.declarations,
            )
            != verdict
        ):
            raise ValueError("receivers disagree")
        print(verdict)


if __name__ == "__main__":
    main()
