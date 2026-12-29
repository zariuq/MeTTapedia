#!/usr/bin/env python3
"""Replay the captured corpus questions against their original source selections."""

import argparse
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys


PACKAGE = Path(__file__).resolve().parents[1]


def inspect_refusal(binary, prefix, event):
    """Ask the whole frontier and the projection at the requested type."""
    from guest_derivations import forms, display

    [goal] = forms(event["question"])
    body = goal[2] if goal[0] == "under" else goal
    head, sorts, subject, op, _ = body
    if head != "prove" or op != "~>":
        raise ValueError(f"unhandled refusal {body[0]} {op}")
    start = sorts[1] if isinstance(sorts, tuple) and sorts[0] == "sorts" else sorts
    for key, ty in [("outgoing", start), ("successors", sorts)]:
        question = key, ty, subject
        if goal[0] == "under":
            question = "under", goal[1], question
        command = [binary, "--lang", "tcalc", "--profile", event["profile"], "/dev/stdin"]
        proc = subprocess.run(command, input=prefix + display(question) + "\n",
                              text=True, capture_output=True, check=True)
        event[key] = proc.stdout.splitlines()


def batches(args):
    sys.path.insert(0, str(args.cetta / "tests/tcalc"))
    from check_transform_corpus import entry_point
    roots = {"module": args.gslt / "module", "fixtures": args.cetta / "tests/tcalc"}
    source_paths = {f"{tag}/{file.relative_to(root)}": file
                    for tag, root in roots.items() for file in sorted(root.rglob("*.module"))}
    with (args.corpus / "coverage.tsv").open() as stream:
        readings = list(csv.DictReader(stream, delimiter="\t"))
    files = set(x["source"] for x in readings)
    if files != set(source_paths):
        raise ValueError(f"Different input population: {sorted(files ^ set(source_paths))}")
    selections = {(x["source"], x["theory"]): x for x in readings}
    if len(selections) != len(readings):
        raise ValueError("duplicate selection")
    seen = set()
    for path in sorted(args.corpus.rglob("*.answers.jsonl")):
        name = path.parent.relative_to(args.corpus).as_posix()
        if name.split("/")[0] not in roots:
            continue
        events = [json.loads(row) for row in path.read_text().splitlines()]
        if not events:
            raise ValueError(f"missing answers for {name}")
        key = name, events[0]["theory"]
        if key in seen or key not in selections:
            raise ValueError(f"unexpected selection {key}")
        seen.add(key)
        selected = selections[key]
        source = source_paths[name]
        file, selector, notation = entry_point(args.gslt, name, source, key[1])
        ids = set()
        expected = set()
        base = path.name.split(".")[0]
        program = (path.parent / f"{base}.tcalc").read_text()
        for event in events:
            if (event["source"], event["theory"]) != key or event["application"] != selected["interpreted_in"]:
                raise ValueError(f"changed selection {key}")
            ident = event["case"], event["kind"], event["profile"]
            test = path.parent / event["input"]
            if ident in ids or not test.read_text().endswith("\n" + event["question"] + "\n"):
                raise ValueError(f"duplicate or mismatched native event in {name}: {ident}")
            ids.add(ident)
            expected.add(test.name)
            body = test.read_text()
            if not body.startswith(program):
                raise ValueError(f"source program changed before the request in {test.name}")
            event["facts"] = body[len(program):-len(event["question"]) - 1].strip()
            if (not args.only or re.search(args.only, name)) and any(
                    re.match(r"^\((?:conditional-)?proof refused ", line) for line in event["trace"]):
                inspect_refusal(args.binary, body[:-len(event["question"]) - 1], event)
        inputs = {x.name for x in path.parent.glob(f"{base}.*.*.tcalc")}
        if expected != inputs:
            raise ValueError(f"missing or surplus observations of {key}: {sorted(inputs ^ expected)}")
        actual = [r["case"] for r in events if r["kind"] in {"question", "sequent"}]
        if actual != list(range(len(selected["observation"].split(",")))):
            raise ValueError(f"missing primary observation of {key}")
        if args.only and not re.search(args.only, name):
            continue
        yield dict(file=str(file), theory=selector, notation=notation, providers="relations",
                   library=list(map(str, [source.parent, roots["module"], args.gslt / "examples",
                                          *args.library])), events=events)
    needed = {key for key, row in selections.items() if row["result"] != "refusal"}
    if seen != needed:
        raise ValueError(f"missing or surplus answer files: {sorted(needed ^ seen)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("corpus", type=Path)
    parser.add_argument("work", type=Path)
    parser.add_argument("--cetta", type=Path, required=True, help="CeTTa source checkout")
    parser.add_argument("--binary", type=Path)
    parser.add_argument("--gslt", type=Path, default=PACKAGE.parents[1] / "metta/gslt")
    parser.add_argument("--library", type=Path, action="append", default=[])
    parser.add_argument("--checker", type=Path, default=PACKAGE / ".lake/build/bin/gsltReplayCorpus")
    parser.add_argument("--jobs", type=int, default=1, help="independent reader processes")
    parser.add_argument("--prepare", action="store_true", help="only check and assemble the inputs")
    parser.add_argument("--only", help="run a diagnostic subset")
    args = parser.parse_args()
    args.library = [p.resolve(strict=True) for p in args.library]
    args.cetta = args.cetta.resolve(strict=True)
    args.gslt = args.gslt.resolve(strict=True)
    args.work.mkdir(exist_ok=True, parents=True)
    binary = args.binary = (args.binary or args.cetta / "cetta").resolve(strict=True)
    identity = hashlib.sha256(binary.read_bytes()).hexdigest()
    tasks = list(batches(args))
    tasks.sort(key=lambda t: Path(t["file"]).stat().st_size)
    if not tasks:
        parser.error("no inputs")
    index = []
    requests = args.work / "requests.jsonl"
    with requests.open("w") as stream:
        for t in tasks:
            for e in t["events"]:
                e["entry"] = len(index)
                index.append(e)
            print(json.dumps(t, ensure_ascii=False), file=stream)
    print(f"{len(tasks)} source selections, {len(index)} observations", flush=True)
    if args.prepare:
        return 0
    env = dict(os.environ, CETTA_ROOT=str(args.cetta), CETTA_BIN=str(binary))
    outputs = args.work / "verdicts.jsonl"
    if args.jobs < 1:
        parser.error("--jobs must be positive")

    def replay(column):
        inputs = requests
        results = outputs
        work = tasks[column::args.jobs]
        if args.jobs > 1:
            inputs = args.work / f"requests-{column}.jsonl"
            results = args.work / f"verdicts-{column}.jsonl"
            with inputs.open("w") as chunk:
                for t in work:
                    print(json.dumps(t, ensure_ascii=False), file=chunk)
        with results.open("w") as out:
            proc = subprocess.run([args.checker, inputs], env=env, stdout=out)
        records = [json.loads(line) for line in results.read_text().splitlines()]
        expected = [e["entry"] for t in work for e in t["events"]]
        if [r["entry"] for r in records] != expected:
            raise ValueError(f"mismatched replay in {results.name}")
        return proc.returncode, records

    with ThreadPoolExecutor(args.jobs) as pool:
        chunks = list(pool.map(replay, range(min(len(tasks), args.jobs))))
    if args.jobs > 1:
        rows = [r for _, chunk in chunks for r in chunk]
        with outputs.open("w") as out:
            for r in sorted(rows, key=lambda x: x["entry"]):
                print(json.dumps(r, ensure_ascii=False), file=out)
    if identity != hashlib.sha256(binary.read_bytes()).hexdigest():
        raise ValueError("CeTTa changed during replay")
    records = [json.loads(line) for line in outputs.read_text().splitlines()]
    if [v["entry"] for v in records] != list(range(len(index))):
        raise ValueError("missing, reordered, duplicated or surplus answers")
    with (args.work / "replay.tsv").open("w") as log:
        rows = csv.writer(log, delimiter="\t", lineterminator="\n")
        rows.writerow(["source", "theory", "case", "kind", "profile", "result", "lines", "reason"])
        for event, verdict in zip(index, records, strict=True):
            rows.writerow([event[k] for k in ("source", "theory", "case", "kind", "profile")] +
                          [verdict[k] for k in ("result", "lines", "reason")])
    totals = Counter(v["result"] for v in records)
    print(dict(totals))
    return int(any(status for status, _ in chunks) or totals["open"] != 0)


if __name__ == "__main__":
    raise SystemExit(main())
