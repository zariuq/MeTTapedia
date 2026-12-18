"""Reopen the original Micromath builder theory inside a fresh Dedukti process."""

import hashlib
import json
import shutil
import subprocess
import sys
import tempfile
from pathlib import Path

from capture_micromath_decl_provenance import (
    parse_umd,
    reconcile_trace_file,
    replay_json_events,
)

HERE = Path(__file__).resolve().parent
# Each challenge identifies both the stock binary manifest and the observed
# kernel calls which built it. Metadata labels do not license a definition.
PROFILES = {
    "76e2d082aab75f7f7b53da63c9c18f33eb34e37c4e4d7ae36685dd9fe5534c90": (
        "cantor-default",
        "1075b1023b9ba307f18c181c7e8d71b757decc8b6dda2219eee02ff05b3847b1",
    ),
    "563b82b2a4322f76033d99225ab8b1525993abab493852ccfec855bd2d1b8d2c": (
        "cantor-finitary",
        "67cbb43007d68ae225155edac0f40783f5203a7f16f255e86eb7cc1e903405ea",
    ),
    "7e96555595c81b8c362ca96f90d4797548b2b5d85e0dc7f9b1a9500361e5831e": (
        "cantor-finitary",
        "c0e30034fb6035301bbefc5af7aebc63120b5d4e1dead4d7f8652a674d545532",
    ),
    # Upstream main d871177 (2026-12-03): the stock challenge and its declaration
    # history, captured by capture_micromath_decl_provenance.py from a clean
    # `git archive d871177` built with upstream's Makefile, and reproduced from a
    # second checkout of the same commit.
    "521f842dcba74ba258ff3a649daf83245c5dfc2e90158ed63e6796a2ca9e8107": (
        "cantor-default",
        "4943a3ef8f0f65ff67dd5e26ac642c39f9b97f49b5cda5ef283ed430591c464c",
    ),
}


def recorded(challenge, trace, profile):
    doc = json.loads(trace.read_text())
    events = [
        {k: v for k, v in row.items() if not k.startswith("metadata_")} for row in doc["events"]
    ]
    normalized = json.dumps(events, sort_keys=True, separators=(",", ":")).encode()
    if doc["case"] != profile[0] or hashlib.sha256(normalized).hexdigest() != profile[1]:
        raise ValueError("declaration events differ from the registered builder history")
    reconcile_trace_file(trace, challenge, strict_sha256=True)
    umd = parse_umd(challenge)
    state = replay_json_events(events, slot_count=len(umd["slots"]))
    return umd, state


def write_recorded(path, header, slots, symbols, needed, state):
    from check_micromath_dedukti import holds, symbol_name

    def sym(n):
        return symbol_name(n, header[0], local=True)

    live = {n for n in symbols if n <= header[0]}
    for n in range(header[0], 1, -1):
        declaration = state["symbols"][n]
        if n in live and declaration["kind"] == "define":
            live.update(declaration["operands"])
    grants = []
    with path.open("x") as f:
        for n in sorted(live - {0, 1}):
            declaration = state["symbols"][n]
            if declaration["kind"] == "define":
                args = " ".join(sym(v) for v in declaration["operands"])
                print(f"def s{n} : MmEquality.Op := MmEquality.compose {args}.", file=f)
            elif declaration["kind"] == "opaque":
                print(f"s{n} : MmEquality.Op.", file=f)
            else:
                raise ValueError("unexpected builder symbol declaration")
        for i in sorted(needed):
            c = slots[i]
            name = f"h{i} : {holds(c, sym)}"
            entry = state["final_slots"][i]
            if c != entry["body"]:
                raise ValueError("source grant does not match the recorded slot contents")
            if entry["kind"] == "grant":
                print(name + ".", file=f)
                grants.append(i)
            elif entry["kind"] == "define":
                args = " ".join(map(sym, c[1:]))
                print(f"thm {name} := MmEquality.definition {args}.", file=f)
            elif entry["kind"] == "zero_unwritten":
                print(f"thm {name} := MmEquality.proj1 MmEquality.first MmEquality.first.", file=f)
            else:
                raise ValueError("unhandled builder inference; a derived row needs a proof body")
    return grants


def check_registered(dk, challenge, upstream, data, out, *, trace=None):
    """Supply authority exclusively from an independently registered builder and challenge."""
    from check_micromath_dedukti import native_check, write_modules

    chash = hashlib.sha256(challenge.read_bytes()).hexdigest()
    profile = PROFILES.get(chash)
    if profile is None:
        if trace is not None:
            raise ValueError("no registered builder for this challenge")
        return None
    out.mkdir()
    if trace is None:
        capture = out / "capture"
        with (out / "capture.log").open("w") as log:
            subprocess.run(
                [
                    sys.executable,
                    HERE / "capture_micromath_decl_provenance.py",
                    "capture",
                    "--case",
                    profile[0],
                    "--upstream",
                    upstream,
                    "--out-dir",
                    capture,
                ],
                check=True,
                stdout=log,
                stderr=subprocess.STDOUT,
            )
        trace = capture / (profile[0].replace("-", "_") + ".decl_provenance.json")
    umd, state = recorded(challenge, trace, profile)
    header, slots, *_ = data
    roles = umd["roles"]
    if (
        header
        != [
            umd["last_const"],
            len(umd["slots"]),
            roles["truth"],
            roles["falsity"],
            roles["challenge"],
        ]
        or slots != umd["slots"]
    ):
        raise ValueError("the wire and the registered challenge differ")
    summaries = {}
    for name in ("full", "root"):
        target = out / name
        target.mkdir()
        shutil.copyfile(HERE / "MmEquality.dk", target / "MmEquality.dk")

        def context(path, header, slots, symbols, granted, mode=name):
            ids = write_recorded(path, header, slots, symbols, granted, state)
            summaries[mode] = {
                "grant_slots": ids,
                "grant_names": [umd["thm_ids"].get(i) for i in ids],
            }

        write_modules(target, data, name == "root", write_context=context)
        for file in ("MmEquality.dk", "Challenge.dk", "Solution.dk"):
            native_check(dk, file, target)
    # A reached declaration can have an equation shaped like a definition
    # while the original builder admitted it through the axiom interface.
    essential = next(i for i in summaries["root"]["grant_slots"] if slots[i][0] > max(slots[i][1:]))
    with tempfile.TemporaryDirectory(dir=out) as d:
        d = Path(d)
        target = out / "root"
        for name in ("MmEquality.dk", "MmEquality.dko", "Solution.dk"):
            shutil.copyfile(target / name, d / name)
        text = (target / "Challenge.dk").read_text()
        decl = next(l for l in text.splitlines() if l.startswith(f"h{essential} :"))
        args = " ".join(symbol_name_for(v) for v in slots[essential][1:])
        (d / "Challenge.dk").write_text(
            text.replace(decl, f"thm {decl[:-1]} := MmEquality.definition {args}.")
        )
        native_check(dk, "Challenge.dk", d, must_accept=False)
    summaries.update(
        challenge_sha256=chash, events_sha256=profile[1], refused_false_definition=essential
    )
    (out / "authority.json").write_text(json.dumps(summaries, indent=2) + "\n")
    return summaries


def symbol_name_for(n):
    return ("MmEquality.first", "MmEquality.second")[n] if n < 2 else f"s{n}"
