#!/usr/bin/env python3
"""Reproducible trusted declaration provenance for stock Micromath UMD snapshots.

Captures actual stock kernel calls (init, load_theorems, new_node_opaque,
new_node_def, _set_thm, rule_proj1, rule_proj2, rule_refl, rule_substitute1,
rule_substitute2) from unmodified upstream Micromath build-axioms and
definitions/build-cantor-bernstein-challenge via linker --wrap interception,
without classifying declarations by tuple shape or snapshot metadata.

Replays the chronological declaration history from scratch, tracks slot
addresses, write epochs, overwrites, and frontier progression, and reconciles
the resulting state against independently supplied UMD snapshots.
"""

from __future__ import annotations

import argparse
import copy
import hashlib
import json
import os
from pathlib import Path
import shlex
import struct
import subprocess
import sys
import tempfile


HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
WRAP_SRC = HERE / "decl_provenance_wrap.c"
SCHEMA_VERSION = "micromath-decl-provenance-v1"

WRAP_SYMBOLS = (
    "init",
    "load_theorems",
    "new_node_opaque",
    "new_node_def",
    "_set_thm",
    "rule_proj1",
    "rule_proj2",
    "rule_refl",
    "rule_substitute1",
    "rule_substitute2",
)

BUILD_AXIOMS_SRCS = (
    "kernel.c",
    "axiom-declarations.c",
    "axioms.c",
    "theorem-dump.c",
    "snapshot.c",
    "build-axioms.c",
)

BUILD_CB_SRCS = (
    "kernel.c",
    "theorem-dump.c",
    "snapshot.c",
    "definitions/definition.c",
    "definitions/auxiliary.c",
    "definitions/functions.c",
    "definitions/cantor-bernstein.c",
    "definitions/set-theory.c",
    "definitions/arithmetic.c",
    "definitions/numerals.c",
    "definitions/pairs.c",
    "definitions/rationals.c",
    "definitions/build-cantor-bernstein-challenge.c",
)

CASES = {
    "cantor-default": [],
    "cantor-finitary": ["--fragment", "finitary"],
}


class ProvenanceError(ValueError):
    """Raised when trace replay or UMD reconciliation fails."""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def parse_umd(path: Path) -> dict:
    data = path.read_bytes()
    if len(data) < 24 or data[:8] not in (b"MLMETA\x00\x04", b"MiMATH\x00\x04"):
        raise ProvenanceError(f"{path.name}: not a v4 Micromath UMD snapshot")
    last_const, n_slots = struct.unpack_from("<QQ", data, 8)
    slots_end = 24 + 32 * n_slots
    if len(data) < slots_end + 32:
        raise ProvenanceError(f"{path.name}: truncated slot or role section")
    slots = [
        list(struct.unpack_from("<4Q", data, 24 + 32 * i))
        for i in range(n_slots)
    ]
    roles = struct.unpack_from("<3Q", data, slots_end)
    meta_len, = struct.unpack_from("<Q", data, slots_end + 24)
    meta_start = slots_end + 32
    if meta_start + meta_len != len(data):
        raise ProvenanceError(
            f"{path.name}: metadata length mismatch ({meta_start + meta_len} != {len(data)})"
        )
    meta = data[meta_start:]
    sym_ids: dict[int, str] = {}
    thm_ids: dict[int, str] = {}
    if meta_len > 0:
        mpos = 0

        def ru64() -> int:
            nonlocal mpos
            if mpos + 8 > meta_len:
                raise ProvenanceError(f"{path.name}: truncated metadata u64")
            val, = struct.unpack_from("<Q", meta, mpos)
            mpos += 8
            return val

        def rentry() -> tuple[int, str]:
            nonlocal mpos
            val = ru64()
            slen = ru64()
            if mpos + slen > meta_len:
                raise ProvenanceError(f"{path.name}: truncated metadata string")
            text = meta[mpos : mpos + slen].decode("utf-8", errors="replace")
            mpos += slen
            return val, text

        for _ in range(ru64()):
            rentry()  # names
        for _ in range(ru64()):
            rentry()  # infix
        for _ in range(ru64()):
            rentry()  # properties
        for _ in range(ru64()):
            ru64()
            if mpos + 2 > meta_len:
                raise ProvenanceError(f"{path.name}: truncated syntax entry")
            mpos += 2
        for _ in range(ru64()):
            val, key = rentry()
            sym_ids[val] = key
        for _ in range(ru64()):
            val, key = rentry()
            thm_ids[val] = key
        if mpos != meta_len:
            raise ProvenanceError(
                f"{path.name}: unconsumed metadata bytes ({mpos} != {meta_len})"
            )

    return {
        "last_const": last_const,
        "slots": slots,
        "roles": {"truth": roles[0], "falsity": roles[1], "challenge": roles[2]},
        "meta_bytes": meta_len,
        "sym_ids": sym_ids,
        "thm_ids": thm_ids,
    }


def write_umd(path: Path, last_const: int, slots: list[list[int]], roles: dict, meta: bytes = b"") -> None:
    # Upstream's current header; parse_umd also reads the earlier spelling MLMETA.
    out = bytearray(b"MiMATH\x00\x04")
    out += struct.pack("<QQ", last_const, len(slots))
    for body in slots:
        out += struct.pack("<4Q", *body)
    out += struct.pack("<3Q", roles["truth"], roles["falsity"], roles["challenge"])
    out += struct.pack("<Q", len(meta))
    out += meta
    path.write_bytes(bytes(out))


def compile_binary(
    upstream: Path,
    sources: tuple[str, ...],
    output: Path,
    *,
    wrapped: bool,
    extra_sources: tuple[Path, ...] = (),
) -> None:
    cc = shlex.split(os.environ.get("CC", "cc"))
    cmd = [
        *cc,
        "-O2",
        "-std=gnu11",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I",
        str(upstream),
        *(str(upstream / s) for s in sources),
        *(str(p) for p in extra_sources),
    ]
    if wrapped:
        cmd.append(str(WRAP_SRC))
        cmd.extend(f"-Wl,--wrap={sym}" for sym in WRAP_SYMBOLS)
    cmd.extend(["-o", str(output)])
    subprocess.run(cmd, check=True)


def parse_raw_trace(path: Path) -> tuple[str, list[tuple[str, list[int]]]]:
    lines = path.read_text(encoding="utf-8").splitlines()
    if not lines or not lines[0].startswith("PHASE "):
        raise ProvenanceError(f"{path.name}: missing PHASE header")
    phase = lines[0].split(" ", 1)[1].strip()
    records: list[tuple[str, list[int]]] = []
    for lineno, line in enumerate(lines[1:], start=2):
        parts = line.split()
        if not parts:
            continue
        tag = parts[0]
        try:
            nums = [int(tok) for tok in parts[1:]]
        except ValueError as exc:
            raise ProvenanceError(f"{path.name}:{lineno}: non-integer field") from exc
        records.append((tag, nums))
    return phase, records


def _apply_kernel_event(
    *,
    frontier: int,
    slot_bodies: dict[int, list[int]],
    slot_epochs: dict[int, int],
    slot_event_idx: dict[int, int],
    slot_kinds: dict[int, str],
    symbols: list[dict],
    events: list[dict],
    event: dict,
    expected_prev: list[int] | None = None,
) -> int:
    """Validate and apply one chronological declaration event to replay state."""
    kind = event["kind"]
    idx = len(events)

    def check_slot_write(slot: int, body: list[int], final_kind: str) -> tuple[int, bool, int | None, list[int]]:
        prev_body = slot_bodies.get(slot, [0, 0, 0, 0])
        if expected_prev is not None and prev_body != expected_prev:
            raise ProvenanceError(
                f"event {idx} ({kind}) slot {slot}: pre-write mismatch {prev_body} != {expected_prev}"
            )
        prev_epoch = slot_epochs.get(slot, 0)
        prev_ev = slot_event_idx.get(slot)
        overwrote = prev_epoch > 0
        next_epoch = prev_epoch + 1
        slot_bodies[slot] = list(body)
        slot_epochs[slot] = next_epoch
        slot_event_idx[slot] = idx
        slot_kinds[slot] = final_kind
        return next_epoch, overwrote, prev_ev, list(prev_body)

    if kind == "opaque":
        sym = event["symbol"]
        if sym != frontier + 1:
            raise ProvenanceError(f"event {idx} opaque: expected symbol {frontier + 1}, got {sym}")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": "opaque",
            "frontier_before": frontier,
            "frontier_after": sym,
            "symbol": sym,
        }
        symbols.append({"symbol": sym, "kind": "opaque", "event_index": idx})
        events.append(ev)
        return sym

    if kind == "define":
        sym = event["symbol"]
        f, x, y = event["operands"]
        slot = event["slot"]
        if sym != frontier + 1:
            raise ProvenanceError(f"event {idx} define: expected symbol {frontier + 1}, got {sym}")
        if f > frontier or x > frontier or y > frontier:
            raise ProvenanceError(
                f"event {idx} define: operands {(f, x, y)} exceed frontier {frontier}"
            )
        body = [sym, f, x, y]
        if "body" in event and event["body"] != body:
            raise ProvenanceError(f"event {idx} define: body {event['body']} != {body}")
        epoch, overwrote, prev_ev, prev_body = check_slot_write(slot, body, "define")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": "define",
            "frontier_before": frontier,
            "frontier_after": sym,
            "symbol": sym,
            "slot": slot,
            "write_epoch": epoch,
            "overwrote": overwrote,
            "previous_event_index": prev_ev,
            "previous_body": prev_body if overwrote else None,
            "operands": [f, x, y],
            "body": body,
        }
        symbols.append(
            {
                "symbol": sym,
                "kind": "define",
                "event_index": idx,
                "slot": slot,
                "operands": [f, x, y],
            }
        )
        events.append(ev)
        return sym

    if kind == "grant":
        out, f, x, y = event["body"]
        slot = event["slot"]
        if max(out, f, x, y) > frontier:
            raise ProvenanceError(
                f"event {idx} grant: body {(out, f, x, y)} exceeds frontier {frontier}"
            )
        epoch, overwrote, prev_ev, prev_body = check_slot_write(slot, [out, f, x, y], "grant")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": "grant",
            "frontier_before": frontier,
            "frontier_after": frontier,
            "slot": slot,
            "write_epoch": epoch,
            "overwrote": overwrote,
            "previous_event_index": prev_ev,
            "previous_body": prev_body if overwrote else None,
            "body": [out, f, x, y],
        }
        events.append(ev)
        return frontier

    if kind in ("proj1", "proj2"):
        x, y = event["operands"]
        slot = event["slot"]
        body = [x, 0, x, y] if kind == "proj1" else [y, 1, x, y]
        if "body" in event and event["body"] != body:
            raise ProvenanceError(f"event {idx} {kind}: body {event['body']} != {body}")
        epoch, overwrote, prev_ev, prev_body = check_slot_write(slot, body, "derived")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": kind,
            "frontier_before": frontier,
            "frontier_after": frontier,
            "slot": slot,
            "write_epoch": epoch,
            "overwrote": overwrote,
            "previous_event_index": prev_ev,
            "previous_body": prev_body if overwrote else None,
            "operands": [x, y],
            "body": body,
        }
        events.append(ev)
        return frontier

    if kind == "refl":
        (a,) = event["operands"]
        slot = event["slot"]
        body = [a, a, 0, 1]
        if "body" in event and event["body"] != body:
            raise ProvenanceError(f"event {idx} refl: body {event['body']} != {body}")
        epoch, overwrote, prev_ev, prev_body = check_slot_write(slot, body, "derived")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": "refl",
            "frontier_before": frontier,
            "frontier_after": frontier,
            "slot": slot,
            "write_epoch": epoch,
            "overwrote": overwrote,
            "previous_event_index": prev_ev,
            "previous_body": prev_body if overwrote else None,
            "operands": [a],
            "body": body,
        }
        events.append(ev)
        return frontier

    if kind in ("sub1", "sub2"):
        m, u, v, x = event["parent_slots"]
        slot = event["slot"]
        bm = slot_bodies.get(m, [0, 0, 0, 0])
        bu = slot_bodies.get(u, [0, 0, 0, 0])
        bv = slot_bodies.get(v, [0, 0, 0, 0])
        bx = slot_bodies.get(x, [0, 0, 0, 0])
        if not (bu[1] == bm[2] and bv[1] == bm[3] and bv[2] == bu[2] and bv[3] == bu[3]):
            raise ProvenanceError(f"event {idx} {kind}: u/v mismatch ({bm}, {bu}, {bv})")
        if kind == "sub1":
            if not (bx[1] == bm[0] and bx[2] == bu[2] and bx[3] == bu[3]):
                raise ProvenanceError(f"event {idx} sub1: x mismatch ({bm}, {bu}, {bx})")
            body = [bx[0], bm[1], bu[0], bv[0]]
        else:
            if not (bx[1] == bm[1] and bx[2] == bu[0] and bx[3] == bv[0]):
                raise ProvenanceError(f"event {idx} sub2: x mismatch ({bm}, {bu}, {bv}, {bx})")
            body = [bx[0], bm[0], bu[2], bu[3]]
        if "body" in event and event["body"] != body:
            raise ProvenanceError(f"event {idx} {kind}: body {event['body']} != {body}")
        parent_epochs = [slot_epochs.get(s, 0) for s in (m, u, v, x)]
        parent_ev_ids = [slot_event_idx.get(s) for s in (m, u, v, x)]
        epoch, overwrote, prev_ev, prev_body = check_slot_write(slot, body, "derived")
        ev = {
            "index": idx,
            "phase": event["phase"],
            "kind": kind,
            "frontier_before": frontier,
            "frontier_after": frontier,
            "slot": slot,
            "write_epoch": epoch,
            "overwrote": overwrote,
            "previous_event_index": prev_ev,
            "previous_body": prev_body if overwrote else None,
            "parent_slots": [m, u, v, x],
            "parent_write_epochs": parent_epochs,
            "parent_event_indices": parent_ev_ids,
            "body": body,
        }
        events.append(ev)
        return frontier

    raise ProvenanceError(f"event {idx}: unknown event kind {kind!r}")


def replay_raw_phases(raw_phases: list[tuple[str, list[tuple[str, list[int]]]]]) -> dict:
    """Replay one or more consecutive wrapped-builder raw traces from INIT 1."""
    if not raw_phases:
        raise ProvenanceError("no raw traces supplied")

    frontier = 1
    slot_bodies: dict[int, list[int]] = {}
    slot_epochs: dict[int, int] = {}
    slot_event_idx: dict[int, int] = {}
    slot_kinds: dict[int, str] = {}
    symbols: list[dict] = [
        {"symbol": 0, "kind": "primitive_X", "event_index": None},
        {"symbol": 1, "kind": "primitive_Y", "event_index": None},
    ]
    events: list[dict] = []
    phase_counts: dict[str, int] = {}

    for phase_i, (phase, records) in enumerate(raw_phases):
        start_len = len(events)
        pos = 0
        if phase_i == 0:
            if not records or records[0][0] != "INIT" or records[0][1] != [1]:
                raise ProvenanceError(f"phase {phase!r} must begin with INIT 1")
            pos = 1
        else:
            if not records or records[0][0] != "LOAD" or len(records[0][1]) != 2:
                raise ProvenanceError(f"phase {phase!r} must begin with LOAD <lc> <used>")
            loaded_lc, loaded_used = records[0][1]
            if loaded_lc != frontier:
                raise ProvenanceError(
                    f"phase {phase!r} LOAD frontier {loaded_lc} != prior frontier {frontier}"
                )
            pos = 1
            seen_slots: dict[int, list[int]] = {}
            while pos < len(records) and records[pos][0] == "LOAD_SLOT":
                nums = records[pos][1]
                if len(nums) != 5:
                    raise ProvenanceError(f"phase {phase!r}: malformed LOAD_SLOT")
                seen_slots[nums[0]] = nums[1:]
                pos += 1
            if len(seen_slots) != loaded_used:
                raise ProvenanceError(
                    f"phase {phase!r}: LOAD_SLOT count {len(seen_slots)} != LOAD used {loaded_used}"
                )
            max_prev_nonzero = max(
                (t for t, b in slot_bodies.items() if b != [0, 0, 0, 0]),
                default=-1,
            ) + 1
            if loaded_used != max_prev_nonzero:
                raise ProvenanceError(
                    f"phase {phase!r}: LOAD used {loaded_used} != prior used {max_prev_nonzero}"
                )
            for t in range(loaded_used):
                expected = slot_bodies.get(t, [0, 0, 0, 0])
                actual = seen_slots.get(t)
                if actual != expected:
                    raise ProvenanceError(
                        f"phase {phase!r}: LOAD_SLOT {t} mismatch {actual} != {expected}"
                    )

        for tag, nums in records[pos:]:
            if tag in ("INIT", "LOAD", "LOAD_SLOT"):
                raise ProvenanceError(f"phase {phase!r}: unexpected mid-phase {tag}")
            if tag == "OPAQUE":
                lc_b, lc_a, sym = nums
                if lc_b != frontier or lc_a != sym:
                    raise ProvenanceError(f"phase {phase!r}: OPAQUE frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={"phase": phase, "kind": "opaque", "symbol": sym},
                )
            elif tag == "DEFINE":
                lc_b, lc_a, sym, f, x, y, slot, po, pf, px, py = nums
                if lc_b != frontier or lc_a != sym:
                    raise ProvenanceError(f"phase {phase!r}: DEFINE frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={
                        "phase": phase,
                        "kind": "define",
                        "symbol": sym,
                        "operands": [f, x, y],
                        "slot": slot,
                    },
                    expected_prev=[po, pf, px, py],
                )
            elif tag == "GRANT":
                lc_b, lc_a, out, f, x, y, slot, po, pf, px, py = nums
                if lc_b != frontier or lc_a != frontier:
                    raise ProvenanceError(f"phase {phase!r}: GRANT frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={"phase": phase, "kind": "grant", "body": [out, f, x, y], "slot": slot},
                    expected_prev=[po, pf, px, py],
                )
            elif tag in ("PROJ1", "PROJ2"):
                lc_b, lc_a, x, y, slot, po, pf, px, py = nums
                if lc_b != frontier or lc_a != frontier:
                    raise ProvenanceError(f"phase {phase!r}: {tag} frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={"phase": phase, "kind": tag.lower(), "operands": [x, y], "slot": slot},
                    expected_prev=[po, pf, px, py],
                )
            elif tag == "REFL":
                lc_b, lc_a, a, slot, po, pf, px, py = nums
                if lc_b != frontier or lc_a != frontier:
                    raise ProvenanceError(f"phase {phase!r}: REFL frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={"phase": phase, "kind": "refl", "operands": [a], "slot": slot},
                    expected_prev=[po, pf, px, py],
                )
            elif tag in ("SUB1", "SUB2"):
                lc_b, lc_a, m, u, v, x, slot, ro, rf, rx, ry, po, pf, px, py = nums
                if lc_b != frontier or lc_a != frontier:
                    raise ProvenanceError(f"phase {phase!r}: {tag} frontier mismatch {nums}")
                frontier = _apply_kernel_event(
                    frontier=frontier,
                    slot_bodies=slot_bodies,
                    slot_epochs=slot_epochs,
                    slot_event_idx=slot_event_idx,
                    slot_kinds=slot_kinds,
                    symbols=symbols,
                    events=events,
                    event={
                        "phase": phase,
                        "kind": tag.lower(),
                        "parent_slots": [m, u, v, x],
                        "slot": slot,
                        "body": [ro, rf, rx, ry],
                    },
                    expected_prev=[po, pf, px, py],
                )
            else:
                raise ProvenanceError(f"phase {phase!r}: unknown trace tag {tag!r}")

        phase_counts[phase] = len(events) - start_len

    return _finalize_replay(
        frontier=frontier,
        slot_bodies=slot_bodies,
        slot_epochs=slot_epochs,
        slot_event_idx=slot_event_idx,
        slot_kinds=slot_kinds,
        symbols=symbols,
        events=events,
        phase_counts=phase_counts,
    )


def _finalize_replay(
    *,
    frontier: int,
    slot_bodies: dict[int, list[int]],
    slot_epochs: dict[int, int],
    slot_event_idx: dict[int, int],
    slot_kinds: dict[int, str],
    symbols: list[dict],
    events: list[dict],
    phase_counts: dict[str, int],
    explicit_slot_count: int | None = None,
) -> dict:
    used = max((t for t, b in slot_bodies.items() if b != [0, 0, 0, 0]), default=-1) + 1
    slot_count = explicit_slot_count if explicit_slot_count is not None else used
    if slot_count < used:
        raise ProvenanceError(f"slot_count {slot_count} < highest non-zero slot + 1 ({used})")

    final_slots = []
    zero_unwritten = []
    for t in range(slot_count):
        body = slot_bodies.get(t, [0, 0, 0, 0])
        epoch = slot_epochs.get(t, 0)
        ev_idx = slot_event_idx.get(t)
        kind = slot_kinds.get(t, "zero_unwritten")
        if kind == "zero_unwritten":
            zero_unwritten.append(t)
        final_slots.append(
            {
                "slot": t,
                "kind": kind,
                "write_epoch": epoch,
                "event_index": ev_idx,
                "body": body,
            }
        )

    summary = {
        "total_events": len(events),
        "opaque_count": sum(1 for e in events if e["kind"] == "opaque"),
        "define_count": sum(1 for e in events if e["kind"] == "define"),
        "grant_count": sum(1 for e in events if e["kind"] == "grant"),
        "derived_count": sum(
            1 for e in events if e["kind"] in ("proj1", "proj2", "refl", "sub1", "sub2")
        ),
        "slot_overwrites": sum(1 for e in events if e.get("overwrote")),
        "phase_event_counts": phase_counts,
    }
    return {
        "frontier": frontier,
        "slot_count": slot_count,
        "zero_unwritten_slots": zero_unwritten,
        "events": events,
        "final_slots": final_slots,
        "symbols": symbols,
        "summary": summary,
    }


def replay_json_events(events_in: list[dict], slot_count: int) -> dict:
    """Independently re-replay serialized JSON events from scratch."""
    frontier = 1
    slot_bodies: dict[int, list[int]] = {}
    slot_epochs: dict[int, int] = {}
    slot_event_idx: dict[int, int] = {}
    slot_kinds: dict[int, str] = {}
    symbols: list[dict] = [
        {"symbol": 0, "kind": "primitive_X", "event_index": None},
        {"symbol": 1, "kind": "primitive_Y", "event_index": None},
    ]
    events: list[dict] = []
    phase_counts: dict[str, int] = {}
    for ev in events_in:
        if ev.get("index") != len(events):
            raise ProvenanceError(f"non-sequential event index {ev.get('index')} != {len(events)}")
        phase = ev["phase"]
        phase_counts[phase] = phase_counts.get(phase, 0) + 1
        frontier = _apply_kernel_event(
            frontier=frontier,
            slot_bodies=slot_bodies,
            slot_epochs=slot_epochs,
            slot_event_idx=slot_event_idx,
            slot_kinds=slot_kinds,
            symbols=symbols,
            events=events,
            event=ev,
        )
        # Ensure serialized event fields match exact replayed fields (ignoring metadata_* annotations)
        replayed = events[-1]
        for key, val in replayed.items():
            if ev.get(key) != val:
                raise ProvenanceError(
                    f"event {replayed['index']} field {key!r} mismatch: {ev.get(key)!r} != {val!r}"
                )
    return _finalize_replay(
        frontier=frontier,
        slot_bodies=slot_bodies,
        slot_epochs=slot_epochs,
        slot_event_idx=slot_event_idx,
        slot_kinds=slot_kinds,
        symbols=symbols,
        events=events,
        phase_counts=phase_counts,
        explicit_slot_count=slot_count,
    )


def reconcile_replay_with_umd(replayed: dict, umd: dict, *, expected_roles: dict | None = None) -> dict:
    """Reconcile a replayed declaration trace against an independently supplied UMD."""
    if umd["last_const"] != replayed["frontier"]:
        raise ProvenanceError(
            f"UMD last_const {umd['last_const']} != trace frontier {replayed['frontier']}"
        )
    for t, umd_body in enumerate(umd["slots"]):
        beyond = [v for v in umd_body if v > umd["last_const"]]
        if beyond:
            raise ProvenanceError(
                f"UMD slot {t} mentions symbol {beyond[0]} beyond last_const {umd['last_const']}"
            )
    written = replayed["slot_count"]
    if len(umd["slots"]) > written:
        raise ProvenanceError(
            f"UMD slot {written} holds {umd['slots'][written]}, but the builder wrote only {written} slots"
        )
    if len(umd["slots"]) < written:
        raise ProvenanceError(f"UMD has {len(umd['slots'])} slots, but the builder wrote {written}")
    for t, (umd_body, slot_entry) in enumerate(zip(umd["slots"], replayed["final_slots"])):
        if umd_body != slot_entry["body"]:
            if slot_entry["kind"] == "zero_unwritten":
                raise ProvenanceError(f"UMD slot {t} holds {umd_body}, but the builder never wrote slot {t}")
            raise ProvenanceError(
                f"UMD slot {t} body {umd_body} != trace body {slot_entry['body']}"
            )

    roles = umd["roles"]
    nonzero_roles = [v for v in (roles["truth"], roles["falsity"], roles["challenge"]) if v]
    for v in nonzero_roles:
        if v <= 1 or v > umd["last_const"]:
            raise ProvenanceError(f"UMD role symbol {v} out of range (2..{umd['last_const']})")
    if len(nonzero_roles) != len(set(nonzero_roles)):
        raise ProvenanceError(f"UMD role symbols are not pairwise distinct: {roles}")

    if expected_roles is not None and roles != expected_roles:
        raise ProvenanceError(f"UMD roles {roles} != pinned trace roles {expected_roles}")

    challenge = roles["challenge"]
    if challenge != 0:
        sym_entry = replayed["symbols"][challenge]
        if sym_entry["kind"] != "define":
            raise ProvenanceError(
                f"UMD challenge symbol {challenge} was not introduced by DEFINE (kind={sym_entry['kind']!r})"
            )
        # Ensure no later grant/event introduces a second equation claiming out == challenge
        # with definition_candidate shape (catches shadowed definitions in untrusted traces).
        def_events_for_challenge = [
            e["index"] for e in replayed["events"] if e["kind"] == "define" and e["symbol"] == challenge
        ]
        if len(def_events_for_challenge) != 1:
            raise ProvenanceError(
                f"challenge symbol {challenge} has {len(def_events_for_challenge)} define events"
            )

    # Non-authoritative metadata cross-check (pure audit; works even when metadata is stripped).
    grant_slots = sorted(s["slot"] for s in replayed["final_slots"] if s["kind"] == "grant")
    meta_axiom_slots = sorted(
        t for t, name in umd["thm_ids"].items() if name.startswith("axiom.")
    )
    return {
        "reconciled_slots": len(umd["slots"]),
        "reconciled_frontier": umd["last_const"],
        "roles": roles,
        "metadata_present": umd["meta_bytes"] > 0,
        "grant_slot_count": len(grant_slots),
        "metadata_axiom_slot_count": len(meta_axiom_slots),
        "grant_slots_equal_metadata_axioms": (
            grant_slots == meta_axiom_slots if umd["meta_bytes"] > 0 else None
        ),
    }


def annotate_with_metadata(replayed: dict, umd: dict) -> None:
    """Attach optional non-authoritative metadata labels without changing provenance."""
    sym_ids = umd["sym_ids"]
    thm_ids = umd["thm_ids"]
    for ev in replayed["events"]:
        if "symbol" in ev and ev["symbol"] in sym_ids:
            ev["metadata_symbol_id"] = sym_ids[ev["symbol"]]
        if "slot" in ev and ev["slot"] in thm_ids:
            ev["metadata_theorem_id"] = thm_ids[ev["slot"]]
    for entry in replayed["final_slots"]:
        if entry["slot"] in thm_ids:
            entry["metadata_theorem_id"] = thm_ids[entry["slot"]]
    for sym in replayed["symbols"]:
        if sym["symbol"] in sym_ids:
            sym["metadata_symbol_id"] = sym_ids[sym["symbol"]]


def reconcile_trace_file(
    trace_path: Path, target_umd_path: Path, *, strict_sha256: bool = False
) -> dict:
    doc = json.loads(trace_path.read_text(encoding="utf-8"))
    if doc.get("schema") != SCHEMA_VERSION:
        raise ProvenanceError(f"unsupported schema {doc.get('schema')!r}")
    if strict_sha256:
        actual_sha = sha256_file(target_umd_path)
        expected_sha = doc["builders"]["challenge_umd_sha256"]
        if actual_sha != expected_sha:
            raise ProvenanceError(
                f"UMD SHA-256 {actual_sha} != pinned trace SHA-256 {expected_sha}"
            )
    slot_count = doc["snapshot"]["slot_count"]
    replayed = replay_json_events(doc["events"], slot_count=slot_count)

    # Verify serialized final_slots, symbols, summary match exact recomputation
    for key in ("final_slots", "symbols"):
        actual_clean = [
            {k: v for k, v in row.items() if not k.startswith("metadata_")}
            for row in doc[key]
        ]
        if actual_clean != replayed[key]:
            raise ProvenanceError(f"serialized {key} disagrees with replayed events")
    if doc["summary"] != replayed["summary"]:
        raise ProvenanceError("serialized summary disagrees with replayed events")
    if doc["snapshot"]["last_const"] != replayed["frontier"]:
        raise ProvenanceError("serialized snapshot.last_const disagrees with replayed frontier")
    if doc["snapshot"]["zero_unwritten_slots"] != replayed["zero_unwritten_slots"]:
        raise ProvenanceError("serialized zero_unwritten_slots disagrees with replayed events")

    umd = parse_umd(target_umd_path)
    return reconcile_replay_with_umd(replayed, umd, expected_roles=doc["snapshot"]["roles"])


def capture_case(
    upstream: Path,
    case: str,
    out_json: Path,
    *,
    work: Path,
    wrapped_axioms_bin: Path,
    wrapped_cb_bin: Path,
    stock_axioms_bin: Path,
    stock_cb_bin: Path,
    supplied_challenge: Path | None = None,
) -> dict:
    frag_args = CASES[case]
    cdir = work / case
    cdir.mkdir(parents=True, exist_ok=True)

    stock_ax = cdir / "stock_axioms.umd"
    stock_ch = cdir / "stock_challenge.umd"
    wrap_ax = cdir / "wrap_axioms.umd"
    wrap_ch = cdir / "wrap_challenge.umd"
    trace_p1 = cdir / "phase1_axioms.trace"
    trace_p2 = cdir / "phase2_challenge.trace"

    subprocess.run([str(stock_axioms_bin), *frag_args, str(stock_ax)], check=True)
    subprocess.run([str(stock_cb_bin), str(stock_ax), str(stock_ch)], check=True)

    env1 = dict(os.environ, MICROMATH_DECL_TRACE=str(trace_p1), MICROMATH_DECL_PHASE="build-axioms")
    subprocess.run([str(wrapped_axioms_bin), *frag_args, str(wrap_ax)], check=True, env=env1)

    env2 = dict(
        os.environ,
        MICROMATH_DECL_TRACE=str(trace_p2),
        MICROMATH_DECL_PHASE="build-cantor-bernstein-challenge",
    )
    subprocess.run([str(wrapped_cb_bin), str(wrap_ax), str(wrap_ch)], check=True, env=env2)

    if wrap_ax.read_bytes() != stock_ax.read_bytes():
        raise ProvenanceError(f"{case}: wrapped build-axioms output differs from stock binary")
    if wrap_ch.read_bytes() != stock_ch.read_bytes():
        raise ProvenanceError(f"{case}: wrapped challenge output differs from stock binary")

    target_ch = supplied_challenge if supplied_challenge is not None else stock_ch
    if target_ch.read_bytes() != stock_ch.read_bytes():
        # Still run full replay & reconcile so caller gets the exact slot/frontier mismatch reason
        pass

    p1 = parse_raw_trace(trace_p1)
    p2 = parse_raw_trace(trace_p2)

    # First reconcile Phase 1 standalone against stock axioms.umd
    replayed_p1 = replay_raw_phases([p1])
    umd_ax = parse_umd(stock_ax)
    reconcile_replay_with_umd(replayed_p1, umd_ax)

    # Then replay Phase 1 + Phase 2 together and reconcile against target challenge.umd
    replayed = replay_raw_phases([p1, p2])
    umd_ch = parse_umd(target_ch)
    audit = reconcile_replay_with_umd(replayed, umd_ch)
    annotate_with_metadata(replayed, umd_ch)

    # An extracted source archive may sit inside an unrelated workspace.
    # Only use a revision when Git actually tracks the Micromath source.
    tracked_source = subprocess.run(
        ["git", "-C", str(upstream), "ls-files", "--error-unmatch", "--", "kernel.c"],
        capture_output=True,
        text=True,
    )
    upstream_rev = None
    if tracked_source.returncode == 0:
        rev_proc = subprocess.run(
            ["git", "-C", str(upstream), "rev-parse", "HEAD"],
            capture_output=True,
            text=True,
        )
        if rev_proc.returncode == 0:
            upstream_rev = rev_proc.stdout.strip()

    doc = {
        "schema": SCHEMA_VERSION,
        "case": case,
        "upstream_git_rev": upstream_rev,
        "builders": {
            "build_axioms_args": frag_args,
            "axioms_umd_sha256": sha256_file(stock_ax),
            "challenge_umd_sha256": sha256_file(target_ch),
            "wrapped_matches_stock_byte_exact": True,
        },
        "snapshot": {
            "last_const": umd_ch["last_const"],
            "slot_count": len(umd_ch["slots"]),
            "roles": umd_ch["roles"],
            "zero_unwritten_slots": replayed["zero_unwritten_slots"],
        },
        "summary": replayed["summary"],
        "metadata_audit": audit,
        "events": replayed["events"],
        "final_slots": replayed["final_slots"],
        "symbols": replayed["symbols"],
    }
    out_json.parent.mkdir(parents=True, exist_ok=True)
    out_json.write_text(json.dumps(doc, indent=2) + "\n", encoding="utf-8")

    # Immediately verify our own serialized JSON via independent standalone reconcile!
    reconcile_trace_file(out_json, target_ch)
    return {"doc": doc, "stock_challenge": stock_ch, "stock_axioms": stock_ax}


def run_wrapper_unit_test(upstream: Path, work: Path) -> None:
    """Exercise all 10 wrapped kernel functions, nested calls, inferences, and slot overwrites."""
    harness_c = work / "wrap_unit_test.c"
    harness_c.write_text(
        """\
#include <stdlib.h>
#include "kernel.h"

int main(void) {
    if (!init()) return EXIT_FAILURE;
    Symbol a = new_node_opaque();               /* sym 2 */
    if (a != 2) return EXIT_FAILURE;
    Symbol d = new_node_def(a, 0, 1, 1);        /* sym 3 := 2(0,1) @ slot 1 */
    if (d != 3) return EXIT_FAILURE;
    if (!_set_thm(2, 3, 0, 1, 2)) return EXIT_FAILURE;        /* grant @ slot 2 */
    if (!rule_proj1(0, 1, 3)) return EXIT_FAILURE;            /* (0,0,0,1) @ slot 3 */
    if (!rule_proj2(0, 1, 4)) return EXIT_FAILURE;            /* (1,1,0,1) @ slot 4 */
    if (!rule_refl(2, 5)) return EXIT_FAILURE;                /* (2,2,0,1) @ slot 5 */
    if (!rule_substitute1(2, 3, 4, 5, 6)) return EXIT_FAILURE;/* (2,3,0,1) @ slot 6 citing grant@2 */
    if (!rule_substitute2(1, 3, 4, 5, 7)) return EXIT_FAILURE;/* (2,3,0,1) @ slot 7 citing def@1 */
    /* Overwrite grant slot 2 with clean REFL 0 to exercise write_epoch=2 & overwrote=true */
    if (!rule_refl(0, 2)) return EXIT_FAILURE;                /* (0,0,0,1) @ slot 2 (epoch 2) */
    return EXIT_SUCCESS;
}
""",
        encoding="utf-8",
    )
    harness_bin = work / "wrap_unit_test"
    compile_binary(upstream, ("kernel.c",), harness_bin, wrapped=True, extra_sources=(harness_c,))
    trace_path = work / "unit.trace"
    env = dict(os.environ, MICROMATH_DECL_TRACE=str(trace_path), MICROMATH_DECL_PHASE="unit")
    subprocess.run([str(harness_bin)], check=True, env=env)
    replayed = replay_raw_phases([parse_raw_trace(trace_path)])
    s = replayed["summary"]
    assert s["total_events"] == 9, s
    assert s["opaque_count"] == 1, s
    assert s["define_count"] == 1, s
    assert s["grant_count"] == 1, s
    assert s["derived_count"] == 6, s
    assert s["slot_overwrites"] == 1, s
    # Verify SUB1 (index 6) recorded slot 2 at write_epoch 1 (event 2, the grant),
    # while final slot 2 is at write_epoch 2 (event 8, the overwriting REFL)!
    sub1_ev = replayed["events"][6]
    assert sub1_ev["kind"] == "sub1"
    assert sub1_ev["parent_slots"] == [2, 3, 4, 5]
    assert sub1_ev["parent_write_epochs"] == [1, 1, 1, 1]
    assert sub1_ev["parent_event_indices"] == [2, 3, 4, 5]
    overwrite_ev = replayed["events"][8]
    assert overwrite_ev["kind"] == "refl"
    assert overwrite_ev["overwrote"] is True
    assert overwrite_ev["write_epoch"] == 2
    assert overwrite_ev["previous_event_index"] == 2
    assert overwrite_ev["previous_body"] == [2, 3, 0, 1]
    assert replayed["final_slots"][2]["write_epoch"] == 2
    assert replayed["final_slots"][2]["body"] == [0, 0, 0, 1]


def run_unwritten_slot_controls(upstream: Path, work: Path) -> None:
    """Tampering with a slot the builder never wrote. The stock builders write every
    slot they dump, so this builder, on the same stock kernel and snapshot writer,
    leaves slot 0 unwritten and defines its challenge in slot 1."""
    work.mkdir(parents=True, exist_ok=True)
    harness_c = work / "unwritten_slot_builder.c"
    harness_c.write_text(
        """\
#include <stdio.h>
#include <stdlib.h>
#include "snapshot.h"    /* and, through symbols.h, kernel.h */

int main(int argc, char **argv) {
    if (argc != 2 || !init()) return EXIT_FAILURE;
    Symbol truth = new_node_opaque();                   /* sym 2 */
    Symbol falsity = new_node_opaque();                 /* sym 3 */
    Symbol challenge = new_node_def(truth, 0, 1, 1);    /* sym 4 := 2(0,1) @ slot 1 */
    if (truth != 2 || falsity != 3 || challenge != 4) return EXIT_FAILURE;
    if (!_set_thm(falsity, truth, 0, 0, 2)) return EXIT_FAILURE;  /* grant @ slot 2; slot 0 stays unwritten */
    FILE *out = fopen(argv[1], "wb");
    if (!out || !snapshot_dump_prefix(out, (SnapshotRoles){truth, falsity, challenge}, 0)) return EXIT_FAILURE;
    return fclose(out) == 0 ? EXIT_SUCCESS : EXIT_FAILURE;
}
""",
        encoding="utf-8",
    )
    harness_bin = work / "unwritten_slot_builder"
    compile_binary(upstream, ("kernel.c", "snapshot.c"), harness_bin, wrapped=True, extra_sources=(harness_c,))
    trace_path, umd_path = work / "unwritten.trace", work / "unwritten.umd"
    env = dict(os.environ, MICROMATH_DECL_TRACE=str(trace_path), MICROMATH_DECL_PHASE="unwritten-slot-builder")
    subprocess.run([str(harness_bin), str(umd_path)], check=True, env=env)
    replayed = replay_raw_phases([parse_raw_trace(trace_path)])
    base = parse_umd(umd_path)
    T, F, C = base["roles"]["truth"], base["roles"]["falsity"], base["roles"]["challenge"]
    lc = base["last_const"]
    assert replayed["zero_unwritten_slots"] == [0], replayed["zero_unwritten_slots"]
    assert base["slots"][0] == [0, 0, 0, 0] and len(base["slots"]) == replayed["slot_count"] == 3

    # Positive twin: the builder's own dump, with slot 0 empty, reconciles.
    reconcile_replay_with_umd(replayed, base)
    print("  [PASS positive] dump with the unwritten slot 0 left empty reconciles")

    # N1: a grant of the challenge in the unwritten slot, with the slot count unchanged.
    s1 = copy.deepcopy(base["slots"])
    s1[0] = [T, C, 0, 1]
    p1 = work / "neg_n1_unwritten_grant.umd"
    write_umd(p1, lc, s1, base["roles"])
    must_refuse("N1 challenge grant in a slot the builder never wrote", "but the builder never wrote slot 0",
                lambda: reconcile_replay_with_umd(replayed, parse_umd(p1)))

    # N2b: a claim about a symbol beyond the frontier in the unwritten slot.
    s2 = copy.deepcopy(base["slots"])
    s2[0] = [lc + 1, C, 0, 1]
    p2 = work / "neg_n2b_unwritten_future.umd"
    write_umd(p2, lc, s2, base["roles"])
    must_refuse("N2b claim about a symbol beyond the frontier in a slot the builder never wrote",
                f"mentions symbol {lc + 1} beyond last_const",
                lambda: reconcile_replay_with_umd(replayed, parse_umd(p2)))

    # Forged trace event: a grant beyond the frontier into the unwritten slot.
    events = [{k: v for k, v in e.items() if not k.startswith("metadata_")} for e in replayed["events"]]
    forged = events + [{
        "index": len(events), "phase": "forged", "kind": "grant",
        "frontier_before": lc, "frontier_after": lc, "slot": 0, "write_epoch": 1,
        "overwrote": False, "previous_event_index": None, "previous_body": None,
        "body": [lc + 1, C, 0, 1],
    }]
    replay_json_events(events, slot_count=replayed["slot_count"])
    print("  [PASS positive] the unforged events replay")
    must_refuse("forged trace grant beyond the frontier into the unwritten slot", "exceeds frontier",
                lambda: replay_json_events(forged, slot_count=replayed["slot_count"]))


def must_refuse(label: str, reason: str, fn) -> None:
    """A negative control: refused, and for the stated reason."""
    try:
        fn()
    except ProvenanceError as err:
        if reason not in str(err):
            raise AssertionError(f"negative control {label!r} refused for another reason: {err}")
        print(f"  [PASS negative] {label}: refused ({err})")
        return
    raise AssertionError(f"negative control {label!r} unexpectedly reconciled!")


def run_negative_controls(trace_path: Path, stock_ch: Path, work: Path) -> None:
    """Verify positive metadata-stripped reconcile and refusal on tampered controls.
    The stock builders write every slot they dump, so tampering with an unwritten
    slot is tested on a builder that leaves one (run_unwritten_slot_controls)."""
    work.mkdir(parents=True, exist_ok=True)
    base = parse_umd(stock_ch)
    T, F, C = base["roles"]["truth"], base["roles"]["falsity"], base["roles"]["challenge"]
    lc = base["last_const"]

    # Positive control: metadata-stripped UMD MUST reconcile cleanly (zero metadata reliance!),
    # while --strict-sha256 MUST refuse it because metadata bytes changed.
    stripped = work / "stripped.umd"
    write_umd(stripped, lc, base["slots"], base["roles"], meta=b"")
    audit = reconcile_trace_file(trace_path, stripped)
    assert audit["metadata_present"] is False
    assert audit["reconciled_slots"] == len(base["slots"])

    must_refuse(
        "strict-sha256 on metadata-stripped UMD", "!= pinned trace SHA-256",
        lambda: reconcile_trace_file(trace_path, stripped, strict_sha256=True),
    )

    # N1b: the builder writes slot 0 (an ordinary theorem slot); a grant of the
    # challenge there replaces the builder's theorem.
    s1 = copy.deepcopy(base["slots"])
    s1[0] = [T, C, 0, 1]
    p1 = work / "neg_n1b_slot0.umd"
    write_umd(p1, lc, s1, base["roles"])
    must_refuse("N1b challenge grant over the builder's slot-0 theorem", "UMD slot 0 body",
                lambda: reconcile_trace_file(trace_path, p1))

    # N2: an appended claim about a symbol beyond the frontier
    s2 = copy.deepcopy(base["slots"]) + [[lc + 1, C, 0, 1]]
    p2 = work / "neg_n2_future.umd"
    write_umd(p2, lc, s2, base["roles"])
    must_refuse("N2 appended claim about a symbol beyond the frontier", f"mentions symbol {lc + 1} beyond last_const",
                lambda: reconcile_trace_file(trace_path, p2))

    # N3a: an appended definition of the opaque symbol 2
    s3 = copy.deepcopy(base["slots"]) + [[2, 0, 1, 1]]
    p3 = work / "neg_n3a_opaque_hijack.umd"
    write_umd(p3, lc, s3, base["roles"])
    must_refuse("N3a appended definition of an opaque symbol", "but the builder wrote only",
                lambda: reconcile_trace_file(trace_path, p3))

    # N4b: an appended second definition of the challenge
    s4 = copy.deepcopy(base["slots"]) + [[C, T, 0, 1]]
    p4 = work / "neg_n4b_shadow_challenge.umd"
    write_umd(p4, lc, s4, base["roles"])
    must_refuse("N4b appended second definition of the challenge", "but the builder wrote only",
                lambda: reconcile_trace_file(trace_path, p4))

    # N6: the challenge role moved to a new symbol lc+1
    s6 = copy.deepcopy(base["slots"]) + [[lc + 1, T, 0, 1]]
    p6 = work / "neg_n6_role_swap.umd"
    write_umd(p6, lc + 1, s6, {"truth": T, "falsity": F, "challenge": lc + 1})
    must_refuse("N6 challenge role moved to a new symbol", "!= trace frontier",
                lambda: reconcile_trace_file(trace_path, p6))

    # Mutated body of real DEFINE slot (challenge definition)
    s7 = copy.deepcopy(base["slots"])
    s7[-1] = [C, T, 0, 1]
    p7 = work / "neg_mutated_define.umd"
    write_umd(p7, lc, s7, base["roles"])
    must_refuse("mutated DEFINE slot", f"UMD slot {len(s7) - 1} body",
                lambda: reconcile_trace_file(trace_path, p7))

    # Tampered JSON: final_slots mislabels a real grant slot (slot 1) as define
    tampered_doc = json.loads(trace_path.read_text(encoding="utf-8"))
    tampered_doc["final_slots"][1]["kind"] = "define"
    tampered_json = work / "neg_tampered_trace.json"
    tampered_json.write_text(json.dumps(tampered_doc), encoding="utf-8")
    must_refuse("tampered JSON final_slots", "serialized final_slots disagrees",
                lambda: reconcile_trace_file(tampered_json, stock_ch))


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="cmd")

    p_cap = sub.add_parser("capture", help="capture and reconcile stock Cantor declaration traces")
    p_cap.add_argument("--upstream", type=Path, default=PROJECT.parent / "repos/Micromath")
    p_cap.add_argument("--case", choices=list(CASES), action="append", dest="cases")
    p_cap.add_argument("--out-dir", type=Path, required=True, help="directory for JSON traces")
    p_cap.add_argument("--self-test", action="store_true", help="also run wrapper unit & negative controls")

    p_rec = sub.add_parser("reconcile", help="reconcile a declaration provenance JSON against a UMD")
    p_rec.add_argument("trace", type=Path)
    p_rec.add_argument("umd", type=Path)
    p_rec.add_argument(
        "--strict-sha256",
        action="store_true",
        help="also require exact whole-file SHA-256 match (including metadata)",
    )

    args = parser.parse_args()
    if args.cmd is None:
        parser.print_help()
        return 2

    if args.cmd == "reconcile":
        audit = reconcile_trace_file(args.trace, args.umd, strict_sha256=args.strict_sha256)
        print(json.dumps(audit, indent=2))
        return 0

    upstream = args.upstream.resolve()
    cases = list(dict.fromkeys(args.cases or list(CASES)))
    out_dir = args.out_dir.resolve()
    out_dir.mkdir(parents=True, exist_ok=True)

    with tempfile.TemporaryDirectory(prefix="micromath-decl-prov-") as td:
        work = Path(td)
        stock_ax_bin = work / "stock_build_axioms"
        stock_cb_bin = work / "stock_build_cb"
        wrap_ax_bin = work / "wrap_build_axioms"
        wrap_cb_bin = work / "wrap_build_cb"

        compile_binary(upstream, BUILD_AXIOMS_SRCS, stock_ax_bin, wrapped=False)
        compile_binary(upstream, BUILD_CB_SRCS, stock_cb_bin, wrapped=False)
        compile_binary(upstream, BUILD_AXIOMS_SRCS, wrap_ax_bin, wrapped=True)
        compile_binary(upstream, BUILD_CB_SRCS, wrap_cb_bin, wrapped=True)

        if args.self_test:
            run_wrapper_unit_test(upstream, work)
            print("[PASS] wrapper unit test (all 10 kernel hooks, inferences, slot overwrite)")
            run_unwritten_slot_controls(upstream, work / "unwritten")
            print("[PASS] controls on a slot the builder never wrote")

        for case in cases:
            out_json = out_dir / f"{case.replace('-', '_')}.decl_provenance.json"
            res = capture_case(
                upstream,
                case,
                out_json,
                work=work,
                wrapped_axioms_bin=wrap_ax_bin,
                wrapped_cb_bin=wrap_cb_bin,
                stock_axioms_bin=stock_ax_bin,
                stock_cb_bin=stock_cb_bin,
            )
            doc = res["doc"]
            s = doc["summary"]
            a = doc["metadata_audit"]
            print(
                f"[PASS] {case}: events={s['total_events']} "
                f"(opaque={s['opaque_count']}, define={s['define_count']}, "
                f"grant={s['grant_count']}, derived={s['derived_count']}, "
                f"overwrites={s['slot_overwrites']}), "
                f"last_const={doc['snapshot']['last_const']}, "
                f"slots={doc['snapshot']['slot_count']}, "
                f"grants==meta_axioms={a['grant_slots_equal_metadata_axioms']}, "
                f"challenge_sha256={doc['builders']['challenge_umd_sha256'][:16]}..."
            )
            if args.self_test:
                run_negative_controls(out_json, res["stock_challenge"], work / f"neg_{case}")

    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except ProvenanceError as exc:
        print(f"PROVENANCE ERROR: {exc}", file=sys.stderr)
        sys.exit(1)
