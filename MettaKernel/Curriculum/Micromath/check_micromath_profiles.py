"""Transport Cantor–Bernstein proofs between the registered Micromath axiom profiles."""

import hashlib
import os
import tempfile
from pathlib import Path

from check_micromath_cetta import UINT64_MAX, authority, read_row
from check_micromath_declarations import PROFILES, recorded


def profile_map(small, large):
    symbols = {0: 0, 1: 1}
    slots = {}

    def bind(table, a, b):
        if a in table or b in table.values():
            raise ValueError("the declaration transport does not preserve distinct occurrences")
        table[a] = b

    for phase in ("build-axioms", "build-cantor-bernstein-challenge"):
        src = [e for e in small["events"] if e["phase"] == phase]
        dst = [e for e in large["events"] if e["phase"] == phase]
        if len(src) > len(dst) or (phase != "build-axioms" and len(src) != len(dst)):
            raise ValueError("incompatible builder extension")
        for a, b in zip(src, dst):
            if a["kind"] != b["kind"]:
                raise ValueError("the two builders introduce different declarations")
            if a["kind"] in ("opaque", "define"):
                if a["kind"] == "define" and [symbols[n] for n in a["operands"]] != b["operands"]:
                    raise ValueError("definition is not transported at its original dependencies")
                bind(symbols, a["symbol"], b["symbol"])
            if "slot" in a:
                if [symbols[n] for n in a["body"]] != b["body"]:
                    raise ValueError("grant or definition sequent changes at the receiving slot")
                bind(slots, a["slot"], b["slot"])
    for i in small["zero_unwritten_slots"]:
        if i not in large["zero_unwritten_slots"]:
            raise ValueError("unwritten snapshot slot has a different origin")
        bind(slots, i, i)
    return symbols, slots


def _relocate(wire, target_header, target_body, symbols, slots, dest):
    with wire.open() as src, dest.open("x") as f:
        header, _ = authority(src)

        def name(n):
            return symbols[n] if n <= header[0] else target_header[0] + (n - header[0])

        def address(n):
            return slots[n] if n < header[1] else target_header[1] + (n - header[1])

        if [name(n) for n in header[2:]] != target_header[2:]:
            raise ValueError("semantic roles do not transport")
        print("SNAP", *target_header, file=f)
        for i, c in enumerate(target_body):
            print("SLOT", i, *c, file=f)
        layout = {
            "OPAQUE": "n",
            "DEF": "nnnns",
            "PROJ1": "nns",
            "PROJ2": "nns",
            "REFL": "ns",
            "SUB1": "sssss",
            "SUB2": "sssss",
        }
        for line in src:
            op, args = read_row(line)
            if op == "END":
                if args or src.readline():
                    raise ValueError("bad end of proof")
                print("END", file=f)
                return
            try:
                translated = [
                    name(i) if t == "n" else address(i)
                    for t, i in zip(layout[op], args, strict=True)
                ]
            except KeyError as e:
                raise ValueError("proof cites a declaration outside the destination theory") from e
            if any(i > UINT64_MAX for i in translated):
                raise ValueError("translated index exceeds the wire format")
            print(op, *translated, file=f)
    raise ValueError("missing END")


def relocate(wire, target_header, target_body, symbols, slots, dest):
    with tempfile.TemporaryDirectory(dir=dest.parent) as tmp:
        candidate = Path(tmp) / "candidate"
        _relocate(wire, target_header, target_body, symbols, slots, candidate)
        os.link(candidate, dest)


def check_profiles(adapter, upstream, cases, out):
    """Cases supply (trusted UMD, native UMP, decoded wire, registered declaration trace)."""
    from check_micromath_native import encode, stock_readout

    out.mkdir()
    states = []
    native = []
    for manifest, proof, wire, trace in cases:
        digest = hashlib.sha256(manifest.read_bytes()).hexdigest()
        umd, state = recorded(manifest, trace, PROFILES[digest])
        with wire.open() as stream:
            header, body = authority(stream)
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
            or body != umd["slots"]
        ):
            raise ValueError("source wire belongs to another profile")
        states.append(state)
        native.append((header, body))
    symbols, slots = profile_map(*states)
    receipts = []
    for i in (0, 1):
        a, b = cases[i], cases[1 - i]
        names = symbols if i == 0 else {v: k for k, v in symbols.items()}
        addresses = slots if i == 0 else {v: k for k, v in slots.items()}
        target = out / f"route-{i}.wire"
        relocate(a[2], *native[1 - i], names, addresses, target)
        if target.read_bytes() != b[2].read_bytes():
            raise ValueError("translated program differs from the independent native destination")
        binary = out / f"route-{i}.ump"
        encode(adapter, b[0], target, binary)
        if binary.read_bytes() != b[1].read_bytes():
            raise ValueError("translated binary differs from the independent native destination")
        root = stock_readout(upstream, adapter, b[0], binary, "challenge proven")
        receipts.append(
            {"root": root, "proof_sha256": hashlib.sha256(binary.read_bytes()).hexdigest()}
        )
    # Add an independently valid reflexivity step about a symbol added by
    # the larger theory. The original delivery still checks, while its whole
    # submitted history now lies outside the inverse's domain.
    large_manifest, _, large_wire, _ = cases[1]
    outside = min(set(range(native[1][0][0] + 1)) - set(symbols.values()))
    lines = large_wire.read_text().splitlines()
    at = 1 + native[1][0][1]
    spare = 1 + max(word for line in lines[at:] for word in read_row(line)[1])
    extended = out / "larger-history.wire"
    extended.write_text("\n".join([*lines[:at], f"REFL {outside} {spare}", *lines[at:]]) + "\n")
    binary = out / "larger-history.ump"
    encode(adapter, large_manifest, extended, binary)
    if (
        stock_readout(upstream, adapter, large_manifest, binary, "challenge proven")
        != receipts[0]["root"]
    ):
        raise ValueError("the extra reflexivity changed the original root")
    try:
        relocate(
            extended,
            *native[0],
            {v: k for k, v in symbols.items()},
            {v: k for k, v in slots.items()},
            out / "outside-domain.wire",
        )
    except ValueError as err:
        if "outside the destination theory" not in str(err):
            raise
    else:
        raise ValueError("an additional source symbol entered the finitary profile")
    return {
        "symbols": len(symbols),
        "slots": len(slots),
        "routes": receipts,
        "refused_additional_symbol": outside,
    }
