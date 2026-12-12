#!/usr/bin/env python3
"""Check a linked CeTTa observation routine and replay its complete receipt on each receiver."""

import argparse
import json
import mmap
import struct
import subprocess
import sys
import tempfile
from pathlib import Path

from check_holr_tier0 import check_programs, nat_at
from check_tier0_ocaml_bridge import fnv1a, uv
from check_wrap_lams_transport import check_full_root

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
THEOREM = "CETTA_HOL_STANDARD_SUPPORT_CORRECT"


def erased_axioms(source, dest):
    """Add an empty support assertion just before the final theorem delivery."""
    with (
        source.open("rb") as f,
        dest.open("xb") as g,
        mmap.mmap(f.fileno(), 0, access=mmap.ACCESS_READ) as data,
    ):
        checksum_at = len(data) - 8
        # The recorder terminates with EMIT h, END n <u64 checksum>. Decode
        # backwards from that fixed-width checksum and require a unique suffix.
        suffixes = []
        for emit in range(max(0, checksum_at - 22), checksum_at):
            if data[emit] != 0x32:
                continue
            root, end = nat_at(data, emit + 1)
            if end >= checksum_at or data[end] != 0x7F:
                continue
            count, at = nat_at(data, end + 1)
            if (
                at == checksum_at
                and data[end + 1 : at] == uv(count)
                and data[emit + 1 : end] == uv(root)
            ):
                suffixes.append((emit, end, root, count))
        if len(suffixes) != 1:
            raise ValueError("the control requires a unique terminal EMIT and END")
        emit, end, root, count = suffixes[0]
        delivery = data[emit:end]
        (seed,) = struct.unpack_from("<Q", data, checksum_at)
        # Invert only the EMIT bytes, then recompute the new checked suffix.
        inv_prime = pow(0x100000001B3, -1, 1 << 64)
        for byte in reversed(delivery):
            seed = ((seed * inv_prime) % (1 << 64)) ^ byte
        altered = bytes([0x34]) + uv(root) + uv(0) + delivery
        for offset in range(0, emit, 1 << 20):
            g.write(data[offset : min(offset + (1 << 20), emit)])
        g.write(altered + bytes([0x7F]) + uv(count + 1) + struct.pack("<Q", fnv1a(altered, seed)))
        return count - 1


def check_erasure(tcalc, cetta, source, tmp, depth, *, theorem=THEOREM):
    bad = tmp / "missing-support.holr"
    before_delivery = erased_axioms(source, bad)
    for name, cmd in [
        ("tcalc", [tcalc / "hol_tcalc", "--policy", "standard", "--print-emits", bad]),
        (
            "CeTTa",
            [
                cetta,
                "--lang",
                "hol-light",
                "--profile",
                "standard",
                "--hol-max-depth",
                str(depth),
                bad,
            ],
        ),
    ]:
        p = subprocess.run(cmd, check=False, capture_output=True, text=True)
        reason = (
            p.stderr.rstrip().endswith(f" at record {before_delivery}")
            if name == "tcalc"
            else "expectation failed" in p.stderr.lower()
        )
        if p.returncode != 1 or not reason:
            raise ValueError(
                f"{name}: erased axiom support did not produce the expected refusal: {p.stderr[-300:]}"
            )
        if theorem + "\t" in p.stdout or "(thm " in p.stdout:
            raise ValueError(
                f"{name}: theorem delivered despite a failed pre-publication expectation"
            )
        print(f"{name}: refused erased axiom support before theorem delivery", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--case",
        choices=["standard-support", "ordinary-read", "full-read"],
        default="standard-support",
    )
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE / "tcalc")
    parser.add_argument(
        "--cetta-source", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104"
    )
    parser.add_argument(
        "--cetta", type=Path, help="pinned linked binary for stock extraction and live replay"
    )
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--hol-max-depth", type=int, default=32768)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix=args.case + "-", dir=args.output.resolve()))
    tcalc, cetta = args.tcalc.resolve(), args.cetta_source.resolve()
    proofs = tcalc / "reference/x86/proofs"
    binary = (args.cetta or cetta / "cetta").resolve()
    cases = {
        "standard-support": (
            THEOREM,
            "cetta_hol_standard_support_correct.holr.zst",
            "check_hol_standard.py",
        ),
        "ordinary-read": (
            "SPACE_TOKEN_COMMIT_GUARD_ORDINARY",
            "cetta_ordinary_read.holr.zst",
            "check_space_guard.py",
        ),
        "full-read": (
            "SPACE_TOKEN_COMMIT_GUARD_FULL",
            "cetta_full_read.holr.zst",
            "check_space_guard.py",
        ),
    }
    theorem, name, image_check = cases[args.case]
    proof = args.proof or proofs / "certificates" / name
    if not args.proof and not proof.is_file():
        proof = tcalc / "reference/build/certificates" / name
    stock = out / "source-theorem.json"
    overlay = ["--overlay", "--cetta-source", cetta] if args.case == "full-read" else []
    subprocess.run(
        [
            sys.executable,
            proofs / image_check,
            binary,
            *overlay,
            "--out",
            out,
            "--stock-sequent",
            stock,
            "--mettapedia",
            HERE.parents[2],
        ],
        check=True,
    )
    subprocess.run(["make", "-C", tcalc, "hol_tcalc"], check=True)
    claim = json.loads(stock.read_text())
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        source = proof.resolve()
        if source.suffix == ".zst":
            source = Path(tmp) / "support.holr"
            with source.open("xb") as file:
                subprocess.run(["zstd", "-dcq", proof], stdout=file, check=True)
        check_full_root(tcalc, binary, source, claim, args.hol_max_depth, theorem=theorem)
        check_erasure(tcalc, binary, source, Path(tmp), args.hol_max_depth, theorem=theorem)
        check_programs(out, source, cetta, claim, args.hol_max_depth, tcalc)


if __name__ == "__main__":
    main()
