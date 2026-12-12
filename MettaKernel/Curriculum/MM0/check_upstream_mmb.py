#!/usr/bin/env python3
"""Replay MM0's published tutorial binary and its matching public specification."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from check_mmb_transport import HERE, WORKSPACE, run


def corrupt_reference(data):
    # MM0B statements and proof opcodes share the two-bit operand width.
    # Preserve the table offsets, statement extent and optional binary indexes.
    buf = bytearray(data)
    at = struct.unpack_from("<I", buf, 24)[0]
    hits = []
    while buf[at] & 63:
        kind = buf[at] & 63
        width = (0, 1, 2, 4)[buf[at] >> 6]
        end = at + int.from_bytes(buf[at+1:at+1+width], "little")
        if not at+width < end <= len(buf):
            raise ValueError("invalid statement extent")
        if kind in (6,14):
            pc = at + 1 + width
            while pc < end:
                op = buf[pc] & 63
                w = (0, 1, 2, 4)[buf[pc] >> 6]
                if pc + 1 + w > end:
                    raise ValueError("invalid proof command")
                if op == 0x12 and w:
                    hits.append((pc, w))
                pc += 1 + w
        at = end
    pc, w = hits[-1]
    buf[pc+1:pc+1+w] = b"\xff" * w
    return bytes(buf), pc


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out",type=Path,required=True)
    parser.add_argument("--upstream",type=Path,default=WORKSPACE/"repos/mm0")
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    out = Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix="upstream-mmb-"))
    upstream = args.upstream.resolve()
    tutor = upstream/"examples/tutorial"
    mm0, binary = tutor/"02-mm0-intro.mm0", tutor/"03-mm1-intro.mmb"
    native = out/"mm0-c"
    run(["cc","-O2",upstream/"mm0-c/main.c","-o",native])
    tcalc = WORKSPACE/"tcalc"
    run(["make","mmb_tcalc"],cwd=tcalc)
    lean = HERE.parents[2]/"lean/mettapedia"
    run(["lake","build","Mettapedia.Logic.TierZero.Adequacy.MMBCompiler"],cwd=lean)
    print(json.dumps(check_public(native, tcalc, lean, out, mm0, binary)))


def check_public(native, tcalc, lean, out, mm0, binary):
    cli = ["lake","env","lean","--run",HERE/"MMBProofTransport.lean"]
    run([native,binary],input=mm0.read_bytes())
    run([tcalc/"mmb_tcalc",binary,mm0])
    log = run([*cli,binary],cwd=lean).decode()
    observed = re.findall(r"commands=(\d+) graph=(\d+) heap citations=(\d+) repeated citations=(\d+) checked wrong published slot=(true|false)",log)
    if "MMB triangle accepted 1 sorts, 4 term declarations, 15 assertions" not in log or not observed:
        raise ValueError("incomplete upstream binary")
    repeated = sum(int(r[3]) for r in observed)
    if not repeated or not any(r[4]=="true" for r in observed):
        raise ValueError("the corpus failed to exercise repeat use and typed heap-address refusal")
    tampered, offset = corrupt_reference(binary.read_bytes())
    broken = out/"wrong-reference.mmb"
    broken.write_bytes(tampered)
    for command, status, diagnostic, source, cwd in [
        ([native,broken], 255, b"bad ref step", mm0.read_bytes(), None),
        ([tcalc/"mmb_tcalc",broken,mm0], 1, b"bad PRef", None, None),
        ([*cli,broken], 1, b"MMB proof command refused", None, lean),
    ]:
        failure = subprocess.run(command, input=source, cwd=cwd, capture_output=True)
        if failure.returncode != status or diagnostic not in failure.stdout + failure.stderr:
            raise ValueError(f"incorrect native reference refusal: {failure.returncode}")
    receipt = {"mmb_sha256":hashlib.sha256(binary.read_bytes()).hexdigest(),
               "mm0_sha256":hashlib.sha256(mm0.read_bytes()).hexdigest(),
               "commands":sum(int(r[0]) for r in observed),"rows":sum(int(r[1]) for r in observed),
               "heap_citations":sum(int(r[2]) for r in observed),"repeated_citations":repeated,
               "wrong_published_slot_programs":sum(r[4]=="true" for r in observed),"tampered_offset":offset}
    (out/"receipt.json").write_text(json.dumps(receipt,indent=2)+"\n")
    return receipt


if __name__=="__main__":
    main()
