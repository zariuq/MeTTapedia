#!/usr/bin/env python3
"""Replay an independently compiled HOLR occurrence program with each Lean Tier-0 evaluator.

The producer reads the original binary once, preserving the operation tag,
record position and ordered theorem addresses in a separate program. Each
strict receiver runs its own Lean control evaluator and its own native HOL
kernel, and compares its final theorem with an independent stock source sequent.
For wrap_lams the stock sequent is produced by check_wrap_lams_transport.py.
"""

import argparse
import hashlib
import json
import mmap
import os
import platform
import re
import shutil
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from check_tier0_ocaml_bridge import HolrBuilder
from hol_sequent_identity import matches_source

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2] / "lean/mettapedia"
WORKSPACE = HERE.parents[3]
TARGET = "Mettapedia.Logic.TierZero.Adequacy.HOLLightOccurrenceHistory"
SOURCES = (
    "hol_core",
    "hol_env",
    "hol_gc",
    "hol_api",
    "hol_print",
    "hol_export",
    "hol_stream",
    "hol_kernel_instance",
)
MODES = ("dag", "flat", "frames")


def word_guard(out, tcalc):
    if platform.system() != "Linux" or platform.machine() not in ("x86_64", "amd64"):
        print("Occurrence comparator: portable word equality", flush=True)
        return []
    leaves = [
        (
            "eqw",
            "native/leaves/eqw",
            "evidence-1",
            "69c5c9b2946a6951517230a15e476887001bbfe8c04166460103a8afcc3ad085",
        ),
        (
            "leb128",
            "native/reader",
            "evidence-leb128-x86",
            "1ab264af2689f050c582aa49be853c507bcad77a428f4c1dd6c8633fd9bb34da",
        ),
    ]
    asm = out / "occurrence_leaves.S"
    sections = []
    for name, directory, evidence, digest in leaves:
        source = tcalc / directory / (name + ".hol")
        m = re.fullmatch(
            r'\s*tisa_image "' + re.escape(name) + r'" `[^`]+` "([0-9a-f]+)" \[.*\];;\s*',
            source.read_text(),
            re.DOTALL,
        )
        if not m:
            raise ValueError(f"unexpected {name} HOL image declaration")
        image = bytes.fromhex(m[1])
        archived = source.parent / evidence / "sources" / source.name
        if (
            archived.read_bytes() != source.read_bytes()
            or hashlib.sha256(image).hexdigest() != digest
        ):
            raise ValueError(f"{name} bytes disagree with the proved image")
        body = ".byte " + ", ".join(hex(byte) for byte in image)
        sections.append(f""".text
.p2align 4
.globl tier0_p1_{name}, tier0_{name}_start, tier0_{name}_end
.hidden tier0_p1_{name}, tier0_{name}_start, tier0_{name}_end
.type tier0_p1_{name},@function
tier0_p1_{name}:
tier0_{name}_start:
{body}
tier0_{name}_end:
.size tier0_p1_{name}, .-tier0_p1_{name}
""")
    asm.write_text("".join(sections) + '.section .note.GNU-stack,"",@progbits\n')
    print(
        "Occurrence address decoder: LEB128_X86 (742 bytes); comparator: EQW_X86 (144 bytes)",
        flush=True,
    )
    return ["-DHOL_TIER0_EQW", "-I", tcalc / "tisa", asm]


def build(out, cetta, tcalc):
    with (out / "build.log").open("w") as log:
        subprocess.run(["lake", "build", TARGET], cwd=PROJECT, stdout=log, check=True)
    prefix = subprocess.check_output(
        ["lake", "env", "lean", "--print-prefix"], cwd=PROJECT, text=True
    ).strip()
    lib = out / "libholr_tier0.so"
    hol = cetta / "native/hol_light"
    subprocess.run(
        [
            os.environ.get("CC", "cc"),
            "-Wall",
            "-Wextra",
            "-Werror",
            "-std=c11",
            "-O2",
            "-fPIC",
            "-shared",
            "-D_POSIX_C_SOURCE=200809L",
            "-I",
            Path(prefix) / "include",
            "-I",
            cetta,
            "-I",
            hol,
            HERE / "holr_tier0.c",
            cetta / "src/native_sha256.c",
            *(hol / (s + ".c") for s in SOURCES),
            *word_guard(out, tcalc),
            "-lpthread",
            "-o",
            lib,
        ],
        cwd=cetta,
        check=True,
    )
    return lib


def replay(lib, mode, source, program, output, failure=None, max_depth=0):
    cmd = [
        "lake",
        "env",
        "lean",
        "--load-dynlib=" + str(lib),
        "--run",
        HERE / "TierZeroHOLR.lean",
        mode,
        source,
        program,
        output,
        str(max_depth),
    ]
    r = subprocess.run(cmd, cwd=PROJECT, check=False, capture_output=True, text=True)
    if failure:
        if (
            not r.returncode
            or failure not in r.stderr
            or (output.exists() and output.stat().st_size)
        ):
            raise RuntimeError(f"{mode}: wrong refusal: {r.stdout} {r.stderr}")
        if failure == "Tier-0 inference refused" and not re.search(r"unequal=[1-9]\d*", r.stderr):
            raise RuntimeError(f"{mode}: reordered parents did not reach the occurrence comparator")
    elif r.returncode:
        raise RuntimeError(f"{mode}: {r.stdout} {r.stderr}")
    return r.stdout.strip()


def nat_at(data, offset):
    start, value = offset, 0
    while offset < len(data) and offset - start < 9:
        byte = data[offset]
        value |= (byte & 127) << (7 * (offset - start))
        offset += 1
        if byte < 128:
            return value, offset
    raise ValueError("invalid address in occurrence program")


def reverse_premises(source, dest):
    """Change only the occurrence program. The independently licensed HOLR is identical."""
    with (
        source.open("rb") as original,
        mmap.mmap(original.fileno(), 0, access=mmap.ACCESS_READ) as data,
    ):
        if data[:5] != b"T0HP\x02":
            raise ValueError("bad occurrence program")
        pos = 5 + 64
        while pos < len(data):
            _, pos = nat_at(data, pos)
            count = data[pos + 1]
            pos += 2
            addresses = []
            for _ in range(count):
                start = pos
                value, pos = nat_at(data, pos)
                addresses.append((value, start, pos))
            if count == 2 and addresses[0][0] != addresses[1][0]:
                (_, start, mid), (_, _, end) = addresses
                with dest.open("wb") as target:
                    shutil.copyfileobj(original, target)
                    target.seek(start)
                    target.write(data[mid:end] + data[start:mid])
                return True
    return False


def duplicate_eta(wrong=False):
    """Two genuine ETA grants of the same formula have distinct axiom origins."""
    b = HolrBuilder(policy=1)
    bo, a, beta = b.bool(), b.tyvar("A"), b.tyvar("B")
    p = b.var("p", bo)
    identity = b.abs(p, p)
    truth = b.eq(identity, identity, b.fun(bo, bo))
    b.new_definition(b.eq(b.var("T", bo), truth, bo))
    pred_ty = b.fun(a, bo)
    pred, x = b.var("P", pred_ty), b.var("x", a)
    all_ty = b.fun(pred_ty, bo)
    all_body = b.abs(pred, b.eq(pred, b.abs(x, b.const("T", bo)), pred_ty))
    b.new_definition(b.eq(b.var("!", all_ty), all_body, all_ty))
    fn = b.fun(a, beta)
    t = b.var("t", fn)
    universal = b.const("!", b.fun(b.fun(fn, bo), bo))
    eta = b.comb(universal, b.abs(t, b.eq(b.abs(x, b.comb(t, x)), t, fn)))
    first, second = b.new_axiom(eta), b.new_axiom(eta)
    b.expect_axioms(second, [first if wrong else second])
    b.drop_thm(first)
    b.emit(second)
    b.drop_thm(second)
    return b, second


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument(
        "--proof",
        type=Path,
        default=WORKSPACE / "tcalc/reference/x86/proofs/certificates/ho_wrap_lams_correct.holr.zst",
    )
    parser.add_argument(
        "--stock-sequent",
        type=Path,
        required=True,
        help="independently obtained, structured stock HOL Light theorem JSON",
    )
    parser.add_argument(
        "--cetta-source", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104"
    )
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE / "tcalc")
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument(
        "--hol-max-depth",
        type=int,
        default=32768,
        help="registered kernel term-height budget for the packaged x86 proof",
    )
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="registered-", dir=args.output.resolve()))
    source = args.proof.resolve()
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        if source.suffix == ".zst":
            raw = Path(tmp) / "source.holr"
            with raw.open("xb") as f:
                subprocess.run(["zstd", "-dcq", source], stdout=f, check=True)
            source = raw
        check_programs(
            out,
            source,
            args.cetta_source.resolve(),
            json.loads(args.stock_sequent.read_text()),
            args.hol_max_depth,
            args.tcalc.resolve(),
        )


def check_programs(out, source, cetta, claim, max_depth=32768, tcalc=WORKSPACE / "tcalc"):
    """Run all three independently, reusing an existing stock source and input when available."""
    sys.path.insert(0, str(tcalc / "reference/holr"))
    from slice_holr import tcalc_observe

    subprocess.run(["make", "-s", "hol_tcalc"], cwd=tcalc, check=True)
    observed, _, root, _ = tcalc_observe(tcalc / "hol_tcalc", source, 0, "standard")
    if not matches_source(root.decode(), claim):
        raise ValueError("the standalone sequent differs from the independent stock theorem")
    expected_support = "root axiom slots" + "".join(f" {slot}" for slot in observed[1:])
    lib = build(out, cetta, tcalc)
    program = out / "source.program"
    replay(lib, "compile", source, program, out / "unused")
    mutant = out / "reordered.program"
    order_source = source
    if not reverse_premises(program, mutant):
        # A single ASSUME has no pair of premises to reorder. Exercise the
        # same discriminator on an actual licensed two-premise inference.
        ordered = HolrBuilder()
        p = ordered.var("p", ordered.bool())
        ordered.emit(ordered.eq_mp(ordered.refl(p), ordered.assume(p)))
        order_source = ordered.write(out / "ordered-example.holr")
        example = out / "ordered-example.program"
        replay(lib, "compile", order_source, example, out / "unused")
        if not reverse_premises(example, mutant):
            raise ValueError("the ordered control lacks its two distinct citations")
    with program.open("rb") as stream:
        header = stream.read(5 + 64)
    invalid_addresses = []
    for label, field in [
        ("truncated", b"\x80"),
        ("overlong", b"\x80\x00"),
        ("out-of-range", b"\x80" * 8 + b"\x40"),
    ]:
        invalid = out / (label + ".program")
        invalid.write_bytes(header + field)
        invalid_addresses.append(invalid)
    refused = HolrBuilder()
    b = refused.bool()
    p, q = refused.var("p", b), refused.var("q", b)
    # This application cites two live parents in their original order, but
    # EQ_MP requires its left-hand side to match the supplied theorem.
    refused.emit(refused.eq_mp(refused.refl(p), refused.assume(q)))
    semantic = refused.write(out / "bad-inference.holr")
    bad_code = out / "bad-inference.program"
    replay(lib, "compile", semantic, bad_code, out / "unused")
    grants = []
    for wrong in (False, True):
        sample, slot = duplicate_eta(wrong)
        path = sample.write(out / f"duplicate-eta-{wrong}.holr")
        code = out / f"duplicate-eta-{wrong}.program"
        replay(lib, "compile", path, code, out / "unused")
        grants.append((path, code, slot))
    for mode in MODES:
        good, bad = grants
        granted = replay(lib, mode, good[0], good[1], out / (mode + ".eta"))
        if granted.splitlines().count(f"root axiom slots {good[2]}") != 1:
            raise ValueError(f"{mode}: duplicate standard grants lost their occurrence identity")
        replay(lib, mode, bad[0], bad[1], out / (mode + ".wrong-grant"), "expect")
        output = out / (mode + ".root")
        started = time.monotonic()
        info = replay(lib, mode, source, program, output, max_depth=max_depth)
        if [line for line in info.splitlines() if line.startswith("root axiom slots")] != [
            expected_support
        ]:
            raise ValueError(
                f"{mode}: the native receiver and standalone source disagree on axiom origins"
            )
        seconds = time.monotonic() - started
        lines = output.read_text().splitlines()
        if len(lines) != 1 or not matches_source(lines[0], claim):
            raise ValueError(
                f"{mode}: the emitted theorem differs from the independent source sequent"
            )
        replay(
            lib,
            mode,
            order_source,
            mutant,
            out / (mode + ".invalid"),
            "Tier-0 inference refused",
            max_depth,
        )
        replay(lib, mode, semantic, bad_code, out / (mode + ".semantic"), "EQ_MP")
        replay(lib, mode, semantic, program, out / (mode + ".swapped"), "belongs to another source")
        for invalid in invalid_addresses:
            replay(
                lib,
                mode,
                source,
                invalid,
                out / (mode + ".address"),
                "occurrence program position",
                max_depth,
            )
        print(
            f"{mode}: {info}; {seconds:.2f} s including Lean startup; stock sequent matched; "
            "order, inference and source substitution controls passed",
            flush=True,
        )
    with program.open("rb") as stream:
        print("Occurrence program SHA-256:", hashlib.file_digest(stream, "sha256").hexdigest())


if __name__ == "__main__":
    main()
