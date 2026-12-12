#!/usr/bin/env python3
"""Check MMB sharing and allocation-sensitive refusals against the public MM0 specification."""
import argparse
import hashlib
import shlex
import shutil
import os
from pathlib import Path
import struct
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]


def run(args, *, expect=True, **kwargs):
    proc = subprocess.run([str(x) for x in args], capture_output=True, **kwargs)
    if (proc.returncode == 0) != expect:
        raise RuntimeError(f"{args[0]} returned {proc.returncode}\n"
                           + (proc.stdout + proc.stderr).decode(errors="replace")[-2000:])
    return proc.stdout


def replace_last(binary, payload):
    """Replace the last assertion's proof in a stripped MM0B, retaining its public declaration."""
    data = binary.read_bytes()
    if data[:5] != b"MM0B\x01" or int.from_bytes(data[32:40], "little") != 0:
        raise ValueError("expected stripped MM0B")
    at = struct.unpack_from("<I", data, 24)[0]
    while data[at] & 63:
        last = at
        width = (0, 1, 2, 4)[data[at] >> 6]
        size = int.from_bytes(data[at+1:at+1+width], "little")
        if size < width + 1 or at + size >= len(data):
            raise ValueError("bad statement length")
        at += size
    if data[last] & 63 != 6 or len(payload) + 2 > 255:
        raise ValueError("expected final short theorem")
    return data[:last] + bytes([0x46, len(payload) + 2]) + payload + bytes(5)


def replace_theorem_programs(file, replacements):
    data = file.read_bytes()
    if data[32:40] != bytes(8):
        raise ValueError("the proof replacement expects a stripped MMB")
    at = struct.unpack_from("<I", data, 24)[0]
    out = bytearray(data[:at])
    seen = 0
    replaced = 0
    while data[at] & 63:
        op = data[at] & 63
        width = (0, 1, 2, 4)[data[at] >> 6]
        size = int.from_bytes(data[at+1:at+1+width], "little")
        if size < width + 1 or at + size >= len(data):
            raise ValueError("invalid input statement")
        if op == 6 and seen in replacements:
            payload = replacements[seen]
            for w, flag in [(1, 0x40), (2, 0x80), (4, 0xc0)]:
                end = len(payload) + 1 + w
                if end < 1 << (8 * w):
                    out.extend(bytes([op | flag]) + end.to_bytes(w, "little") + payload)
                    break
            else:
                raise ValueError("MMB proof too long")
            replaced += 1
        else:
            out.extend(data[at:at+size])
        seen += int(op in {2, 6})
        at += size
    if replaced != len(replacements):
        raise ValueError("unmatched public assertion")
    return bytes(out) + bytes(5)


def stock_hol(hol, out):
    src = HERE.parent / "HOL/HOLLightTierZeroBridge.ml"
    if hashlib.sha256((hol/"fusion.ml").read_bytes()).hexdigest() != (
        "29544be92d9cc1e6b3b59ba5b210604b9a748366a68b3bcdc2619717d68fd98a"
    ):
        raise ValueError("HOL Light source pin differs")
    for f in [src, HERE/"NativeEqualityExchange.ml"]:
        shutil.copyfile(f, out/f.name)
    pp = f"camlp5r pa_lexer.cmo pa_extend.cmo q_MLast.cmo -I {shlex.quote(str(hol))} pa_j.cmo"
    cc = ["ocamlfind", "ocamlopt", "-package", "zarith,unix", "-I", hol, "-open", "Hol_lib", "-pp", pp]
    run(cc + ["-c", src.name], cwd=out)
    run(cc + ["-open", "HOLLightTierZeroBridge", "-c", "NativeEqualityExchange.ml"], cwd=out)
    target = out/"hol-equality"
    run(["ocamlfind", "ocamlopt", "-package", "zarith,unix", "-linkpkg", "-I", hol,
         hol/"hol_lib.cmxa", "HOLLightTierZeroBridge.cmx", "NativeEqualityExchange.cmx", "-o", target], cwd=out)
    output = run([target,out], cwd=out)
    if b"MM0_EQUALITY_NATIVE_OK" not in output:
        raise RuntimeError("native HOL equality controls did not finish")
    print(output.decode().splitlines()[-1])

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="directory for generated cases")
    parser.add_argument("--mm0-rs", type=Path, default=WORKSPACE/"repos/mm0/mm0-rs/target/release/mm0-rs")
    parser.add_argument("--hol-light", type=Path, default=WORKSPACE/"repos/hol-light")
    parser.add_argument("--cetta", type=Path, default=WORKSPACE/"hyperon/cetta-megalodon-source-20261104/cetta")
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="mmb-", dir=args.output.resolve()))
    tcalc = WORKSPACE / "tcalc"
    lean = HERE.parents[2] / "lean/mettapedia"
    mm0 = WORKSPACE / "repos/mm0"
    native = out / "mm0-c"
    run([os.environ.get("CC", "cc"), "-O2", mm0/"mm0-c/main.c", "-o", native])
    run(["make", "mmb_tcalc","hol_tcalc"], cwd=tcalc)
    run(["lake", "build", "Mettapedia.Logic.TierZero.Adequacy.MMBCompiler",
         "Mettapedia.Logic.TierZero.Adequacy.MM0HOLEquality",
         "Mettapedia.Logic.TierZero.Adequacy.HOLLightNativeReplay"], cwd=lean)

    def verify(spec, binary, valid):
        run([native, binary], input=spec.read_bytes(), expect=valid)
        run([tcalc/"mmb_tcalc", binary, spec], expect=valid)
        output = run(["lake", "env", "lean", "--run", HERE/"MMBProofTransport.lean", binary],
                     cwd=lean, expect=valid)
        print(f"{binary.name}: {'accepted' if valid else 'refused'}")
        return output

    eq = out / "EqualitySharing.mmb"
    run([args.mm0_rs, "compile", "-s", HERE/"EqualitySharing.mmu", eq])
    if eq.read_bytes() != (HERE/"EqualitySharing.mmb").read_bytes():
        raise ValueError("the compiler did not reproduce the published MMB specimen")
    print(verify(HERE/"EqualitySharing.mm0", eq, True).decode(), end="")
    report = run(["lake", "env", "lean", "--run", HERE/"MM0HOLExchange.lean", eq, out], cwd=lean)
    print(report.decode(), end="")
    if b"ordered HOL parents [[], [0, 0]]" not in report or b"ordered HOL parents [[], [], [0, 1]]" not in report:
        raise ValueError("the native specimen did not exercise sharing and premise order")
    for kind in ["dag","flat","frames"]:
        returned = out / (kind + "-returned.mmb")
        returned.write_bytes(replace_theorem_programs(eq, {
            i: (out/f"{i}.{kind}.commands").read_bytes() for i in [2,3]
        }))
        verify(HERE/"EqualitySharing.mm0", returned, True)
        for i in [2,3]:
            packet = out/f"{i}.{kind}.holr"
            native_hol = run([tcalc/"hol_tcalc","--policy","sealed","--print-emits",packet],cwd=tcalc).decode()
            cetta_hol = run([args.cetta.resolve(),"--lang","hol-light","--profile","sealed",packet]).decode()
            name, goal = native_hol.splitlines()[0].split("\t",1)
            if name != f"mm0.equality.{i}" or cetta_hol.splitlines()[0] != goal or "user_axioms=0" not in native_hol:
                raise ValueError("native replay changed the equality theorem")
    stock_hol(args.hol_light.resolve(),out)
    # A legitimate native theory with a different inference interface:
    # transitivity has its premises in the opposite order.
    other_mmu = out / "reordered.mmu"
    other_mmu.write_text((HERE/"EqualitySharing.mmu").read_text()
                         .replace("((eq a b) (eq b c))", "((eq b c) (eq a b))", 1)
                         .replace("(eq_trans (a b c) ab bc)", "(eq_trans (a b c) bc ab)"))
    other_spec = out / "reordered.mm0"
    other_spec.write_text((HERE/"EqualitySharing.mm0").read_text()
                          .replace("$ a = b $ > $ b = c $", "$ b = c $ > $ a = b $", 1))
    other = out / "reordered.mmb"
    run([args.mm0_rs, "compile", "-s", other_mmu, other])
    verify(other_spec, other, True)
    run(["lake", "env", "lean", "--run", HERE/"MM0HOLExchange.lean", other, out], cwd=lean, expect=False)
    # Bind the names and wrong assertion independently on both native checkers.
    altered = out / "wrong-spec.mm0"
    altered.write_text((HERE/"EqualitySharing.mm0").read_text().replace("$ a = c $;", "$ c = a $;"))
    run([native, eq], input=altered.read_bytes(), expect=False)
    run([tcalc/"mmb_tcalc", eq, altered], expect=False)

    spec = out / "Allocation.mm0"
    spec.write_text("provable sort wff; term p: wff; axiom ap: $ p $; theorem t: $ p $;\n")
    mmu = out / "Allocation.mmu"
    mmu.write_text("(sort wff provable)\n(term p () (wff ()))\n"
                   "(axiom ap () () (p))\n(theorem t () () (p) () (ap ()))\n")
    template = out / "allocation-base.mmb"
    run([args.mm0_rs, "compile", "-s", mmu, template])
    for name, commands, valid in [
        ("saved", [0x11, 0x12, 0x14, 0x17, 0x18, 0], True),
        ("copied", [0x10, 0x10, 0x14, 0x17, 0x18, 0], False),
        ("future-ref", [0x52, 1, 0x14, 0], False),
    ]:
        blob = out / (name + ".mmb")
        blob.write_bytes(replace_last(template, bytes(commands)))
        verify(spec, blob, valid)
    corpus = tcalc / "mm0-controls/ax5"
    for binary in sorted(corpus.glob("*.mmb")):
        verify(binary.with_suffix(".mm0"), binary, binary.stem == "fresh")
    from check_upstream_mmb import check_public
    tutorial = mm0 / "examples/tutorial"
    print(check_public(native, tcalc, lean, out, tutorial / "02-mm0-intro.mm0", tutorial / "03-mm1-intro.mmb"))
    print("Both native verifiers refused the wrong public MM0 specification. All MMB checks passed.")


if __name__ == "__main__":
    main()
