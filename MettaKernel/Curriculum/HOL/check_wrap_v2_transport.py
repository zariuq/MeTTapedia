#!/usr/bin/env python3
"""Check the current linked HO WRAP machine theorem against stock HOL and all three receipt receivers."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from check_holr_tier0 import check_programs
from check_standard_support_transport import check_erasure
from check_wrap_lams_transport import check_full_root, check_receivers

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
THEOREM = "TCALC_X86_HO_V2_WRAP_LAMS_CORRECT"


def historical_contract(claim):
    """Undo just the four known V2 substitutions and compare the entire stock sequent."""
    num = ["op","num",[]]
    unary = ["op","fun",[num,num]]
    def numeral(n):
        body = ["const","_0",num]
        for bit in (bin(n)[2:] if n else ""):
            body = ["app",["const","BIT" + bit,unary],body]
        return ["app",["const","NUMERAL",unary],body]

    numbers = [(numeral(0x1511),numeral(0x14ca)),(numeral(11956),numeral(11816))]
    names = {"ho_v2_intern_contract":"ho_intern_contract","tcalc_x86_ho_v2_mc":"tcalc_x86_ho_mc"}
    def inverse(x):
        if not isinstance(x,list):
            return x
        if len(x) == 3 and x[0] == "const" and x[1] in names:
            return ["const",names[x[1]],x[2]]
        for new, old in numbers:
            if x == new:
                return old
        return [inverse(child) for child in x]
    original = {"hypotheses":claim["hypotheses"],"conclusion":inverse(claim["conclusion"])}
    text = json.dumps(original,ensure_ascii=False,separators=(",",":")) + "\n"
    if hashlib.sha256(text.encode()).hexdigest() != "97d55c1e4fcd04363d467b39f3243bedd6e55a0a8a3ca939bc8283c8fcd1a737":
        raise ValueError("the V2 stock theorem changed outside the image, entry, extent or callee contract")


def compare_receiver_outputs(out, native):
    readouts = dict(native)
    for mode in ("dag","flat","frames"):
        [readouts[mode]] = (out / (mode + ".root")).read_text().splitlines()
    if len(set(readouts.values())) != 1:
        raise ValueError("the five V2 theorem deliveries have different byte representations")
    for mode, value in native.items():
        (out / (mode + ".root")).write_text(value + "\n")
    print(f"All five delivered the same {len((out / 'dag.root').read_bytes())} bytes", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE / "tcalc")
    parser.add_argument("--cetta-source", type=Path, default=WORKSPACE / "hyperon/cetta-megalodon-source-20261104")
    parser.add_argument("--proof", type=Path)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--hol-max-depth", type=int, default=32768)
    args = parser.parse_args()
    args.output.mkdir(parents=True, exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="wrap-v2-", dir=args.output.resolve()))
    tcalc, cetta = args.tcalc.resolve(), args.cetta_source.resolve()
    proofs = tcalc / "reference/x86/proofs"
    source = (args.proof or proofs / "certificates/ho_v2_wrap_lams_correct.holr.zst").resolve()
    stock = out / "source-theorem.json"
    subprocess.run([sys.executable, proofs / "check_wrap_v2.py", "--out",out,
                    "--mettapedia", HERE.parents[2],"--stock-sequent",stock,"--cetta",cetta / "cetta","--tier0-exchange",out/"specialization"],
                   check=True)
    claim = json.loads(stock.read_text())
    if json.loads((out/"specialization/source-theorem.json").read_text()) != claim:
        raise ValueError("the specialization was derived from a different stock machine theorem")
    historical_contract(claim)
    subprocess.run(["make","-C",tcalc,"hol_tcalc"],check=True)
    check_receivers(tcalc,cetta/"cetta",out/"specialization",published_example=False)
    with tempfile.TemporaryDirectory(dir=out) as tmp:
        if source.suffix == ".zst":
            raw = Path(tmp) / "wrap.holr"
            with raw.open("xb") as f:
                subprocess.run(["zstd","-dcq",source],stdout=f,check=True)
            source = raw
        native = check_full_root(tcalc,cetta / "cetta",source,claim,args.hol_max_depth,theorem=THEOREM)
        check_erasure(tcalc,cetta / "cetta",source,Path(tmp),args.hol_max_depth,theorem=THEOREM)
        check_programs(out,source,cetta,claim,args.hol_max_depth,tcalc)
        compare_receiver_outputs(out,native)


if __name__ == "__main__":
    main()
