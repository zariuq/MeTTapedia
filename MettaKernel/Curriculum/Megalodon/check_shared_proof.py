#!/usr/bin/env python3
"""Replay a stock Megalodon tactic proof with scoped sharing and return proof terms to stock."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROJECT = HERE.parents[2]
WORKSPACE = PROJECT.parent


def run(cmd, *, cwd=None, reject=False):
    p = subprocess.run(cmd, cwd=cwd, capture_output=True, text=True)
    if p.returncode != (1 if reject else 0):
        raise ValueError(f"{Path(cmd[0]).name} exit {p.returncode}: {(p.stderr+p.stdout)[-700:]}")
    return p.stdout


def parsed(read, text):
    def value(x):
        if isinstance(x, list):
            return list(map(value, x))
        return json.loads(x) if x.startswith('"') or x.isdecimal() else x
    return list(map(value, read(text)))


def document(rows):
    items, names, theorem_names, pending = [], {}, [], None
    for r in rows:
        kind = r[0]
        if kind == "DEF" and pending is None and r[3] == 0:
            names[r[2]] = r[1]
            items.append(["DEF",r[2],r[4],r[5]])
        elif kind == "THM" and pending is None and r[4] == 0:
            pending = r
        elif kind == "PROOF" and pending is not None and len(pending) == 7 and pending[1] == r[1]:
            pending = [*pending, r[2]]
        elif kind == "QED" and pending is not None and len(pending) == 8:
            names[pending[2]] = pending[1]
            theorem_names.append(pending[1])
            items.append(["THM",pending[2],pending[5],pending[7]])
            pending = None
        elif kind not in {"DELTA","USESKNOWN"}:
            raise ValueError(f"unsupported stock declaration or event: {kind}")
    if pending is not None:
        raise ValueError("unclosed stock declaration")
    return items, names, theorem_names


def pretty(t, names, terms=(), hyps=()):
    tag, *a = t
    if tag in {"PROP","SET"}:
        return tag.lower()
    if tag == "DB":
        return terms[a[0]]
    if tag == "HYP":
        return hyps[a[0]]
    if tag in {"TMH","KNOWN"}:
        return names[a[0]]
    if tag in {"AR","IMP","AP","PTMAP","PPFAP"}:
        op = " -> " if tag in {"AR","IMP"} else " "
        return "(" + op.join(pretty(x,names,terms,hyps) for x in a) + ")"
    if tag in {"LAM","TLAM","ALL","PLAM"}:
        hyp = tag == "PLAM"
        name = f"hp{len(hyps)}" if hyp else f"vr{len(terms)}"
        annotation = pretty(a[0], names, terms, hyps)
        body = pretty(a[1], names, terms if hyp else (name,*terms), (name,*hyps) if hyp else hyps)
        start, sep = ("forall",", ") if tag == "ALL" else ("fun"," => ")
        return f"({start} {name} : {annotation}{sep}{body})"
    raise ValueError(f"unsupported stock syntax {tag}")


def live_document(cetta, source, theorem_names, *, reject=False):
    program = source.with_suffix(".metta")
    program.write_text('!(import! &self megalodon)\n'
                       f'!(case (mg:check-document () {json.dumps(str(source))} ((theory setmm))) '
                       '(((Megalodon.document $t $a $v $s $e) ($v $s $e))))\n')
    verdict = run([cetta/"cetta", "--lang", "petta", program], cwd=cetta).splitlines()[-1]
    if reject:
        if not verdict.startswith("((failed ") or "Unknown proof unlicensed" not in verdict:
            raise ValueError(f"wrong live document refusal: {verdict[:120]}")
    elif (not verdict.startswith("(verified ") or f"(verified {len(theorem_names)})" not in verdict
          or "(document-axioms 0)" not in verdict or
          any(not re.search(r'\(theorem "'+re.escape(n)+r'" [0-9]+ verified\)', verdict) for n in theorem_names)):
        raise ValueError(f"unverified live document: {verdict[:120]}")
    program.with_suffix(".verdict").write_text(verdict+"\n")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--source", type=Path, help="alternative monomorphic, grant-free stock document")
    parser.add_argument("--megalodon", type=Path, default=PROJECT/"megalodon")
    parser.add_argument("--cetta-source", type=Path, default=WORKSPACE/"hyperon/cetta-megalodon-source-20261104")
    parser.add_argument("--tcalc", type=Path, default=WORKSPACE/"tcalc")
    args = parser.parse_args()
    args.out.mkdir(parents=True,exist_ok=True)
    w = Path(tempfile.mkdtemp(dir=args.out.resolve(),prefix="mg-sharing-"))
    stock = args.megalodon.resolve()/"bin/megalodon"
    cetta = args.cetta_source.resolve()
    live = cetta/"runtime/megalodon/mg-check"
    spec = args.tcalc.resolve()
    helper = runpy.run_path(str(spec/"mg_manifest.py"))
    read = runpy.run_path(str(cetta/"tests/megalodon/compare_gslt_reader.py"))["parse_sexprs"]
    if args.source:
        text = args.source.read_text()
    else:
        original = (HERE/"02_tactics.mg").read_text()
        decl = re.search(r"^Definition and\b[^\n]*\n[^\n]*", original, re.M)[0]
        proofs = [re.search(r"^Theorem "+n+r"\b.*?^Qed\.", original, re.M|re.S)[0] for n in ("andI","test_claim")]
        text = "\n".join([decl, *proofs])+"\n"
    src = w/"original.mg"
    src.write_text(text)
    stock_rows = run([stock,"-setmm","-sexprinfo",src])
    admitted = run([live,"-setmm",src])
    rows = parsed(read, stock_rows)
    items, names, thms = document(rows)
    live_document(cetta,src,thms)
    if f"{len(thms)} checked ({len(thms)} verified)" not in admitted or "verdict: verified" not in admitted:
        raise ValueError("CeTTa did not verify every input theorem")
    source = w/"original.sexpr"
    source.write_text(stock_rows)
    manifest = w/"authority.json"
    manifest.write_text(json.dumps({"profile":"setmm","version":1,"theory_id":helper["THEORIES"]["setmm"],"imports":[]}))
    standalone = [sys.executable,spec/"mg_manifest.py","--profile","setmm","--manifest",manifest,
                  "--manifest-sha256",hashlib.sha256(manifest.read_bytes()).hexdigest()]
    run(["make","mg_tcalc"],cwd=spec)
    run([*standalone,source])
    wire, receipt = w/"source.json", w/"receipt.json"
    wire.write_text(json.dumps(items))
    lean = PROJECT/"lean/mettapedia"
    run(["lake","build","Mettapedia.Logic.TierZero.Adequacy.MegalodonManifest"],cwd=lean)
    cli = ["lake","env","lean","--run",HERE/"SharedProofExchange.lean"]
    run([*cli,wire,receipt],cwd=lean)
    checked = json.loads(receipt.read_text())
    source_proofs = [i[-1] for i in items if i[0]=="THM"]
    if len(checked) != len(thms):
        raise ValueError("incomplete proof history")
    for mode, name in enumerate(("dag","flat","frames")):
        returned = text
        for theorem, record, original_pf in zip(thms,checked,source_proofs,strict=True):
            actual = record["returned"][mode]
            if actual != original_pf:
                raise ValueError(f"{name} changed the stock proof term")
            pattern = r"(^Theorem "+re.escape(theorem)+r"\b[^\n]*\n).*?^Qed\."
            returned, n = re.subn(pattern,lambda m:m[1]+"exact "+pretty(actual,names)+".\nQed.",returned,
                                  count=1,flags=re.M|re.S)
            if n != 1:
                raise ValueError("cannot locate the theorem proof to return")
        file = w/(name+".mg")
        file.write_text(returned)
        live_document(cetta,file,thms)
        accepted = run([stock,"-setmm","-sexprinfo",file])
        if document(parsed(read,accepted))[0] != items or "verdict: verified" not in run([live,"-setmm",file]):
            raise ValueError(f"{name} return differs in the receiving kernel")
        file = w/(name+".sexpr")
        file.write_text(accepted)
        run([*standalone,file])
    if not args.source:
        if checked[-1]["repeated"] < 1:
            raise ValueError("test_claim lost its shared hypothesis")
        broken = w/"wrong.json"
        def missing(p):
            return ["KNOWN","unlicensed"] if p[0]=="KNOWN" else [p[0],*[missing(x) if isinstance(x,list) else x for x in p[1:]]]
        changed = json.loads(wire.read_text())
        changed[-1][-1] = missing(changed[-1][-1])
        broken.write_text(json.dumps(changed))
        run([*cli,broken,w/"bad.json"],cwd=lean,reject=True)
        invalid = w/"wrong.mg"
        invalid.write_text(text.replace("apply andI.","apply unlicensed."))
        run([stock,"-setmm",invalid],reject=True)
        live_document(cetta,invalid,thms,reject=True)
        corrupt = w/"wrong.sexpr"
        badrows = stock_rows.replace('(KNOWN "'+items[-2][1]+'")','(KNOWN "unlicensed")')
        if badrows == stock_rows:
            raise ValueError("did not alter a real source citation")
        corrupt.write_text(badrows)
        run([*standalone,corrupt],reject=True)
    print(json.dumps({"theorems":thms,"measurements":[{k:v for k,v in r.items() if k!="returned"} for r in checked],
                      "source_sha256":hashlib.sha256(src.read_bytes()).hexdigest(),"output":str(w)}))


if __name__ == "__main__":
    main()
