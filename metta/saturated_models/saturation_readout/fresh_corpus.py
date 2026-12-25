"""Freeze the fresh evaluation items before any tool runs on them.

  python3 -I -B fresh_corpus.py OUT_DIR --tptp TPTP --mptp DIR --frozen SURVEY.json [--per-pool 40]

Two independently sourced corpora, disjoint by problem family (DOMnnn) from the 158 survey problems and
never used by the surveys:

  A1  TPTP, satisfiable first-order problems with function symbols (SPC FOF_SAT_RFO*), all of them
  A2  TPTP, satisfiable clause sets with function symbols and a clause with two positive literals
      (CNF_SAT_RFO*, not Horn): genuine disjunction; the first PER_POOL by name in each SPC class
  B   MPTP (Mizar), the validation split of extended_mptp5k: the first PER_POOL problems by name, with the
      conjecture removed; the remaining premises are statements of the Mizar library, so the file is meant
      to be satisfiable, which the run will either confirm or not

Each item records its source, family, digest, SPC, and what is asked: whether the conjecture (A1: its
negation is in the problem; A2 and B: none) is entailed, and which model the readout proposes. Budgets and
routes are fixed here as well. The manifest is written once; the runner refuses to run if it changes.
"""
import argparse, hashlib, json, re
from pathlib import Path

BUDGET = {"eprover seconds": 5, "eprover memory MB": 2048, "vampire seconds": 5, "vampire memory MB": 2048,
          "fmb seconds": 5}
ROUTES = ["E SelectSmallestNegLit lpo", "E SelectSmallestNegLit kbo", "E SelectLargestNegLit lpo",
          "E SelectLargestNegLit kbo", "E NoSelection kbo", "Vampire AVATAR (default strategy)",
          "Vampire finite model building"]


def family(name):
    m = re.match(r"([A-Z]{3}\d{3})", name)
    return m[1] if m else name


def spc(path):
    head = path.open(errors="replace").read(9000)
    m = re.search(r"^% SPC\s*:\s*(\S+)", head, re.M)
    return m[1] if m else None


def digest(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("out", type=Path)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--mptp", type=Path, required=True)
    ap.add_argument("--frozen", type=Path, required=True)
    ap.add_argument("--per-pool", type=int, default=40)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    survey = json.loads(a.frozen.read_text())
    used = {e["name"] for e in survey["tptp"]}
    families = {family(n) for n in used}
    items = []
    a2 = {}
    for p in sorted((a.tptp / "Problems").glob("*/*.p")):
        s = spc(p)
        if not s or p.stem in used or family(p.stem) in families:
            continue
        if s.startswith("FOF_SAT_RFO"):
            items.append({"pool": "A1", "name": p.stem, "family": family(p.stem), "spc": s,
                          "file": str(p.relative_to(a.tptp)), "sha256": digest(p),
                          "question": "is the conjecture entailed (it is not: the problem is satisfiable)"})
        elif s.startswith("CNF_SAT_RFO"):
            text = p.read_text(errors="replace")
            m = re.search(r"Number of clauses\s*:\s*(\d+)\s*\(\s*(\d+)\s*unt;\s*(\d+)\s*nHn;", text)
            if m and int(m[3]) > 0:
                a2.setdefault(s, []).append(p)
    for s, ps in sorted(a2.items()):
        for p in ps[: a.per_pool]:
            items.append({"pool": "A2", "name": p.stem, "family": family(p.stem), "spc": s,
                          "file": str(p.relative_to(a.tptp)), "sha256": digest(p),
                          "question": "which model does the readout give, and is it a model of every clause"})
    src = a.mptp / "chainy_val_clean"
    mptp = sorted(q for q in src.rglob("*") if q.is_file())[: a.per_pool]
    mdir = a.out / "mptp-premises"
    mdir.mkdir(exist_ok=True)
    for q in mptp:
        text = q.read_text(errors="replace")
        kept = [st for st in re.findall(r"^fof\(.*?\)\.\s*$", text, re.M | re.S) if ",conjecture," not in st.replace(" ", "")]
        target = mdir / (q.name + ".p")
        target.write_text("\n".join(kept) + "\n")
        items.append({"pool": "B", "name": q.name, "family": q.name.split("__")[0] if "__" in q.name else q.name,
                      "source file": str(q.relative_to(a.mptp)), "source sha256": digest(q),
                      "file": str(target.relative_to(a.out)), "sha256": digest(target),
                      "premises": len(kept), "question": "which model does the readout give for the premises"})
    manifest = {"schema": "fresh-corpus/1", "budget": BUDGET, "routes": ROUTES,
                "excluded": {"survey problems": len(used), "survey families": len(families)},
                "pools": {k: sum(i["pool"] == k for i in items) for k in ("A1", "A2", "B")},
                "items": items}
    path = a.out / "manifest.json"
    if path.exists():
        raise SystemExit(f"{path} exists: the manifest is frozen")
    path.write_text(json.dumps(manifest, indent=1) + "\n")
    print(json.dumps(manifest["pools"]), "sha256", digest(path)[:16])


if __name__ == "__main__":
    main()
