#!/usr/bin/env python3
"""Package 2c Item 5c verification gate: indexed inductive types, K-rule, and eta rules.

Verifies:
  1. All 19 end-to-end accepting Item-5c good Arena tutorials:
       043_eqType, 045_rbTreeDef, 069_eqRec, 071_rbTreeRef,
       075_typeSingletonRecReduction, 076_sortElimPropRec, 077_sortElimProp2Rec,
       078_boolRecEqns, 079_prodRecEqns, 099_ruleK, 104_proofIrrelevance,
       106_proofIrrelevanceWhnf, 108_unitEta1, 109_unitEta2, 110_unitEta3,
       114_funEta, 115_funEtaDep, 122_rtreeRecReduction, 123_accRecType
     via arenaMM0 --verify-mmb, independent scripts/arena_statements.lean, stock mm0-c,
     --check-license, and --replay-claims, plus MM1 primitive audits on 075 (singleton eta + iota),
     099 (K-rule via proof_irrel + iota), 108 (structure eta), and 114 (function eta).
  2. Forged k-flag, subsingleton-elimination (largeElim), indexed iota-rule, and metadata controls:
     ALL must REJECT (exit 1) via exportMatchesVInduct across --verify-mmb, --prove,
     and scripts/arena_statements.lean:
       - forged k=true on RBTree (non-Prop multi-ctor indexed)
       - forged k=true on Acc (Prop indexed with fields)
       - forged k=true on SortElimProp (Prop subsingleton with fields in indices)
       - forged k=false on Eq
       - forged largeElim (extra motive level param) on SortElimProp2.rec (largeElim=false)
       - forged dropped motive level param on SortElimProp.rec (largeElim=true)
       - forged Eq.rec iota-rule RHS
       - forged RBTree.rec iota-rule RHS
       - forged Acc numIndices=0
  3. All 9 bad indexed/K/eta/proof-irrelevance archive tutorials:
       053_inductInIndex, 100_ruleKbad, 101_ruleKAcc, 105_proofIrrelevanceBad,
       111_indexedUnitEta, 113_indexedStructEta, 116_funEtaBad,
       118_reflOccInIndex, 125_accRecNoEta
     plus synthetic well-typed reflexive-occurrence-in-index negative control (Spec.Check refusal):
     0 ACCEPT, 0 ERR (all DECLINE 2).
  4. Forged indexed Eq.rec iota-rule and PUnit eta-rule --check-license / --replay-claims controls:
     stock mm0-c accepts relative to forged spec; BOTH --check-license (1) and --replay-claims (1) REFUSE.
  5. Explicit verification of the 4 backend-limited Item-5c good tutorials
     (080_nRecReduction, 081_listRecReduction, 082_RBTree.id_spec, 124_accRecReduction):
       - independent scripts/arena_statements.lean accepts all 4;
       - stock mm0-rs accepts all 4 public statements (including 082 under scoped binder allocation,
         <= 27 public vars);
       - fuel exhaustion discipline (--fuel 4 on 075 -> DECLINE 2, never ERR 3).
  6. Per-tutorial --bench-mmb timing breakdown on representative Item-5c tutorials.

Inputs (command-line options; the gate reads no fixed local locations):
  --suite      The Lean Kernel Arena test suite: the archive `lean-arena-tests.tar.gz` from
               https://arena.lean-lang.org/ (Lean 4.36 exports in lean4export format, under
               `good/` and `bad/`), or a directory it was extracted to.
  --work       Work directory; default: a fresh temporary directory, removed afterwards.
"""

import argparse
import copy
import json
from pathlib import Path
import re
import shutil
import subprocess
import tarfile
import tempfile
import time

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[2]
LEAN = REPO / "lean/mettapedia"
ARENA_BIN = LEAN / ".lake/build/bin/arenaMM0"

META_OBJ = {
    "meta": {
        "exporter": {"name": "lean4export", "version": "3.1.0"},
        "format": {"version": "3.1.0"},
        "lean": {"githash": "611c117bfaf7b7ae1cfcf246ce6fba3079c26df9", "version": "4.27.0-rc1"},
    }
}

# (tutorial_stem, expected_mm0_theorems, mm1_audit_mode)
# mm1_audit_mode: None | "iota_eta" | "ruleK" | "struct_eta" | "fun_eta"
GOOD_5C = [
    ("043_eqType", 1, None),
    ("045_rbTreeDef", 1, None),
    ("069_eqRec", 1, None),
    ("071_rbTreeRef", 1, None),
    ("075_typeSingletonRecReduction", 2, "iota_eta"),
    ("076_sortElimPropRec", 1, None),
    ("077_sortElimProp2Rec", 2, None),
    ("078_boolRecEqns", 2, None),
    ("079_prodRecEqns", 2, None),
    ("099_ruleK", 2, "ruleK"),
    ("104_proofIrrelevance", 2, None),
    ("106_proofIrrelevanceWhnf", 3, None),
    ("108_unitEta1", 3, "struct_eta"),
    ("109_unitEta2", 2, None),
    ("110_unitEta3", 2, None),
    ("114_funEta", 3, "fun_eta"),
    ("115_funEtaDep", 3, None),
    ("122_rtreeRecReduction", 4, None),
    ("123_accRecType", 1, None),
]

BAD_5C = [
    ("053_inductInIndex", "inductive admission checker refused"),
    ("100_ruleKbad", "not convertible"),
    ("101_ruleKAcc", "not convertible"),
    ("105_proofIrrelevanceBad", "not convertible"),
    ("111_indexedUnitEta", "not convertible"),
    ("113_indexedStructEta", "not convertible"),
    ("116_funEtaBad", "not convertible"),
    ("118_reflOccInIndex", "could not synthesize field sort"),
    ("125_accRecNoEta", "not convertible"),
]

BENCH_5C = [
    ("043_eqType", 3),
    ("045_rbTreeDef", 3),
    ("069_eqRec", 3),
    ("071_rbTreeRef", 3),
    ("075_typeSingletonRecReduction", 3),
    ("076_sortElimPropRec", 3),
    ("077_sortElimProp2Rec", 3),
    ("099_ruleK", 1),
    ("104_proofIrrelevance", 3),
    ("108_unitEta1", 3),
    ("114_funEta", 3),
    ("115_funEtaDep", 3),
    ("123_accRecType", 3),
]


def run(*cmd, cwd=None, stdin=None, expect_code=0, expect_text=None):
    from verdict_check import assert_arena_verdict
    proc = subprocess.run(
        list(cmd),
        cwd=str(cwd) if cwd else None,
        input=stdin,
        text=True,
        capture_output=True,
    )
    assert_arena_verdict(cmd, proc)
    combined = (proc.stdout or "") + (proc.stderr or "")
    if expect_code is not None:
        allowed = expect_code if isinstance(expect_code, (tuple, list, set)) else (expect_code,)
        if proc.returncode not in allowed:
            raise RuntimeError(
                f"unexpected exit code {proc.returncode} (expected {allowed}) from {cmd}\n{combined}"
            )
    if expect_text is not None and expect_text not in combined:
        raise RuntimeError(f"expected {expect_text!r} in output of {cmd}\n{combined}")
    return proc


def join_spec(spec_text: str, core_text: str, alpha_text: str) -> str:
    alpha_body = alpha_text.replace('import "core.mm0";', "", 1)
    spec_body = spec_text.replace('import "alpha.mm0";', "", 1)
    return core_text.rstrip() + "\n\n" + alpha_body.strip() + "\n\n" + spec_body.strip() + "\n"


def load_archive_files(suite_path: Path, extract_dir: Path):
    good_files = {}
    bad_files = {}
    if suite_path.is_dir():
        for p in sorted(suite_path.rglob("*.ndjson")):
            rel = str(p.relative_to(suite_path))
            if "good/tutorial/" in rel:
                good_files[p.stem] = p
            elif "bad/tutorial/" in rel:
                bad_files[p.stem] = p
        return good_files, bad_files
    with tarfile.open(suite_path, "r:*") as tf:
        for m in sorted(tf.getmembers(), key=lambda x: x.name):
            if not m.name.endswith(".ndjson"):
                continue
            stem = Path(m.name).stem
            if "good/tutorial/" in m.name:
                out = extract_dir / "good" / f"{stem}.ndjson"
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_bytes(tf.extractfile(m).read())
                good_files[stem] = out
            elif "bad/tutorial/" in m.name:
                out = extract_dir / "bad" / f"{stem}.ndjson"
                out.parent.mkdir(parents=True, exist_ok=True)
                out.write_bytes(tf.extractfile(m).read())
                bad_files[stem] = out
    return good_files, bad_files


class NDJSONBuilder:
    """Interning lean4export 3.1.0 NDJSON builder for synthetic controls."""

    def __init__(self):
        self.records = [copy.deepcopy(META_OBJ)]
        self._names = {"": 0}
        self._next_in = 1
        self._lvls = {("zero",): 0}
        self._next_il = 1
        self._exprs = {}
        self._next_ie = 0

    def name(self, dotted: str) -> int:
        if dotted in self._names:
            return self._names[dotted]
        parts = dotted.split(".")
        pre = 0
        acc = ""
        for part in parts:
            acc = part if not acc else f"{acc}.{part}"
            if acc in self._names:
                pre = self._names[acc]
            else:
                nid = self._next_in
                self._next_in += 1
                if part.isdigit():
                    self.records.append({"in": nid, "num": {"pre": pre, "i": int(part)}})
                else:
                    self.records.append({"in": nid, "str": {"pre": pre, "str": part}})
                self._names[acc] = nid
                pre = nid
        return pre

    def lvl_zero(self) -> int:
        return 0

    def lvl_succ(self, inner: int) -> int:
        key = ("succ", inner)
        if key not in self._lvls:
            lid = self._next_il
            self._next_il += 1
            self.records.append({"il": lid, "succ": inner})
            self._lvls[key] = lid
        return self._lvls[key]

    def lvl_param(self, pname: str) -> int:
        nid = self.name(pname)
        key = ("param", nid)
        if key not in self._lvls:
            lid = self._next_il
            self._next_il += 1
            self.records.append({"il": lid, "param": nid})
            self._lvls[key] = lid
        return self._lvls[key]

    def lvl_max(self, a: int, b: int) -> int:
        key = ("max", a, b)
        if key not in self._lvls:
            lid = self._next_il
            self._next_il += 1
            self.records.append({"il": lid, "max": [a, b]})
            self._lvls[key] = lid
        return self._lvls[key]

    def lvl_imax(self, a: int, b: int) -> int:
        key = ("imax", a, b)
        if key not in self._lvls:
            lid = self._next_il
            self._next_il += 1
            self.records.append({"il": lid, "imax": [a, b]})
            self._lvls[key] = lid
        return self._lvls[key]

    def _intern_expr(self, key, body) -> int:
        if key not in self._exprs:
            eid = self._next_ie
            self._next_ie += 1
            obj = {"ie": eid}
            obj.update(body)
            self.records.append(obj)
            self._exprs[key] = eid
        return self._exprs[key]

    def bvar(self, idx: int) -> int:
        return self._intern_expr(("bvar", idx), {"bvar": idx})

    def sort(self, lid: int) -> int:
        return self._intern_expr(("sort", lid), {"sort": lid})

    def const(self, dotted: str, us=()) -> int:
        nid = self.name(dotted)
        ut = tuple(us)
        return self._intern_expr(("const", nid, ut), {"const": {"name": nid, "us": list(ut)}})

    def app(self, fn: int, arg: int) -> int:
        return self._intern_expr(("app", fn, arg), {"app": {"fn": fn, "arg": arg}})

    def appN(self, fn: int, args) -> int:
        cur = fn
        for a in args:
            cur = self.app(cur, a)
        return cur

    def lam(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._intern_expr(
            ("lam", nid, ty, body, bi),
            {"lam": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
        )

    def forallE(self, bname: str, ty: int, body: int, bi: str = "default") -> int:
        nid = self.name(bname)
        return self._intern_expr(
            ("forallE", nid, ty, body, bi),
            {"forallE": {"name": nid, "type": ty, "body": body, "binderInfo": bi}},
        )

    def import_inductive(self, src_path: Path, target_type_name: str):
        recs = [json.loads(l) for l in src_path.read_text(encoding="utf-8").splitlines() if l.strip()]
        nmap = {0: ""}
        lmap = {0: 0}
        emap = {}

        def resolve_name(old_id: int) -> str:
            return nmap[old_id]

        for o in recs:
            if "in" in o:
                oid = o["in"]
                if "str" in o:
                    pre = resolve_name(o["str"]["pre"])
                    s = o["str"]["str"]
                    nmap[oid] = s if not pre else f"{pre}.{s}"
                elif "num" in o:
                    pre = resolve_name(o["num"]["pre"])
                    i = o["num"]["i"]
                    nmap[oid] = str(i) if not pre else f"{pre}.{i}"
            elif "il" in o:
                oid = o["il"]
                if "succ" in o:
                    lmap[oid] = self.lvl_succ(lmap[o["succ"]])
                elif "param" in o:
                    lmap[oid] = self.lvl_param(resolve_name(o["param"]))
                elif "max" in o:
                    a, b = o["max"]
                    lmap[oid] = self.lvl_max(lmap[a], lmap[b])
                elif "imax" in o:
                    a, b = o["imax"]
                    lmap[oid] = self.lvl_imax(lmap[a], lmap[b])
            elif "ie" in o:
                oid = o["ie"]
                if "bvar" in o:
                    emap[oid] = self.bvar(o["bvar"])
                elif "sort" in o:
                    emap[oid] = self.sort(lmap[o["sort"]])
                elif "const" in o:
                    c = o["const"]
                    emap[oid] = self.const(resolve_name(c["name"]), [lmap[u] for u in c["us"]])
                elif "app" in o:
                    a = o["app"]
                    emap[oid] = self.app(emap[a["fn"]], emap[a["arg"]])
                elif "lam" in o:
                    l = o["lam"]
                    emap[oid] = self.lam(resolve_name(l["name"]), emap[l["type"]], emap[l["body"]], l.get("binderInfo", "default"))
                elif "forallE" in o:
                    f = o["forallE"]
                    emap[oid] = self.forallE(resolve_name(f["name"]), emap[f["type"]], emap[f["body"]], f.get("binderInfo", "default"))
            elif "inductive" in o:
                ind = o["inductive"]
                if any(resolve_name(t["name"]) == target_type_name for t in ind["types"]):
                    new_ind = {
                        "types": [
                            {
                                "name": self.name(resolve_name(t["name"])),
                                "levelParams": [self.name(resolve_name(lp)) for lp in t["levelParams"]],
                                "type": emap[t["type"]],
                                "numParams": t["numParams"],
                                "numIndices": t["numIndices"],
                                "all": [self.name(resolve_name(a)) for a in t["all"]],
                                "ctors": [self.name(resolve_name(c)) for c in t["ctors"]],
                                "numNested": t["numNested"],
                                "isRec": t["isRec"],
                                "isReflexive": t["isReflexive"],
                                "isUnsafe": t["isUnsafe"],
                            }
                            for t in ind["types"]
                        ],
                        "ctors": [
                            {
                                "name": self.name(resolve_name(c["name"])),
                                "levelParams": [self.name(resolve_name(lp)) for lp in c["levelParams"]],
                                "type": emap[c["type"]],
                                "induct": self.name(resolve_name(c["induct"])),
                                "cidx": c["cidx"],
                                "numParams": c["numParams"],
                                "numFields": c["numFields"],
                                "isUnsafe": c["isUnsafe"],
                            }
                            for c in ind["ctors"]
                        ],
                        "recs": [
                            {
                                "name": self.name(resolve_name(r["name"])),
                                "levelParams": [self.name(resolve_name(lp)) for lp in r["levelParams"]],
                                "type": emap[r["type"]],
                                "all": [self.name(resolve_name(a)) for a in r["all"]],
                                "numParams": r["numParams"],
                                "numIndices": r["numIndices"],
                                "numMotives": r["numMotives"],
                                "numMinors": r["numMinors"],
                                "rules": [
                                    {
                                        "ctor": self.name(resolve_name(ru["ctor"])),
                                        "nfields": ru["nfields"],
                                        "rhs": emap[ru["rhs"]],
                                    }
                                    for ru in r["rules"]
                                ],
                                "k": r["k"],
                                "isUnsafe": r["isUnsafe"],
                            }
                            for r in ind["recs"]
                        ],
                    }
                    self.records.append({"inductive": new_ind})
                    return
        raise RuntimeError(f"inductive type {target_type_name!r} not found in {src_path}")

    def add_def(self, name: str, level_params, ty: int, val: int, hints=None):
        self.records.append(
            {
                "def": {
                    "name": self.name(name),
                    "levelParams": [self.name(lp) for lp in level_params],
                    "type": ty,
                    "value": val,
                    "hints": hints if hints is not None else "opaque",
                    "safety": "safe",
                    "all": [self.name(name)],
                }
            }
        )

    def add_raw_inductive(self, t_name: str, level_params, np: int, ni: int, t_ty: int, ctors, rec_ty: int, rec_rules):
        lp_ids = [self.name(lp) for lp in level_params]
        t_id = self.name(t_name)
        ctor_ids = [self.name(cn) for cn, _ in ctors]
        self.records.append(
            {
                "inductive": {
                    "types": [
                        {
                            "name": t_id,
                            "levelParams": lp_ids,
                            "type": t_ty,
                            "numParams": np,
                            "numIndices": ni,
                            "all": [t_id],
                            "ctors": ctor_ids,
                            "numNested": 0,
                            "isRec": True,
                            "isReflexive": True,
                            "isUnsafe": False,
                        }
                    ],
                    "ctors": [
                        {
                            "name": self.name(cn),
                            "levelParams": lp_ids,
                            "type": cty,
                            "induct": t_id,
                            "cidx": idx,
                            "numParams": np,
                            "numFields": 2,
                            "isUnsafe": False,
                        }
                        for idx, (cn, cty) in enumerate(ctors)
                    ],
                    "recs": [
                        {
                            "name": self.name(f"{t_name}.rec"),
                            "levelParams": lp_ids,
                            "type": rec_ty,
                            "all": [t_id],
                            "numParams": np,
                            "numIndices": ni,
                            "numMotives": 1,
                            "numMinors": len(ctors),
                            "rules": rec_rules,
                            "k": False,
                            "isUnsafe": False,
                        }
                    ],
                }
            }
        )

    def write(self, path: Path) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in self.records) + "\n", encoding="utf-8")
        return path


def build_well_typed_refl_occ_in_index(good_files, out_path: Path) -> Path:
    """Synthetic well-typed inductive with recursive occurrence inside a reflexive field's index:
      inductive BadIdx : Type -> Type
      | mk : (a : Type) -> (N -> BadIdx (BadIdx a)) -> BadIdx a
    Must reach Spec.Check.checkDecl and be refused (`inductive admission checker refused`).
    """
    b = NDJSONBuilder()
    b.import_inductive(good_files["044_natDef"], "N")
    l0 = b.lvl_zero()
    l1 = b.lvl_succ(l0)
    Type0 = b.sort(l1)
    N_c = b.const("N")
    BadIdx = b.const("BadIdx")
    t_ty = b.forallE("a", Type0, Type0)
    # Under (a : Type), (n : N): #1 is a, so BadIdx #1 : Type and BadIdx (BadIdx #1) : Type
    h_ty = b.forallE("n", N_c, b.app(BadIdx, b.app(BadIdx, b.bvar(1))))
    ctor_ty = b.forallE("a", Type0, b.forallE("h", h_ty, b.app(BadIdx, b.bvar(1))))
    # Dummy well-scoped rec type (elaborator never reads exported recs; checkDecl runs before exportMatchesVInduct)
    b.add_raw_inductive("BadIdx", [], 0, 1, t_ty, [("BadIdx.mk", ctor_ty)], Type0, [])
    return b.write(out_path)


def verify_positive(label: str, ndjson_path: Path, expected_thms: int, audit_mode,
                    base_mmb: Path, work: Path, core_text: str, alpha_text: str, mm0_c: str):
    wdir = work / f"pos_{label}"
    wdir.mkdir(parents=True, exist_ok=True)
    t0 = time.perf_counter()
    run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(ndjson_path), str(wdir), expect_code=0, expect_text="ACCEPT:")
    dt = (time.perf_counter() - t0) * 1000.0
    out_mmb = wdir / "out.mmb"
    indep_mm0 = wdir / "indep.mm0"
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        str(ndjson_path), str(indep_mm0),
        cwd=LEAN, expect_code=0, expect_text=f"wrote {expected_thms} public MM0 statements",
    )
    run(mm0_c, str(out_mmb), stdin=join_spec(indep_mm0.read_text(encoding="utf-8"), core_text, alpha_text), expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(out_mmb), str(ndjson_path), expect_code=0, expect_text="ACCEPT: LICENSE OK")
    run(str(ARENA_BIN), "--replay-claims", str(out_mmb), str(ndjson_path), expect_code=0, expect_text="VERIFIED:")
    mmb_bytes = out_mmb.stat().st_size
    print(f"  PASS {label:32s}: thms={expected_thms:2d}  mmb={mmb_bytes:7d} B  time={dt:7.1f} ms")
    if audit_mode is not None:
        mm1_path = wdir / f"{label}.mm1"
        p_prove = run(str(ARENA_BIN), "--prove", str(base_mmb), str(ndjson_path), str(mm1_path), expect_code=0)
        txt = mm1_path.read_text(encoding="utf-8")
        if audit_mode == "iota_eta":
            if "(equation E " not in txt or "extra" not in txt:
                raise RuntimeError(f"{label}: expected licensed `equation` (eta+iota) facts and `extra` in MM1")
            print(f"  PASS {label:32s}: MM1 audit confirms licensed singleton `equation` (eta + iota) + `extra`")
        elif audit_mode == "ruleK":
            if "(equation E " not in txt or "proofIrrel" not in txt or "extra" not in txt:
                raise RuntimeError(f"{label}: expected `proofIrrel` + licensed `equation` + `extra` in K-rule MM1")
            print(f"  PASS {label:32s}: MM1 audit confirms K-rule derived via `proofIrrel` + licensed Eq.rec `equation`")
        elif audit_mode == "struct_eta":
            if "(equation E " not in txt or "extra" not in txt:
                raise RuntimeError(f"{label}: expected licensed PUnit eta `equation` + `extra` in MM1")
            print(f"  PASS {label:32s}: MM1 audit confirms PUnit/Unit structure eta via licensed `equation` + `extra`")
        elif audit_mode == "fun_eta":
            if "eta " not in txt and "(eta " not in txt:
                raise RuntimeError(f"{label}: expected core `eta` rule application in function-eta MM1")
            print(f"  PASS {label:32s}: MM1 audit confirms function eta via core `eta` primitive")
        return txt
    return None


def make_mutated_inductive(src_path: Path, out_path: Path, mutator) -> Path:
    recs = [json.loads(l) for l in src_path.read_text(encoding="utf-8").splitlines() if l.strip()]
    recs = mutator(recs)
    out_path.parent.mkdir(parents=True, exist_ok=True)
    out_path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in recs) + "\n", encoding="utf-8")
    return out_path


def verify_reject_all_entrypoints(tag: str, forged_path: Path, base_mmb: Path, work: Path, expect_substr: str):
    wdir = work / f"rej_{tag}"
    wdir.mkdir(parents=True, exist_ok=True)
    p1 = run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(forged_path), str(wdir / "vmmb"), expect_code=1, expect_text=expect_substr)
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(forged_path), str(wdir / "out.mm1"), expect_code=1, expect_text=expect_substr)
    run(
        "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
        str(forged_path), str(wdir / "out.mm0"),
        cwd=LEAN, expect_code=1, expect_text=expect_substr,
    )
    msg = (p1.stderr or p1.stdout).strip().splitlines()[-1]
    print(f"  PASS {tag:32s}: REJECT (1) on all 3 entrypoints ({msg[:82]})")


def split_mm1_theorems(mm1_text: str):
    parts = re.split(r"(?=^pub theorem )", mm1_text, flags=re.M)
    return [p.strip() for p in parts if p.strip().startswith("pub theorem ")]


def mm1_to_spec_theorem(pub_thm_text: str) -> str:
    m = re.match(r"^pub (theorem \S+)(.*?):\s*(\$[^$]+\$)\s*=", pub_thm_text, flags=re.S)
    if not m:
        raise RuntimeError(f"could not parse MM1 theorem header:\n{pub_thm_text[:400]}")
    head, binders_and_hyps, concl = m.group(1).strip(), m.group(2).strip(), m.group(3).strip()
    hyps = re.findall(r"\(\s*h\d+\s*:\s*(\$[^$]+\$)\s*\)", binders_and_hyps, flags=re.S)
    binders = re.sub(r"\(\s*h\d+\s*:\s*\$[^$]+\$\s*\)", "", binders_and_hyps, flags=re.S).strip()
    binders = re.sub(r"\s+", " ", binders)
    body = " >\n  ".join(hyps + [concl]) if hyps else concl
    return f"{head} {binders}:\n  {body};"


def inject_hyp(thm_text: str, hyp: str) -> str:
    m_h = re.match(
        r"^(pub theorem \S+\s+\(E:\s*world\)\s*)\{([^}]+):\s*expr\}(.*?)(:\s*\$[^$]+\$\s*=.*)$",
        thm_text,
        flags=re.S,
    )
    assert m_h, f"unexpected theorem header:\n{thm_text[:300]}"
    existing_vars = m_h.group(2).split()
    extra_vars = re.findall(r"\bx\d+\b", hyp)
    all_nums = sorted({int(v[1:]) for v in existing_vars + extra_vars if v.startswith("x") and v[1:].isdigit()})
    binders = " ".join(f"x{n}" for n in all_nums)
    return f"{m_h.group(1)}{{{binders}: expr}}{m_h.group(3)} (h99: {hyp}){m_h.group(4)}"


def verify_forged_binary_refused(tag: str, mm1_body: str, ndjson_path: Path, forge_dir: Path,
                                 core_text: str, alpha_text: str, mm0_rs: str, mm0_c: str):
    f_mm1 = forge_dir / f"{tag}.mm1"
    f_mmb = forge_dir / f"{tag}.mmb"
    f_mm1.write_text('import "alpha.mm0";\n\n' + mm1_body + "\n", encoding="utf-8")
    run(mm0_rs, "compile", str(f_mm1), str(f_mmb), cwd=forge_dir, expect_code=0)
    forged_thms = [mm1_to_spec_theorem(t) for t in split_mm1_theorems(mm1_body)]
    forged_spec = 'import "alpha.mm0";\n\n' + "\n\n".join(forged_thms) + "\n"
    run(mm0_c, str(f_mmb), stdin=join_spec(forged_spec, core_text, alpha_text), expect_code=0)
    run(str(ARENA_BIN), "--check-license", str(f_mmb), str(ndjson_path), expect_code=1)
    run(str(ARENA_BIN), "--replay-claims", str(f_mmb), str(ndjson_path), expect_code=1)
    print(f"  PASS {tag:32s}: stock mm0-c accepts forged spec; --check-license (1) & --replay-claims (1) REFUSE")


def run_bench_summary(label: str, ndjson_path: Path, base_mmb: Path, work: Path, iters: int):
    out_mmb = work / f"bench_{label}.mmb"
    p = run(str(ARENA_BIN), "--bench-mmb", str(base_mmb), str(ndjson_path), str(out_mmb), str(iters), expect_code=0)
    lines = p.stdout.splitlines()
    emit_line = next((l for l in lines if l.startswith("EMITTED:")), "")
    timings = {}
    for l in lines:
        if l.startswith("TIMING\t"):
            parts = l.split("\t")
            kv = dict(x.split("=", 1) for x in parts[2:] if "=" in x)
            timings[parts[1]] = float(kv.get("median_ms", "0"))
    tot = timings.get("produce_in_memory", 0.0)
    tx = timings.get("transport_and_extract", 0.0)
    pct = (100.0 * tx / tot) if tot > 0 else 0.0
    mmb_b = re.search(r"EMITTED:\s*(\d+)\s+MMB bytes", emit_line)
    bstr = f"{int(mmb_b.group(1)):7d} B" if mmb_b else "?"
    print(
        f"  {label:30s}: mmb={bstr}  total={tot:9.3f} ms  "
        f"dec+stmt={timings.get('decode_and_statements',0):6.3f}  recon={timings.get('reconstruct',0):6.3f}  "
        f"tx+ext={tx:9.3f} ({pct:4.1f}%)  cmds={timings.get('proof_commands',0):7.3f}  layout={timings.get('mmb_layout',0):6.3f}"
    )


def verify_induct_5c(suite_path: Path, work: Path, bench_iters: int):
    mm0_rs = shutil.which("mm0-rs")
    mm0_c = shutil.which("mm0-c")
    if not mm0_rs or not mm0_c:
        raise RuntimeError("stock mm0-rs and mm0-c must be on PATH")
    if not ARENA_BIN.is_file():
        raise RuntimeError(f"compiled binary {ARENA_BIN} not found; build arenaMM0 first")

    core_text = (HERE / "core.mm0").read_text(encoding="utf-8")
    alpha_text = (HERE / "alpha.mm0").read_text(encoding="utf-8")

    base_dir = work / "base"
    base_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", base_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", base_dir / "alpha.mm0")
    base_mm1 = base_dir / "base.mm1"
    base_mmb = base_dir / "base.mmb"
    base_mm1.write_text('import "alpha.mm0";\n', encoding="utf-8")
    run(mm0_rs, "compile", "-W", str(base_mm1), str(base_mmb), cwd=base_dir, expect_code=0)

    good_files, bad_files = load_archive_files(suite_path, work / "archive")

    # 1. All 19 end-to-end accepting Item-5c good archive tutorials
    print("=== 1. Good archive Item-5c indexed/K/eta tutorials (19 end-to-end ACCEPT) ===")
    mm1_by_label = {}
    for label, exp_thms, audit_mode in GOOD_5C:
        txt = verify_positive(label, good_files[label], exp_thms, audit_mode, base_mmb, work, core_text, alpha_text, mm0_c)
        if txt is not None:
            mm1_by_label[label] = txt

    # 2. Forged k-flag, subsingleton-elimination (largeElim), indexed iota-rule, and metadata controls (all REJECT 1)
    print("\n=== 2. Forged k-flag / largeElim / indexed iota / numIndices controls (all REJECT 1) ===")
    fdir = work / "forged_export"

    # 2a: Forged k=true on RBTree (3rd inductive in 045_rbTreeDef; non-Prop multi-ctor indexed)
    def mut_rbtree_k_true(recs):
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 3:
                    o["inductive"]["recs"][0]["k"] = True
        return recs
    p_rb_k = make_mutated_inductive(good_files["045_rbTreeDef"], fdir / "forged_rbtree_k_true.ndjson", mut_rbtree_k_true)
    verify_reject_all_entrypoints("forged_rbtree_k_true", p_rb_k, base_mmb, work, "k-flag mismatch")

    # 2b: Forged k=true on Acc (1st inductive in 123_accRecType; Prop indexed with fields)
    def mut_acc_k_true(recs):
        for o in recs:
            if "inductive" in o:
                o["inductive"]["recs"][0]["k"] = True
                break
        return recs
    p_acc_k = make_mutated_inductive(good_files["123_accRecType"], fdir / "forged_acc_k_true.ndjson", mut_acc_k_true)
    verify_reject_all_entrypoints("forged_acc_k_true", p_acc_k, base_mmb, work, "k-flag mismatch")

    # 2c: Forged k=true on SortElimProp (2nd inductive in 076_sortElimPropRec; Prop subsingleton with fields)
    def mut_sep_k_true(recs):
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 2:
                    o["inductive"]["recs"][0]["k"] = True
        return recs
    p_sep_k = make_mutated_inductive(good_files["076_sortElimPropRec"], fdir / "forged_sortElimProp_k_true.ndjson", mut_sep_k_true)
    verify_reject_all_entrypoints("forged_sortElimProp_k_true", p_sep_k, base_mmb, work, "k-flag mismatch")

    # 2d: Forged k=false on Eq (1st inductive in 043_eqType)
    def mut_eq_k_false(recs):
        for o in recs:
            if "inductive" in o:
                o["inductive"]["recs"][0]["k"] = False
                break
        return recs
    p_eq_k = make_mutated_inductive(good_files["043_eqType"], fdir / "forged_eq_k_false.ndjson", mut_eq_k_false)
    verify_reject_all_entrypoints("forged_eq_k_false", p_eq_k, base_mmb, work, "k-flag mismatch")

    # 2e: Forged largeElim on SortElimProp2.rec (2nd inductive in 077_sortElimProp2Rec; largeElim=false, forge extra universe param)
    def mut_sep2_forge_largeElim(recs):
        max_in = max((o["in"] for o in recs if "in" in o), default=0)
        new_u = max_in + 1
        out = []
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 2:
                    out.append({"in": new_u, "str": {"pre": 0, "str": "u_forged"}})
                    o2 = copy.deepcopy(o)
                    o2["inductive"]["recs"][0]["levelParams"] = [new_u] + o2["inductive"]["recs"][0]["levelParams"]
                    out.append(o2)
                else:
                    out.append(o)
            else:
                out.append(o)
        return out
    p_sep2_le = make_mutated_inductive(good_files["077_sortElimProp2Rec"], fdir / "forged_sortElimProp2_largeElim.ndjson", mut_sep2_forge_largeElim)
    verify_reject_all_entrypoints("forged_sortElimProp2_largeElim", p_sep2_le, base_mmb, work, "levelParams mismatch (largeElim=false")

    # 2f: Forged drop of largeElim motive universe param on SortElimProp.rec (2nd inductive in 076_sortElimPropRec; largeElim=true)
    # Replace Sort(u) with Sort(0) inside rec type so NDJSON decoding succeeds and exportMatchesVInduct catches largeElim=true!
    def mut_sep_drop_largeElim(recs):
        exprs = {o["ie"]: o for o in recs if "ie" in o}
        max_ie = max(exprs.keys())
        next_id = max_ie + 1
        sort0 = next_id; next_id += 1
        extra = [{"ie": sort0, "sort": 0}]
        def drop_param_sort(eid):
            nonlocal next_id
            e = exprs[eid]
            if "sort" in e and e["sort"] != 0 and e["sort"] != 1:
                return sort0
            if "forallE" in e:
                f = e["forallE"]
                nt = drop_param_sort(f["type"])
                nb = drop_param_sort(f["body"])
                if nt == f["type"] and nb == f["body"]:
                    return eid
                nid = next_id; next_id += 1
                extra.append({"ie": nid, "forallE": {**f, "type": nt, "body": nb}})
                return nid
            if "lam" in e:
                l = e["lam"]
                nt = drop_param_sort(l["type"])
                nb = drop_param_sort(l["body"])
                if nt == l["type"] and nb == l["body"]:
                    return eid
                nid = next_id; next_id += 1
                extra.append({"ie": nid, "lam": {**l, "type": nt, "body": nb}})
                return nid
            if "app" in e:
                a = e["app"]
                nf = drop_param_sort(a["fn"])
                na = drop_param_sort(a["arg"])
                if nf == a["fn"] and na == a["arg"]:
                    return eid
                nid = next_id; next_id += 1
                extra.append({"ie": nid, "app": {"fn": nf, "arg": na}})
                return nid
            return eid
        out = []
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 2:
                    o2 = copy.deepcopy(o)
                    r = o2["inductive"]["recs"][0]
                    assert len(r["levelParams"]) >= 1
                    r["levelParams"] = r["levelParams"][1:]
                    r["type"] = drop_param_sort(r["type"])
                    for ru in r["rules"]:
                        ru["rhs"] = drop_param_sort(ru["rhs"])
                    out.extend(extra)
                    out.append(o2)
                else:
                    out.append(o)
            else:
                out.append(o)
        return out
    p_sep_le = make_mutated_inductive(good_files["076_sortElimPropRec"], fdir / "forged_sortElimProp_drop_u.ndjson", mut_sep_drop_largeElim)
    verify_reject_all_entrypoints("forged_sortElimProp_drop_u", p_sep_le, base_mmb, work, "levelParams mismatch (largeElim=true")

    # 2g: Forged Eq.rec iota-rule RHS (in 069_eqRec, replace rule rhs body #0 with #1)
    def mut_eq_iota_rhs(recs):
        exprs = {o["ie"]: o for o in recs if "ie" in o}
        max_ie = max(exprs.keys())
        ind_rec = next(o["inductive"] for o in recs if "inductive" in o)
        rhs_id = ind_rec["recs"][0]["rules"][0]["rhs"]
        next_id = max_ie + 1
        extra = []
        # Peel leading lambdas of Eq.rec rule rhs (`λ α a P h, h`) and change body `#0` -> `#1`
        def mutate_body(eid):
            nonlocal next_id
            e = exprs[eid]
            if "lam" in e:
                nb = mutate_body(e["lam"]["body"])
                nid = next_id; next_id += 1
                extra.append({"ie": nid, "lam": {**e["lam"], "body": nb}})
                return nid
            nid = next_id; next_id += 1
            extra.append({"ie": nid, "bvar": 1})
            return nid
        new_rhs = mutate_body(rhs_id)
        out = []
        for o in recs:
            if "inductive" in o:
                out.extend(extra)
                o2 = copy.deepcopy(o)
                o2["inductive"]["recs"][0]["rules"][0]["rhs"] = new_rhs
                out.append(o2)
            else:
                out.append(o)
        return out
    p_eq_rhs = make_mutated_inductive(good_files["069_eqRec"], fdir / "forged_eq_iota_rhs.ndjson", mut_eq_iota_rhs)
    verify_reject_all_entrypoints("forged_eq_iota_rhs", p_eq_rhs, base_mmb, work, "computation rules disagree")

    # 2h: Forged RBTree.rec iota-rule RHS (in 071_rbTreeRef, swap 2nd rule rhs with 1st rule rhs)
    def mut_rbtree_iota_rhs(recs):
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 3:
                    rules = o["inductive"]["recs"][0]["rules"]
                    assert len(rules) == 3
                    rules[1]["rhs"] = rules[0]["rhs"]
        return recs
    p_rb_rhs = make_mutated_inductive(good_files["071_rbTreeRef"], fdir / "forged_rbtree_iota_rhs.ndjson", mut_rbtree_iota_rhs)
    verify_reject_all_entrypoints("forged_rbtree_iota_rhs", p_rb_rhs, base_mmb, work, "computation rules disagree")

    # 2i: Forged Acc numIndices=0 (in 123_accRecType)
    def mut_acc_num_indices(recs):
        for o in recs:
            if "inductive" in o:
                o["inductive"]["types"][0]["numIndices"] = 0
                break
        return recs
    p_acc_ni = make_mutated_inductive(good_files["123_accRecType"], fdir / "forged_acc_numIndices.ndjson", mut_acc_num_indices)
    verify_reject_all_entrypoints("forged_acc_numIndices", p_acc_ni, base_mmb, work, "disagrees with recomputed Block.typeInfo")

    # 3. All 9 bad indexed / K / eta / proof-irrel archive tutorials + synthetic well-typed reflOccInIndex (all DECLINE 2)
    print("\n=== 3. Bad indexed / K / eta / proof-irrel archive tutorials (9) + synthetic well-typed index-occ ===")
    for name, expect_sub in BAD_5C:
        p = run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(bad_files[name]), str(work / f"bad_{name}"), expect_code=2, expect_text=expect_sub)
        msg = (p.stderr or p.stdout).strip().splitlines()[-1]
        print(f"  PASS {name:32s}: DECLINE (2)  {msg[:84]}")

    syn_dir = work / "synthetic"
    wt_bad_idx = build_well_typed_refl_occ_in_index(good_files, syn_dir / "well_typed_refl_occ_in_index.ndjson")
    p_wt = run(
        str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(wt_bad_idx), str(work / "bad_wt_idx"),
        expect_code=2, expect_text="inductive admission checker refused",
    )
    print(f"  PASS {'well_typed_refl_occ_in_index':32s}: DECLINE (2)  {(p_wt.stderr or '').strip().splitlines()[-1][:84]}")

    # 4. Forged indexed Eq.rec iota-rule & PUnit eta-rule --check-license / --replay-claims controls
    print("\n=== 4. Forged Eq.rec iota & PUnit eta --check-license / --replay-claims controls ===")
    forge_dir = work / "forged_bin"
    forge_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", forge_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", forge_dir / "alpha.mm0")

    # Build minimal `[Eq, def useEq : ∀ (α : Type) (a : α), Eq α a a := λ α a, Eq.refl α a]`
    b_eq = NDJSONBuilder()
    b_eq.import_inductive(good_files["043_eqType"], "Eq")
    l0 = b_eq.lvl_zero()
    l1 = b_eq.lvl_succ(l0)
    Type0 = b_eq.sort(l1)
    Eq1 = b_eq.const("Eq", [l1])
    EqRefl1 = b_eq.const("Eq.refl", [l1])
    use_eq_ty = b_eq.forallE("α", Type0, b_eq.forallE("a", b_eq.bvar(0), b_eq.appN(Eq1, [b_eq.bvar(1), b_eq.bvar(0), b_eq.bvar(0)])))
    use_eq_val = b_eq.lam("α", Type0, b_eq.lam("a", b_eq.bvar(0), b_eq.appN(EqRefl1, [b_eq.bvar(1), b_eq.bvar(0)])))
    b_eq.add_def("useEq", [], use_eq_ty, use_eq_val)
    use_eq_path = b_eq.write(syn_dir / "use_eq.ndjson")
    use_eq_mm1 = forge_dir / "use_eq.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(use_eq_path), str(use_eq_mm1), expect_code=0)
    real_use_eq = split_mm1_theorems(use_eq_mm1.read_text(encoding="utf-8"))[0]

    # 4a: Mutate real Eq.rec iota-rule equation from 099_ruleK (uvars `(next (next zero))` -> `(next zero)`)
    eq_iota_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", mm1_by_label["099_ruleK"], flags=re.S)
        if "(next (next zero))" in h
    ]
    assert eq_iota_hyps, "expected Eq.rec iota-rule equation hypothesis in 099_ruleK.mm1"
    forged_eq_iota = eq_iota_hyps[0].replace("(equation E (next (next zero))", "(equation E (next zero)", 1)
    assert forged_eq_iota != eq_iota_hyps[0]
    verify_forged_binary_refused(
        "5c_forged_eq_iota_equation", inject_hyp(real_use_eq, forged_eq_iota), use_eq_path,
        forge_dir, core_text, alpha_text, mm0_rs, mm0_c,
    )

    # 4b: Mutate real PUnit eta-rule equation from 108_unitEta1 (uvars `(next zero)` -> `zero`)
    punit_eta_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", mm1_by_label["108_unitEta1"], flags=re.S)
        if "(next zero)" in h and "PUnit" in h
    ]
    if not punit_eta_hyps:
        # Fallback: pick any `(next zero)` equation from 108_unitEta1 (PUnit eta has 1 uvar, Unit delta has 0, rfl has 1)
        punit_eta_hyps = [
            h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", mm1_by_label["108_unitEta1"], flags=re.S)
            if "(equation E (next zero) (lam " in h
        ]
    assert punit_eta_hyps, "expected PUnit eta-rule equation hypothesis in 108_unitEta1.mm1"
    forged_punit_eta = punit_eta_hyps[0].replace("(equation E (next zero)", "(equation E zero", 1)
    assert forged_punit_eta != punit_eta_hyps[0]
    verify_forged_binary_refused(
        "5c_forged_punit_eta_equation", inject_hyp(real_use_eq, forged_punit_eta), use_eq_path,
        forge_dir, core_text, alpha_text, mm0_rs, mm0_c,
    )

    # 5. Explicit verification of the 4 backend-limited Item-5c good tutorials & fuel exhaustion discipline
    print("\n=== 5. Backend-limited Item-5c tutorials (080, 081, 082, 124) & fuel exhaustion ===")
    for name, exp_thms in [
        ("080_nRecReduction", 4),
        ("081_listRecReduction", 5),
        ("082_RBTree.id_spec", 4),
        ("124_accRecReduction", 2),
    ]:
        out_mm0 = work / f"stmt_{name}.mm0"
        run(
            "lake", "env", "lean", "--run", "scripts/arena_statements.lean",
            str(good_files[name]), str(out_mm0),
            cwd=LEAN, expect_code=0, expect_text=f"wrote {exp_thms} public MM0 statements",
        )
        full_mm0 = work / f"full_{name}.mm0"
        full_mm0.write_text(join_spec(out_mm0.read_text(encoding="utf-8"), core_text, alpha_text), encoding="utf-8")
        run(mm0_rs, "compile", str(full_mm0), str(work / f"full_{name}.mmb"), expect_code=0)
        print(f"  PASS {name:32s}: arena_statements OK ({exp_thms} thms) + stock mm0-rs OK")

    p_fuel_v = run(
        str(ARENA_BIN), "--verify-mmb", "--fuel", "4",
        str(base_mmb), str(good_files["075_typeSingletonRecReduction"]), str(work / "fuel_v"),
        expect_code=2, expect_text="DECLINE:",
    )
    run(
        str(ARENA_BIN), "--prove", "--fuel", "4",
        str(base_mmb), str(good_files["075_typeSingletonRecReduction"]), str(work / "fuel_p.mm1"),
        expect_code=2, expect_text="DECLINE:",
    )
    print(f"  PASS {'075 --fuel 4':32s}: DECLINE (2) on --verify-mmb & --prove ({(p_fuel_v.stderr or '').strip()[:68]})")

    # 6. Per-tutorial --bench-mmb timing breakdown
    print(f"\n=== 6. Per-tutorial --bench-mmb timings (1 warmup + measured iters) ===")
    for label, iters in BENCH_5C:
        run_bench_summary(label, good_files[label], base_mmb, work, min(iters, bench_iters))

    print("\nALL Package 2c Item 5c (indexed inductive types, K-rule, and eta rules) checks PASSED!")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument(
        "--suite",
        type=Path,
        required=True,
        help="Lean Kernel Arena test suite: lean-arena-tests.tar.gz from https://arena.lean-lang.org/ or a directory it was extracted to",
    )
    ap.add_argument(
        "--work",
        type=Path,
        default=None,
        help="work directory (default: a fresh temporary directory, removed afterwards)",
    )
    ap.add_argument("--iters", type=int, default=3, help="Benchmark iterations")
    args = ap.parse_args()
    work_tmp = None
    if args.work is None:
        work_tmp = tempfile.TemporaryDirectory(prefix="check_induct_5c_")
        args.work = Path(work_tmp.name)
    if args.work.exists():
        shutil.rmtree(args.work)
    args.work.mkdir(parents=True, exist_ok=True)
    verify_induct_5c(args.suite, args.work, args.iters)


if __name__ == "__main__":
    main()
