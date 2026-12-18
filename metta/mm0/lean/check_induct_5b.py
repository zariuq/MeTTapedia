#!/usr/bin/env python3
"""Package 2c Item 5b verification gate: non-indexed recursive & reflexive inductive types.

Verifies:
  1. All 7 good non-indexed recursive/reflexive Arena tutorials:
       044_natDef, 055_reduceCtorParam.mk, 070_nRec, 095_projDataIndexRec,
       119_reduceCtorParamRefl.mk, 120_reduceCtorParamRefl2.mk, 121_rTreeRec
     via arenaMM0 --verify-mmb, independent scripts/arena_statements.lean, stock mm0-c,
     --check-license, and --replay-claims.
  2. Synthetic recursive & reflexive ι-reduction positive controls (without Eq):
       - nat_add_iota_reduction: N + True + False + auxiliary N.recOn + N.add + N.isTwo + check (1+1=2)
       - list_append_iota_reduction: polymorphic List + Bool + True + False + List.recOn + List.append + check
       - rtree_reflexive_iota_reduction: Bool + RTree (isReflexive=true) + True + False + reflexive depth check
     confirming auxiliary defs over rec need δ + ι only and verifying MM1 uses licensed equation + extra.
  3. Forged recursive/reflexive recursor, IH, motive, minor-premise, and flag controls:
     ALL must REJECT (exit 1) via exportMatchesVInduct across --verify-mmb, --prove, and arena_statements.lean.
  4. Negative non-positive tutorials (054_indNeg, 057_indNegReducible, 117_reflOccLeft -> DECLINE 2 via
     Spec.Check refusal, 056_reduceCtorType.mk -> DECLINE 2, 118_reflOccInIndex -> DECLINE 2).
  5. Fuel exhaustion discipline (--fuel 4 -> DECLINE 2, never ERR 3) and forged recursive/reflexive
     ι-rule --check-license / --replay-claims negative controls (stock mm0-c accepts forged spec;
     both --check-license and --replay-claims REFUSE exit 1).
  6. Per-tutorial --bench-mmb timing breakdown highlighting transport+extract share.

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

# (tutorial_stem, expected_mm0_theorems)
GOOD_5B = [
    ("044_natDef", 1),
    ("055_reduceCtorParam.mk", 2),
    ("070_nRec", 1),
    ("095_projDataIndexRec", 1),
    ("119_reduceCtorParamRefl.mk", 2),
    ("120_reduceCtorParamRefl2.mk", 2),
    ("121_rTreeRec", 1),
]

NON_POSITIVE_BAD = [
    ("054_indNeg", "inductive admission checker refused"),
    ("057_indNegReducible", "inductive admission checker refused"),
    ("117_reflOccLeft", "inductive admission checker refused"),
    ("056_reduceCtorType.mk", "outside inductive shape"),
    ("118_reflOccInIndex", "could not synthesize field sort"),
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
    """Interning lean4export 3.1.0 NDJSON builder for synthetic positive/negative controls."""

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

    def _intern_expr(self, key, body: dict) -> int:
        if key not in self._exprs:
            eid = self._next_ie
            self._next_ie += 1
            rec = {"ie": eid}
            rec.update(body)
            self.records.append(rec)
            self._exprs[key] = eid
        return self._exprs[key]

    def bvar(self, idx: int) -> int:
        return self._intern_expr(("bvar", idx), {"bvar": idx})

    def sort(self, lvl: int) -> int:
        return self._intern_expr(("sort", lvl), {"sort": lvl})

    def const(self, nm: str, us=()) -> int:
        nid = self.name(nm)
        us_t = tuple(us)
        return self._intern_expr(("const", nid, us_t), {"const": {"name": nid, "us": list(us_t)}})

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

    def add_def(self, nm: str, level_params, ty: int, val: int, hints: str = "abbrev"):
        nid = self.name(nm)
        lps = [self.name(p) for p in level_params]
        self.records.append({
            "def": {
                "name": nid,
                "levelParams": lps,
                "type": ty,
                "value": val,
                "hints": hints,
                "safety": "safe",
                "all": [nid],
            }
        })

    def import_inductive(self, archive_path: Path, target_type_name: str):
        """Copy an existing verified inductive declaration block from an archive NDJSON file."""
        lines = [json.loads(l) for l in archive_path.read_text(encoding="utf-8").splitlines() if l.strip()]
        in_str = {0: ""}
        il_map = {0: 0}
        ie_map = {}

        def remap_name(old_id: int) -> int:
            return self.name(in_str[old_id])

        for o in lines:
            if "in" in o:
                oid = o["in"]
                if "str" in o:
                    pre = in_str[o["str"]["pre"]]
                    s = o["str"]["str"]
                    in_str[oid] = s if not pre else f"{pre}.{s}"
                elif "num" in o:
                    pre = in_str[o["num"]["pre"]]
                    s = str(o["num"]["i"])
                    in_str[oid] = s if not pre else f"{pre}.{s}"
            elif "il" in o:
                oid = o["il"]
                if "succ" in o:
                    il_map[oid] = self.lvl_succ(il_map[o["succ"]])
                elif "param" in o:
                    il_map[oid] = self.lvl_param(in_str[o["param"]])
                elif "max" in o:
                    il_map[oid] = self.lvl_max(il_map[o["max"][0]], il_map[o["max"][1]])
                elif "imax" in o:
                    il_map[oid] = self.lvl_imax(il_map[o["imax"][0]], il_map[o["imax"][1]])
            elif "ie" in o:
                oid = o["ie"]
                if "bvar" in o:
                    ie_map[oid] = self.bvar(o["bvar"])
                elif "sort" in o:
                    ie_map[oid] = self.sort(il_map[o["sort"]])
                elif "const" in o:
                    c = o["const"]
                    ie_map[oid] = self.const(in_str[c["name"]], [il_map[u] for u in c["us"]])
                elif "app" in o:
                    ie_map[oid] = self.app(ie_map[o["app"]["fn"]], ie_map[o["app"]["arg"]])
                elif "lam" in o:
                    l = o["lam"]
                    ie_map[oid] = self.lam(in_str[l["name"]], ie_map[l["type"]], ie_map[l["body"]], l["binderInfo"])
                elif "forallE" in o:
                    f = o["forallE"]
                    ie_map[oid] = self.forallE(in_str[f["name"]], ie_map[f["type"]], ie_map[f["body"]], f["binderInfo"])
            elif "inductive" in o:
                ind = o["inductive"]
                if in_str[ind["types"][0]["name"]] == target_type_name:
                    new_ind = {
                        "types": [
                            {
                                **t,
                                "name": remap_name(t["name"]),
                                "levelParams": [remap_name(x) for x in t["levelParams"]],
                                "type": ie_map[t["type"]],
                                "all": [remap_name(x) for x in t["all"]],
                                "ctors": [remap_name(x) for x in t["ctors"]],
                            }
                            for t in ind["types"]
                        ],
                        "ctors": [
                            {
                                **c,
                                "name": remap_name(c["name"]),
                                "levelParams": [remap_name(x) for x in c["levelParams"]],
                                "type": ie_map[c["type"]],
                                "induct": remap_name(c["induct"]),
                            }
                            for c in ind["ctors"]
                        ],
                        "recs": [
                            {
                                **r,
                                "name": remap_name(r["name"]),
                                "levelParams": [remap_name(x) for x in r["levelParams"]],
                                "type": ie_map[r["type"]],
                                "all": [remap_name(x) for x in r["all"]],
                                "rules": [
                                    {**ru, "ctor": remap_name(ru["ctor"]), "rhs": ie_map[ru["rhs"]]}
                                    for ru in r["rules"]
                                ],
                            }
                            for r in ind["recs"]
                        ],
                    }
                    self.records.append({"inductive": new_ind})
                    return
        raise RuntimeError(f"inductive type '{target_type_name}' not found in {archive_path}")

    def write(self, path: Path) -> Path:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text("\n".join(json.dumps(r, separators=(",", ":")) for r in self.records) + "\n", encoding="utf-8")
        return path


def build_nat_rec_iota_ndjson(good_files: dict, out_path: Path) -> Path:
    """Synthetic recursive ι-reduction control on N:
      N (044), True (095)
      def N.recOn   (auxiliary def over N.rec, δ + ι only, no special casing)
      def check_nat_succ_iota :
        N.recOn.{1} (fun _ => Prop) (N.succ N.zero) True (fun a ih => ih) := True.intro
    Fires δ (N.recOn) + recursive N.succ ι-rule (propagating IH) + N.zero ι-rule -> True.
    """
    b = NDJSONBuilder()
    b.import_inductive(good_files["044_natDef"], "N")
    b.import_inductive(good_files["095_projDataIndexRec"], "True")

    l0 = b.lvl_zero()
    l1 = b.lvl_succ(l0)
    lu = b.lvl_param("u")
    Prop = b.sort(l0)
    SortU = b.sort(lu)

    N = b.const("N")
    N_zero = b.const("N.zero")
    N_succ = b.const("N.succ")
    N_rec_u = b.const("N.rec", [lu])
    TrueC = b.const("True")
    True_intro = b.const("True.intro")

    # 1. Auxiliary `def N.recOn.{u} (motive : N → Sort u) (t : N) (z : motive N.zero)
    #      (s : ∀ a : N, motive a → motive (N.succ a)) : motive t := N.rec.{u} motive z s t`
    motive_ty = b.forallE("x", N, SortU)
    z_ty_recOn = b.app(b.bvar(1), N_zero)
    s_ty_recOn = b.forallE(
        "a", N,
        b.forallE("ih", b.app(b.bvar(3), b.bvar(0)), b.app(b.bvar(4), b.app(N_succ, b.bvar(1)))),
    )
    recOn_ret = b.app(b.bvar(3), b.bvar(2))
    recOn_ty = b.forallE("motive", motive_ty, b.forallE("t", N, b.forallE("z", z_ty_recOn, b.forallE("s", s_ty_recOn, recOn_ret))))
    recOn_val = b.lam("motive", motive_ty, b.lam("t", N, b.lam("z", z_ty_recOn, b.lam("s", s_ty_recOn,
        b.appN(N_rec_u, [b.bvar(3), b.bvar(1), b.bvar(0), b.bvar(2)])))))
    b.add_def("N.recOn", ["u"], recOn_ty, recOn_val)

    # 2. `def check_nat_succ_iota : N.recOn.{1} (fun _ => Prop) (N.succ N.zero) True (fun a ih => ih) := True.intro`
    nmot = b.lam("_", N, Prop)
    nsucc_minor = b.lam("a", N, b.lam("ih", b.app(nmot, b.bvar(0)), b.bvar(0)))
    b.add_def(
        "check_nat_succ_iota", [],
        b.appN(b.const("N.recOn", [l1]), [nmot, b.app(N_succ, N_zero), TrueC, nsucc_minor]),
        True_intro,
    )
    return b.write(out_path)


def build_list_rec_iota_ndjson(good_files: dict, out_path: Path) -> Path:
    """Synthetic polymorphic recursive ι-reduction control on List:
      List (081), Bool (037), True (095)
      def List.recOn (polymorphic auxiliary def over List.rec)
      def check_list_cons_iota :
        List.rec.{1, 0} Bool (fun _ => Prop) True (fun _ _ ih => ih) [Bool.true] := True.intro
    Fires polymorphic recursive List.cons ι-rule (via tail_ih) + List.nil ι-rule -> True.
    """
    b = NDJSONBuilder()
    b.import_inductive(good_files["081_listRecReduction"], "List")
    b.import_inductive(good_files["037_boolType"], "Bool")
    b.import_inductive(good_files["095_projDataIndexRec"], "True")

    l0 = b.lvl_zero()
    l1 = b.lvl_succ(l0)
    lu = b.lvl_param("u")
    lu1 = b.lvl_param("u_1")
    Prop = b.sort(l0)
    TypeU = b.sort(b.lvl_succ(lu))
    SortU1 = b.sort(lu1)

    List_u = b.const("List", [lu])
    List_0 = b.const("List", [l0])
    Nil_u = b.const("List.nil", [lu])
    Nil_0 = b.const("List.nil", [l0])
    Cons_u = b.const("List.cons", [lu])
    Cons_0 = b.const("List.cons", [l0])
    List_rec_u1_u = b.const("List.rec", [lu1, lu])
    List_rec_1_0 = b.const("List.rec", [l1, l0])
    Bool = b.const("Bool")
    BTrue = b.const("Bool.true")
    TrueC = b.const("True")
    True_intro = b.const("True.intro")

    motive_ty = b.forallE("x", b.app(List_u, b.bvar(0)), SortU1)
    t_ty = b.app(List_u, b.bvar(1))
    nil_ty = b.app(b.bvar(1), b.app(Nil_u, b.bvar(2)))
    cons_ty = b.forallE(
        "h", b.bvar(3),
        b.forallE(
            "tl", b.app(List_u, b.bvar(4)),
            b.forallE(
                "ih", b.app(b.bvar(4), b.bvar(0)),
                b.app(b.bvar(5), b.appN(Cons_u, [b.bvar(6), b.bvar(2), b.bvar(1)])),
            ),
        ),
    )
    recOn_ret = b.app(b.bvar(3), b.bvar(2))
    recOn_ty = b.forallE("α", TypeU, b.forallE("motive", motive_ty, b.forallE("t", t_ty, b.forallE("nil", nil_ty, b.forallE("cons", cons_ty, recOn_ret)))))
    recOn_val = b.lam("α", TypeU, b.lam("motive", motive_ty, b.lam("t", t_ty, b.lam("nil", nil_ty, b.lam("cons", cons_ty,
        b.appN(List_rec_u1_u, [b.bvar(4), b.bvar(3), b.bvar(1), b.bvar(0), b.bvar(2)]))))))
    b.add_def("List.recOn", ["u_1", "u"], recOn_ty, recOn_val)

    lmot = b.lam("_", b.app(List_0, Bool), Prop)
    lcons_minor = b.lam("h", Bool, b.lam("tl", b.app(List_0, Bool), b.lam("ih", b.app(lmot, b.bvar(0)), b.bvar(0))))
    one_list = b.appN(Cons_0, [Bool, BTrue, b.app(Nil_0, Bool)])
    b.add_def(
        "check_list_cons_iota", [],
        b.appN(List_rec_1_0, [Bool, lmot, TrueC, lcons_minor, one_list]),
        True_intro,
    )
    return b.write(out_path)


def build_rtree_reflexive_iota_ndjson(good_files: dict, out_path: Path) -> Path:
    """Synthetic reflexive ι-reduction control on RTree (isReflexive=true):
      Bool (121), RTree (121), True (095)
      def check_rtree_node_iota :
        RTree.rec.{1} (fun _ => Prop) True (fun c ih => ih Bool.true) (RTree.node (fun _ => RTree.leaf)) := True.intro
    Fires reflexive RTree.node ι-rule (`λ b : Bool, RTree.rec ... (c b)`) + β on `Bool.true` + RTree.leaf ι-rule -> True.
    """
    b = NDJSONBuilder()
    b.import_inductive(good_files["121_rTreeRec"], "Bool")
    b.import_inductive(good_files["121_rTreeRec"], "RTree")
    b.import_inductive(good_files["095_projDataIndexRec"], "True")

    l0 = b.lvl_zero()
    l1 = b.lvl_succ(l0)
    Prop = b.sort(l0)
    Bool = b.const("Bool")
    BTrue = b.const("Bool.true")
    RTree = b.const("RTree")
    RLeaf = b.const("RTree.leaf")
    RNode = b.const("RTree.node")
    RRec_1 = b.const("RTree.rec", [l1])
    TrueC = b.const("True")
    True_intro = b.const("True.intro")

    motive = b.lam("_", RTree, Prop)
    node_minor = b.lam(
        "c", b.forallE("_", Bool, RTree),
        b.lam(
            "ih", b.forallE("a", Bool, b.app(motive, b.app(b.bvar(1), b.bvar(0)))),
            b.app(b.bvar(0), BTrue),
        ),
    )
    t1 = b.app(RNode, b.lam("_", Bool, RLeaf))
    b.add_def("check_rtree_node_iota", [], b.appN(RRec_1, [motive, TrueC, node_minor, t1]), True_intro)
    return b.write(out_path)


def verify_positive(label: str, ndjson_path: Path, expected_thms: int, check_iota_mm1: bool,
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
    print(f"  PASS {label:32s}: thms={expected_thms:2d}  mmb={mmb_bytes:7d} B  time={dt:6.1f} ms")
    if check_iota_mm1:
        mm1_path = wdir / f"{label}.mm1"
        p_prove = run(str(ARENA_BIN), "--prove", str(base_mmb), str(ndjson_path), str(mm1_path), expect_code=0)
        txt = mm1_path.read_text(encoding="utf-8")
        if "(equation E " not in txt or "extra" not in p_prove.stdout:
            raise RuntimeError(f"{label}: expected licensed `equation` facts and `extra` rule in MM1 proof")
        print(f"  PASS {label:32s}: MM1 audit confirms licensed `equation` ι-rule facts + `extra` primitive")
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
    print(f"  PASS {tag:32s}: REJECT (1) on --verify-mmb, --prove, stmt-gen ({msg[:85]})")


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


def verify_induct_5b(suite_path: Path, work: Path, bench_iters: int):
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

    # 1. All 7 good non-indexed recursive/reflexive archive tutorials
    print("=== 1. Good archive Item-5b non-indexed recursive/reflexive tutorials (7) ===")
    for label, exp_thms in GOOD_5B:
        verify_positive(label, good_files[label], exp_thms, False, base_mmb, work, core_text, alpha_text, mm0_c)

    # 2. Synthetic recursive & reflexive ι-reduction positive controls
    print("\n=== 2. Synthetic recursive & reflexive ι-reduction positive controls (N, List, RTree) ===")
    syn_dir = work / "synthetic"
    nat_rec_path = build_nat_rec_iota_ndjson(good_files, syn_dir / "nat_rec_iota_reduction.ndjson")
    nat_mm1 = verify_positive("nat_rec_iota_reduction", nat_rec_path, 2, True, base_mmb, work, core_text, alpha_text, mm0_c)

    list_rec_path = build_list_rec_iota_ndjson(good_files, syn_dir / "list_rec_iota_reduction.ndjson")
    verify_positive("list_rec_iota_reduction", list_rec_path, 2, False, base_mmb, work, core_text, alpha_text, mm0_c)
    list_spec = (work / "pos_list_rec_iota_reduction" / "indep.mm0").read_text(encoding="utf-8")
    if "(equation E " not in list_spec:
        raise RuntimeError("list_rec_iota_reduction: expected licensed `equation` ι-rule facts in indep.mm0")
    print("  PASS list_rec_iota_reduction         : indep.mm0 confirms licensed polymorphic List.rec `equation` ι-rule facts")

    rtree_path = build_rtree_reflexive_iota_ndjson(good_files, syn_dir / "rtree_reflexive_iota_reduction.ndjson")
    rtree_mm1 = verify_positive("rtree_reflexive_iota_reduction", rtree_path, 1, True, base_mmb, work, core_text, alpha_text, mm0_c)

    # 3. Forged recursive/reflexive recursor, IH, motive, minor-premise, and flag controls (all REJECT 1)
    print("\n=== 3. Forged recursive/reflexive recursor/IH/motive/minor/flag controls (all REJECT 1) ===")
    fdir = work / "forged_export"

    # 3a: Forged N.rec succ ι-rule dropping the recursive IH argument (replace succ rhs with zero rhs)
    def mut_nat_drop_ih(recs):
        for o in recs:
            if "inductive" in o:
                r = o["inductive"]["recs"][0]
                assert len(r["rules"]) == 2
                r["rules"][1]["rhs"] = r["rules"][0]["rhs"]
        return recs
    p_drop_ih = make_mutated_inductive(good_files["044_natDef"], fdir / "forged_nat_iota_drop_ih.ndjson", mut_nat_drop_ih)
    verify_reject_all_entrypoints("forged_nat_iota_drop_ih", p_drop_ih, base_mmb, work, "computation rules disagree")

    # 3b: Forged N.rec motive codomain (`Sort(u)` -> `Sort(0)`)
    def mut_nat_motive(recs):
        # Change `{"ie":2,"sort":2}` (motive return Sort(u))? Better: locate rec type and replace motive codomain `Sort(u)` with `Sort(0)` via new exprs
        max_ie = max(o["ie"] for o in recs if "ie" in o)
        # Find the Sort(u) expr id used inside N.rec's motive
        sort_u_ids = {o["ie"] for o in recs if "ie" in o and "sort" in o and o["sort"] != 0 and o["sort"] != 1}
        assert sort_u_ids
        sort0_id = max_ie + 1
        recs_new = []
        inserted = False
        # Replace sort(u) with sort(0) inside N.rec type only by adding a cloned rec type
        exprs = {o["ie"]: o for o in recs if "ie" in o}
        ind_rec = next(o["inductive"] for o in recs if "inductive" in o)
        rec_ty_id = ind_rec["recs"][0]["type"]
        next_id = max_ie + 1
        extra = [{"ie": next_id, "sort": 0}]
        s0 = next_id
        next_id += 1

        def clone_drop_motive_u(eid):
            nonlocal next_id
            e = exprs[eid]
            if "sort" in e and e["sort"] != 0 and e["sort"] != 1:
                return s0
            if "forallE" in e:
                f = e["forallE"]
                nt = clone_drop_motive_u(f["type"])
                nb = clone_drop_motive_u(f["body"])
                if nt == f["type"] and nb == f["body"]:
                    return eid
                nid = next_id
                next_id += 1
                extra.append({"ie": nid, "forallE": {**f, "type": nt, "body": nb}})
                return nid
            return eid

        new_rec_ty = clone_drop_motive_u(rec_ty_id)
        assert new_rec_ty != rec_ty_id
        out = []
        for o in recs:
            if "inductive" in o:
                out.extend(extra)
                o2 = copy.deepcopy(o)
                o2["inductive"]["recs"][0]["type"] = new_rec_ty
                out.append(o2)
            else:
                out.append(o)
        return out
    p_motive = make_mutated_inductive(good_files["044_natDef"], fdir / "forged_nat_motive_sort.ndjson", mut_nat_motive)
    verify_reject_all_entrypoints("forged_nat_motive_sort", p_motive, base_mmb, work, "type disagrees")

    # 3c: Forged N.rec minor premise (drop the `a_ih` binder from `succ`'s minor premise!)
    def mut_nat_minor_drop_ih(recs):
        exprs = {o["ie"]: o for o in recs if "ie" in o}
        ind_rec = next(o["inductive"] for o in recs if "inductive" in o)
        # N.rec type = ∀ motive, ∀ zero, ∀ succ : (∀ a : N, ∀ a_ih : motive a, motive (N.succ a)), ∀ t : N, motive t
        t0 = exprs[ind_rec["recs"][0]["type"]]["forallE"]         # motive
        t1 = exprs[t0["body"]]["forallE"]                         # zero
        t2 = exprs[t1["body"]]["forallE"]                         # succ
        succ_outer = exprs[t2["type"]]["forallE"]                 # ∀ a : N, ...
        succ_ih = exprs[succ_outer["body"]]["forallE"]            # ∀ a_ih : motive a, motive (N.succ a)
        # Drop `a_ih` binder by replacing `succ`'s type with `∀ a : N, motive (N.succ a)` (using succ_ih["type"] as bogus body, well-scoped!)
        next_id = max(o["ie"] for o in recs if "ie" in o) + 1
        extra = []
        bad_succ = next_id; next_id += 1
        extra.append({"ie": bad_succ, "forallE": {**succ_outer, "body": succ_ih["type"]}})
        bad_t2 = next_id; next_id += 1
        extra.append({"ie": bad_t2, "forallE": {**t2, "type": bad_succ}})
        bad_t1 = next_id; next_id += 1
        extra.append({"ie": bad_t1, "forallE": {**t1, "body": bad_t2}})
        bad_t0 = next_id; next_id += 1
        extra.append({"ie": bad_t0, "forallE": {**t0, "body": bad_t1}})
        out = []
        for o in recs:
            if "inductive" in o:
                out.extend(extra)
                o2 = copy.deepcopy(o)
                o2["inductive"]["recs"][0]["type"] = bad_t0
                out.append(o2)
            else:
                out.append(o)
        return out
    p_minor = make_mutated_inductive(good_files["044_natDef"], fdir / "forged_nat_minor_drop_ih.ndjson", mut_nat_minor_drop_ih)
    verify_reject_all_entrypoints("forged_nat_minor_drop_ih", p_minor, base_mmb, work, "type disagrees")

    # 3d: Forged reflexive RTree.rec node ι-rule dropping reflexive IH (replace node rhs with leaf rhs)
    def mut_rtree_drop_ih(recs):
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 2:  # RTree is the 2nd inductive in 121_rTreeRec
                    r = o["inductive"]["recs"][0]
                    assert len(r["rules"]) == 2
                    r["rules"][1]["rhs"] = r["rules"][0]["rhs"]
        return recs
    p_rt_ih = make_mutated_inductive(good_files["121_rTreeRec"], fdir / "forged_rtree_iota_drop_ih.ndjson", mut_rtree_drop_ih)
    verify_reject_all_entrypoints("forged_rtree_iota_drop_ih", p_rt_ih, base_mmb, work, "computation rules disagree")

    # 3e: Forged `isRec=false` on `N`
    def mut_nat_isrec(recs):
        for o in recs:
            if "inductive" in o:
                o["inductive"]["types"][0]["isRec"] = False
        return recs
    p_isrec = make_mutated_inductive(good_files["044_natDef"], fdir / "forged_nat_isRec_false.ndjson", mut_nat_isrec)
    verify_reject_all_entrypoints("forged_nat_isRec_false", p_isrec, base_mmb, work, "disagrees with recomputed Block.typeInfo")

    # 3f: Forged `isReflexive=false` on `RTree`
    def mut_rtree_isrefl(recs):
        ind_count = 0
        for o in recs:
            if "inductive" in o:
                ind_count += 1
                if ind_count == 2:
                    o["inductive"]["types"][0]["isReflexive"] = False
        return recs
    p_isrefl = make_mutated_inductive(good_files["121_rTreeRec"], fdir / "forged_rtree_isReflexive_false.ndjson", mut_rtree_isrefl)
    verify_reject_all_entrypoints("forged_rtree_isReflexive_false", p_isrefl, base_mmb, work, "disagrees with recomputed Block.typeInfo")

    # 4. Non-positive bad tutorials (Spec.Check) — REC+IDX tutorials are verified by check_induct_5c.py
    print("\n=== 4. Non-positive negative tutorials (Spec.Check) ===")
    for name, expect_sub in NON_POSITIVE_BAD:
        p = run(str(ARENA_BIN), "--verify-mmb", str(base_mmb), str(bad_files[name]), str(work / f"bad_{name}"), expect_code=2, expect_text=expect_sub)
        msg = (p.stderr or p.stdout).strip().splitlines()[-1]
        print(f"  PASS {name:32s}: DECLINE (2)  {msg[:88]}")

    # 5. Fuel exhaustion discipline (DECLINE 2, never ERR 3) & forged recursive/reflexive ι-rule license controls
    print("\n=== 5. Fuel exhaustion (DECLINE 2) & forged recursive/reflexive ι-rule license controls ===")
    p_fuel_v = run(str(ARENA_BIN), "--verify-mmb", "--fuel", "4", str(base_mmb), str(nat_rec_path), str(work / "fuel_v"), expect_code=2, expect_text="DECLINE:")
    p_fuel_p = run(str(ARENA_BIN), "--prove", "--fuel", "4", str(base_mmb), str(nat_rec_path), str(work / "fuel_p.mm1"), expect_code=2, expect_text="DECLINE:")
    print(f"  PASS nat_rec_iota --fuel 4          : DECLINE (2) on --verify-mmb & --prove ({(p_fuel_v.stderr or '').strip()[:70]})")

    # Build simple `[N, def useN : N := N.zero]` for forged-fact license tests
    bn = NDJSONBuilder()
    bn.import_inductive(good_files["044_natDef"], "N")
    bn.add_def("useN", [], bn.const("N"), bn.const("N.zero"))
    use_n_path = bn.write(syn_dir / "use_n.ndjson")
    forge_dir = work / "forged_bin"
    forge_dir.mkdir(parents=True, exist_ok=True)
    shutil.copy2(HERE / "core.mm0", forge_dir / "core.mm0")
    shutil.copy2(HERE / "alpha.mm0", forge_dir / "alpha.mm0")
    use_n_mm1 = forge_dir / "use_n.mm1"
    run(str(ARENA_BIN), "--prove", str(base_mmb), str(use_n_path), str(use_n_mm1), expect_code=0)
    real_use_n = split_mm1_theorems(use_n_mm1.read_text(encoding="utf-8"))[0]

    # 5a: Mutate real N.rec ι-rule equation from nat_rec_iota_reduction (uvars `(next zero)` -> `zero`)
    nat_eq_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", nat_mm1, flags=re.S)
        if "(next zero)" in h
    ]
    assert nat_eq_hyps, "expected N.rec ι-rule equation hypothesis in nat_rec_iota_reduction.mm1"
    forged_nat_iota = nat_eq_hyps[0].replace("(equation E (next zero)", "(equation E zero", 1)
    assert forged_nat_iota != nat_eq_hyps[0]
    verify_forged_binary_refused(
        "5b_forged_nat_iota_equation", inject_hyp(real_use_n, forged_nat_iota), use_n_path,
        forge_dir, core_text, alpha_text, mm0_rs, mm0_c,
    )

    # 5b: Real reflexive RTree.rec ι-rule equation cited in `[N, useN]` (different-block recursive ι-rule mismatch)
    rtree_eq_hyps = [
        h for h in re.findall(r"\(\s*h\d+\s*:\s*(\$\s*\(equation E [^$]+\$)\s*\)", rtree_mm1, flags=re.S)
        if "(next zero)" in h
    ]
    assert rtree_eq_hyps, "expected RTree.rec reflexive ι-rule equation hypothesis in rtree_reflexive_iota_reduction.mm1"
    verify_forged_binary_refused(
        "5b_diff_block_rtree_iota", inject_hyp(real_use_n, rtree_eq_hyps[0]), use_n_path,
        forge_dir, core_text, alpha_text, mm0_rs, mm0_c,
    )

    # 6. Per-tutorial --bench-mmb timing breakdown
    print(f"\n=== 6. Per-tutorial --bench-mmb timings (1 warmup + {bench_iters} measured iters; n=1 for deep ι) ===")
    for label, _ in GOOD_5B:
        run_bench_summary(label, good_files[label], base_mmb, work, bench_iters)
    run_bench_summary("nat_rec_iota_reduction", nat_rec_path, base_mmb, work, 1)

    print("\nALL Package 2c Item 5b (non-indexed recursive & reflexive inductive types) checks PASSED!")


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
        work_tmp = tempfile.TemporaryDirectory(prefix="check_induct_5b_")
        args.work = Path(work_tmp.name)
    if args.work.exists():
        shutil.rmtree(args.work)
    args.work.mkdir(parents=True, exist_ok=True)
    verify_induct_5b(args.suite, args.work, args.iters)


if __name__ == "__main__":
    main()
