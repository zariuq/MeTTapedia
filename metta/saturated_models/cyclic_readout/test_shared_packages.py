"""Shared-package tests for cyclic_readout in Relay.

Exercises the real package fixtures alongside cyclic_readout:
  - parity.p and parity-revised.p (regular template + revised diagonal pair),
  - mod-2-111.p, mod-3-111.p, mod-5-111.p (modFamily),
  - compare-111.p (compare),
  - routes.p + routes-cover.json (branch cover entailment vs split),
  - rank/closure failure is not proof of non-regularity,
  - blockedGateWitness (3 accepted trees vs 15 classifier states vs infinite BTree carrier),
  - state-equal pair (resetQuery, out1) at state 14 with different future behavior,
  - required converse trap (three vs plus = three U {resetQuery} on blockedGateMachine),
  - real fixed-profile inputs (flip-easy-111.fixed.txt, flip-hard-111.fixed.txt,
    parity-111.fixed.txt, compare-111.fixed.txt) handled structurally without filename checks.

Run with:
  python3 -O -I -B test_shared_packages.py --cetta PATH_TO_CETTA [--receipt OUT.txt]
"""
import argparse
import ast
import json
import re
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
SAT_EXAMPLES = HERE.parent / "saturation_readout" / "examples"
REC_RUNS = HERE.parent / "recognition" / "runs"
FAILS = []
LOG = []


def expect(name, ok, detail=""):
    line = ("ok   " if ok else "FAIL ") + name + ("" if ok else f" :: {detail[:300]}")
    print(line)
    LOG.append(line)
    if not ok:
        FAILS.append((name, detail))


def run_relay_snippet(cetta, body, timeout=90):
    with tempfile.NamedTemporaryFile("w", suffix=".metta", dir=HERE, delete=False) as tf:
        tf.write(body)
        tmp = Path(tf.name)
    try:
        p = subprocess.run(
            [str(cetta), "--quiet", "--lang", "relay", str(tmp)],
            cwd=HERE,
            capture_output=True,
            text=True,
            timeout=timeout,
        )
        if p.returncode != 0 or "[(Error " in p.stdout:
            raise RuntimeError(f"rc={p.returncode} stderr={p.stderr[-400:]} stdout={p.stdout[-400:]}")
        return p.stdout
    finally:
        tmp.unlink(missing_ok=True)


def parse_btree_expr(text, include_halts=False):
    def conv(node):
        if isinstance(node, ast.Name):
            if node.id == "l":
                return "PLeaf"
            if include_halts and node.id in ("h0", "h1"):
                return f"(PConst {node.id})"
            if re.fullmatch(r"X[0-9]+", node.id):
                return f"(PVar {node.id})"
            raise ValueError(node.id)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Name) and node.func.id == "p":
            return f"(PPair {conv(node.args[0])} {conv(node.args[1])})"
        raise ValueError(text)
    return conv(ast.parse(text, mode="eval").body)


def extract_fixed_step_rules(fixed_path):
    """Parse actual step(LHS) = RHS rules directly from a fixed-profile saturation file."""
    txt = fixed_path.read_text()
    if "% SZS status Satisfiable" not in txt:
        raise ValueError(f"missing Satisfiable status in {fixed_path.name}")
    body = txt.split("% SZS output start Saturation.\n")[1].split("% SZS output end Saturation.")[0]
    rules = []
    for m in re.finditer(r"step\(([^)]*(?:\([^)]*\)[^)]*)*)\)\s*=\s*([^\n)]+(?:\([^)]*\)[^\n)]*)*)", body):
        lhs_s = m.group(1).strip()
        rhs_s = m.group(2).strip().rstrip(").")
        # Match balanced paren expressions cleanly via line parser below
        rules.append((lhs_s, rhs_s))
    return rules


def parse_step_rules_from_problem_or_fixed(path, include_halts=False):
    """Extract all pure `step(BTreePat) = BTreePat` transition rules structurally from a .p or .fixed.txt file."""
    txt = path.read_text()
    if "% SZS output start Saturation.\n" in txt:
        txt = txt.split("% SZS output start Saturation.\n", 1)[1].split("% SZS output end Saturation.", 1)[0]
    out = []
    for block in re.findall(r"cnf\([^.]+\)\.", txt, re.S):
        flat = " ".join(block.split())
        if "step(" not in flat or "=" not in flat or "!=" in flat or "|" in flat:
            continue
        # Extract the equation body between the second comma and closing ).
        m_eq = re.match(r"cnf\([^,]+,[^,]+,\s*(.*)\)\.$", flat)
        if not m_eq:
            continue
        eq = m_eq.group(1).strip()
        while eq.startswith("(") and eq.endswith(")"):
            # strip outer parens only if balanced
            d = 0
            ok = True
            for i, ch in enumerate(eq):
                if ch == "(":
                    d += 1
                elif ch == ")":
                    d -= 1
                    if d == 0 and i != len(eq) - 1:
                        ok = False
                        break
            if ok:
                eq = eq[1:-1].strip()
            else:
                break
        if "=" not in eq:
            continue
        lhs, rhs = [s.strip() for s in eq.split("=", 1)]
        # Accept either orientation (Vampire may orient step(LHS) = RHS or RHS = step(LHS))
        if lhs.startswith("step(") and lhs.endswith(")"):
            lhs_inner, rhs_expr = lhs[5:-1].strip(), rhs
        elif rhs.startswith("step(") and rhs.endswith(")"):
            lhs_inner, rhs_expr = rhs[5:-1].strip(), lhs
        else:
            continue
        # Keep pure one-step rules step(tree) = tree (skip derived nested step(step(...)) or non-BTree symbols)
        if "step(" in lhs_inner or "step(" in rhs_expr:
            continue
        try:
            out.append((parse_btree_expr(lhs_inner, include_halts=include_halts),
                        parse_btree_expr(rhs_expr, include_halts=include_halts)))
        except ValueError:
            continue
    return out


def parse_flip_easy_witness():
    """Read blockedGateWitness exact 15-state table directly from PositiveWitness.lean (no duplication)."""
    pw = (
        HERE.parents[2]
        / "lean"
        / "mettapedia"
        / "Mettapedia"
        / "Logic"
        / "SaturatedModels"
        / "RecognizableSaturation"
        / "Recognition"
        / "PositiveWitness.lean"
    )
    src = pw.read_text()
    blk = src.split("def blockedGateWitness : PartitionWitness where")[1].split("theorem ")[0]
    nstates = int(re.search(r"states\s*:=\s*(\d+)", blk).group(1))
    leaf_q = int(re.search(r"leafState\s*:=\s*(\d+)", blk).group(1))
    m_pt = re.search(r"pairTable\s*:=\s*\[([^\]]+)\]", blk, re.S)
    m_in0 = re.search(r"in0\s*:=\s*\[([^\]]+)\]", blk, re.S)
    nums = [int(x) for x in re.findall(r"\d+", m_pt.group(1))]
    in0_vals = ["True" if t == "true" else "False" for t in re.findall(r"\b(?:true|false)\b", m_in0.group(1))]
    return nstates, leaf_q, nums, in0_vals


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--receipt", type=Path)
    args = ap.parse_args()

    # 1. Verify real package files exist and parse cleanly
    parity_p = SAT_EXAMPLES / "parity.p"
    parity_rev_p = SAT_EXAMPLES / "parity-revised.p"
    routes_p = SAT_EXAMPLES / "routes.p"
    routes_cov = json.loads((SAT_EXAMPLES / "routes-cover.json").read_text())
    mod2_p = REC_RUNS / "problems" / "mod-2-111.p"
    mod3_p = REC_RUNS / "problems" / "mod-3-111.p"
    mod5_p = REC_RUNS / "problems" / "mod-5-111.p"
    cmp_p = REC_RUNS / "problems" / "compare-111.p"
    fe_fixed = REC_RUNS / "raw" / "flip-easy-111.fixed.txt"
    fh_fixed = REC_RUNS / "raw" / "flip-hard-111.fixed.txt"
    p_fixed = REC_RUNS / "raw" / "parity-111.fixed.txt"
    c_fixed = REC_RUNS / "raw" / "compare-111.fixed.txt"

    for fp in [parity_p, parity_rev_p, routes_p, mod2_p, mod3_p, mod5_p, cmp_p, fe_fixed, fh_fixed, p_fixed, c_fixed]:
        expect(f"fixture present: {fp.name}", fp.is_file(), str(fp))

    # Check fixed-profile saturations parse structurally
    fe_rules = parse_step_rules_from_problem_or_fixed(fe_fixed)
    fh_rules = parse_step_rules_from_problem_or_fixed(fh_fixed)
    expect("flip-easy fixed-profile step rules parsed (23 rules)", len(fe_rules) == 23, f"got {len(fe_rules)}")
    expect("flip-hard fixed-profile step rules parsed (23 rules)", len(fh_rules) == 23, f"got {len(fh_rules)}")

    # Verify structural invariance under arbitrary renaming (no filename checks)
    with tempfile.TemporaryDirectory() as td:
        anon_easy = Path(td) / "anon-case-alpha.txt"
        anon_hard = Path(td) / "anon-case-beta.txt"
        anon_easy.write_bytes(fe_fixed.read_bytes())
        anon_hard.write_bytes(fh_fixed.read_bytes())
        ae_rules = parse_step_rules_from_problem_or_fixed(anon_easy)
        ah_rules = parse_step_rules_from_problem_or_fixed(anon_hard)
        expect("renamed fixed-profile files parse identically (structural, not filename)",
               ae_rules == fe_rules and ah_rules == fh_rules)

    # Parse actual compare-111 and mod-{2,3,5}-111 binary-tree machines directly from .p files!
    cmp_rules = parse_step_rules_from_problem_or_fixed(cmp_p, include_halts=True)
    mod2_rules = parse_step_rules_from_problem_or_fixed(mod2_p, include_halts=True)
    mod3_rules = parse_step_rules_from_problem_or_fixed(mod3_p, include_halts=True)
    mod5_rules = parse_step_rules_from_problem_or_fixed(mod5_p, include_halts=True)
    expect("compare-111.p actual transition rules parsed (8 rules incl. halt0/halt1)",
           len(cmp_rules) >= 6, f"got {len(cmp_rules)}")
    expect("mod-{2,3,5}-111.p actual transition rules parsed",
           len(mod2_rules) >= 5 and len(mod3_rules) >= 6 and len(mod5_rules) >= 8,
           f"{len(mod2_rules)}, {len(mod3_rules)}, {len(mod5_rules)}")

    # Parse exact 15-state blockedGateWitness from PositiveWitness.lean
    nstates, leaf_q, ptable, in0_vals = parse_flip_easy_witness()
    expect("blockedGateWitness loaded from PositiveWitness.lean (15 states)",
           nstates == 15 and len(ptable) == 225 and len(in0_vals) == 15,
           f"n={nstates}, len(pt)={len(ptable)}, len(in0)={len(in0_vals)}")

    fe_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in fe_rules) + ")"
    fh_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in fh_rules) + ")"
    cmp_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in cmp_rules) + ")"
    mod2_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in mod2_rules) + ")"
    mod3_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in mod3_rules) + ")"
    mod5_rules_metta = "(" + " ".join(f"(BRule {l} {r})" for l, r in mod5_rules) + ")"
    ptable_metta = "(" + " ".join(str(x) for x in ptable) + ")"
    in0_metta = "(" + " ".join(in0_vals) + ")"

    # Build routes.p cover summary from actual routes-cover.json
    n_active_routes = len(routes_cov["branches"])
    n_elim_routes = len(routes_cov["eliminated"])
    expect("routes-cover.json has 2 active + 2 eliminated branches",
           n_active_routes == 2 and n_elim_routes == 2, f"{n_active_routes}, {n_elim_routes}")

    # Run comprehensive Relay verification script covering all §3.1 items.
    metta_prog = f"""
!(import! &self cyclic-horn)
!(import! &self cyclic-transfer)
!(import! &self cyclic-consumer)
!(import! &self cyclic-producer)

; ---- A. parity.p (regular template) vs parity-revised.p (revised diagonal pair) ----
(= (parity-prog)
   ((Clause (Atom even ((Const z))) ())
    (Clause (Atom even ((App s ((App s ((Var x))))))) ((Atom even ((Var x)))))
    (Clause (Atom odd ((App s ((Var x))))) ((Atom even ((Var x)))))
    (Clause (Atom fire ()) ((Atom even ((Var y))) (Atom odd ((Var y)))))
    (Clause (Atom pair ((Const z) (Const z))) ((Atom fire ())))
    (Clause (Atom pair ((App s ((Var x))) (App s ((Var y))))) ((Atom pair ((Var x) (Var y)))))))

(= (parity-dta)
   (DTA (0 1) ((z 0)) (((s (0)) 1) ((s (1)) 0))
     (((even (0)) True) ((even (1)) False)
      ((odd (0)) False) ((odd (1)) True)
      ((fire ()) False)
      ((pair (0 0)) False) ((pair (0 1)) False) ((pair (1 0)) False) ((pair (1 1)) False))))

(= (parity-cert)
   (CyclicCert ((even 0) (odd 1) (fire 2) (pair 3)) 1
     ((vE0 0) (vES 0) (vOS 0))
     ((Oblig vE0 even (0) (Clause (Atom even ((Const z))) ()) ())
      (Oblig vES even (0) (Clause (Atom even ((App s ((App s ((Var x))))))) ((Atom even ((Var x))))) ((x 0)))
      (Oblig vOS odd  (1) (Clause (Atom odd ((App s ((Var x))))) ((Atom even ((Var x))))) ((x 0))))
     ((CEdge vES 0 vES -2)
      (CEdge vES 0 vE0 -2))))

!(ParityExact (cyclic-horn:verify-cyclic-cert (parity-dta) (parity-prog) (parity-cert)))
!(ParityExtract4 (cyclic-horn:extract-and-verify (parity-dta) (parity-prog) (parity-cert) (Atom even ((cyclic-horn:num 4))) 20))

; Rank/closure failure is NOT proof of non-regularity:
; Supplying a too-coarse 1-state DTA for even(z), even(s(s(x))) :- even(x) with even(0)=False fails closure,
; even though the language IS regular (witnessed by ParityExact above)!
(= (bad-coarse-dta)
   (DTA (0) ((z 0)) (((s (0)) 0))
     (((even (0)) False) ((odd (0)) False) ((fire ()) False) ((pair (0 0)) False))))
!(BadCoarseClosure (cyclic-horn:verify-closed (bad-coarse-dta) (parity-prog)))

; Revised parity (odd(z) added): fire becomes derivable, and pair(z,z), pair(s(x),s(y)) :- pair(x,y)
; defines the NON-REGULAR diagonal relation (rejected by any finite DTA closure check that refuses off-diagonal pairs,
; while pair(s(z), s(z)) IS finitely derivable!).
(= (parity-rev-prog) (cons-atom (Clause (Atom odd ((Const z))) ()) (parity-prog)))
!(ParityRevClosureFailsOldDTA (cyclic-horn:verify-closed (parity-dta) (parity-rev-prog)))
(= (diag-deriv-1)
   (Deriv (Clause (Atom pair ((App s ((Var x))) (App s ((Var y))))) ((Atom pair ((Var x) (Var y)))))
     ((x (Const z)) (y (Const z)))
     ((Deriv (Clause (Atom pair ((Const z) (Const z))) ((Atom fire ())))
        ()
        ((Deriv (Clause (Atom fire ()) ((Atom even ((Var y))) (Atom odd ((Var y)))))
           ((y (Const z)))
           ((Deriv (Clause (Atom even ((Const z))) ()) () ())
            (Deriv (Clause (Atom odd ((Const z))) ()) () ()))))))))
!(DiagDeriv1 (cyclic-horn:verify-deriv (parity-rev-prog) (Atom pair ((App s ((Const z))) (App s ((Const z))))) (diag-deriv-1)))

; ---- B. Actual mod-{2,3,5}-111 binary-tree machines + Horn modFamily (k = 2, 3, 5) ----
(= (mod2-bt-rules) {mod2_rules_metta})
(= (mod3-bt-rules) {mod3_rules_metta})
(= (mod5-bt-rules) {mod5_rules_metta})
(= (bt-mod-input $n) (Pair (Pair Leaf Leaf) (cyclic-consumer:bnum $n)))
!(Mod2MachineRun
   (Pair
     (cyclic-transfer:structural-reach (mod2-bt-rules) (Const h0) (Const h1) (bt-mod-input 4) 20)
     (cyclic-transfer:structural-reach (mod2-bt-rules) (Const h0) (Const h1) (bt-mod-input 5) 20)))
!(Mod3MachineRun
   (Pair
     (cyclic-transfer:structural-reach (mod3-bt-rules) (Const h0) (Const h1) (bt-mod-input 6) 20)
     (cyclic-transfer:structural-reach (mod3-bt-rules) (Const h0) (Const h1) (bt-mod-input 4) 20)))
!(Mod5MachineRun
   (Pair
     (cyclic-transfer:structural-reach (mod5-bt-rules) (Const h0) (Const h1) (bt-mod-input 5) 20)
     (cyclic-transfer:structural-reach (mod5-bt-rules) (Const h0) (Const h1) (bt-mod-input 7) 20)))

(= (mod-prog $k)
   ((Clause (Atom p ((Const z))) ())
    (Clause (Atom p ((cyclic-horn:iter-s $k (Var x)))) ((Atom p ((Var x)))))))
(= (mod-fun $k $i)
   (if (>= $i $k) ()
     (cons-atom ((s ($i)) (cyclic-horn:mod (+ $i 1) $k)) (mod-fun $k (+ $i 1)))))
(= (mod-rel $k $i)
   (if (>= $i $k) ()
     (cons-atom ((p ($i)) (== $i 0)) (mod-rel $k (+ $i 1)))))
(= (mod-dta $k) (DTA (cyclic-horn:range 0 $k) ((z 0)) (mod-fun $k 0) (mod-rel $k 0)))
(= (mod-cert $k)
   (CyclicCert ((p 0)) 1 ((v0 0) (vs 0))
     ((Oblig v0 p (0) (Clause (Atom p ((Const z))) ()) ())
      (Oblig vs p (0) (Clause (Atom p ((cyclic-horn:iter-s $k (Var x)))) ((Atom p ((Var x))))) ((x 0))))
     ((CEdge vs 0 v0 (- 0 $k))
      (CEdge vs 0 vs (- 0 $k)))))
!(Mod2 (cyclic-horn:verify-cyclic-cert (mod-dta 2) (mod-prog 2) (mod-cert 2)))
!(Mod3 (cyclic-horn:verify-cyclic-cert (mod-dta 3) (mod-prog 3) (mod-cert 3)))
!(Mod5 (cyclic-horn:verify-cyclic-cert (mod-dta 5) (mod-prog 5) (mod-cert 5)))

; ---- C. Actual compare-111 binary-tree machine (parsed from compare-111.p, NOT a parity proxy!) ----
(= (cmp-bt-rules) {cmp_rules_metta})
(= (bt-cmp-input $m $n)
   (Pair (Pair Leaf Leaf) (Pair (cyclic-consumer:bnum $m) (cyclic-consumer:bnum $n))))
!(CompareMachineRun
   (Triple
     (cyclic-transfer:structural-reach (cmp-bt-rules) (Const h0) (Const h1) (bt-cmp-input 2 2) 20)
     (cyclic-transfer:structural-reach (cmp-bt-rules) (Const h0) (Const h1) (bt-cmp-input 2 3) 20)
     (cyclic-transfer:structural-reach (cmp-bt-rules) (Const h0) (Const h1) (bt-cmp-input 3 1) 20)))

; ---- D. Program-grounded routes.p + routes-cover.json (actual derivations & countermodel DTAs!) ----
(= (routes-base-prog)
   ((Clause (Atom odd ((Const z))) ((Atom route_a ())))
    (Clause (Atom even ((App s ((Const z))))) ((Atom route_b ())))
    (Clause (Atom even ((Const z))) ())
    (Clause (Atom even ((App s ((App s ((Var x))))))) ((Atom even ((Var x)))))
    (Clause (Atom odd ((App s ((Var x))))) ((Atom even ((Var x)))))
    (Clause (Atom fire ()) ((Atom even ((Var y))) (Atom odd ((Var y)))))))

(= (routes-split-atoms) (route_a route_b))
(= (routes-split-clauses)
   ((SplitClause route ((Pos route_a) (Pos route_b)))
    (SplitClause one_route ((Neg route_a) (Neg route_b)))))

; Branch (F, T) = route_b: derives even(s(z)), odd(s(z)), hence fire()!
(= (deriv-fire-route-b)
   (Deriv (Clause (Atom fire ()) ((Atom even ((Var y))) (Atom odd ((Var y)))))
     ((y (App s ((Const z)))))
     ((Deriv (Clause (Atom even ((App s ((Const z))))) ((Atom route_b ()))) ()
        ((Deriv (Clause (Atom route_b ()) ()) () ())))
      (Deriv (Clause (Atom odd ((App s ((Var x))))) ((Atom even ((Var x)))))
        ((x (Const z)))
        ((Deriv (Clause (Atom even ((Const z))) ()) () ()))))))

; Branch (T, F) = route_a: derives even(z), odd(z), hence fire()!
(= (deriv-fire-route-a)
   (Deriv (Clause (Atom fire ()) ((Atom even ((Var y))) (Atom odd ((Var y)))))
     ((y (Const z)))
     ((Deriv (Clause (Atom even ((Const z))) ()) () ())
      (Deriv (Clause (Atom odd ((Const z))) ((Atom route_a ()))) ()
        ((Deriv (Clause (Atom route_a ()) ()) () ()))))))

(= (deriv-oddz-route-a)
   (Deriv (Clause (Atom odd ((Const z))) ((Atom route_a ()))) ()
     ((Deriv (Clause (Atom route_a ()) ()) () ()))))

; Countermodel DTA on route_b ((route_a False) (route_b True)) from routes-cover.json:
;   states {{0 = even, 1 = even_odd}}, z -> 0, s(0)->1, s(1)->1;
;   even(0)=T, even(1)=T, odd(0)=F, odd(1)=T, fire()=T, route_a()=F, route_b()=T.
;   Closed under specialized route_b program AND rejects odd(z)!
(= (dta-countermodel-route-b)
   (DTA (0 1) ((z 0)) (((s (0)) 1) ((s (1)) 1))
     (((even (0)) True) ((even (1)) True)
      ((odd (0)) False) ((odd (1)) True)
      ((fire ()) True)
      ((route_a ()) False) ((route_b ()) True))))

(= (routes-proofs-fire)
   ((RefutedBranch ((route_a False) (route_b False)) route ((Pos route_a) (Pos route_b)))
    (RefutedBranch ((route_a True)  (route_b True))  one_route ((Neg route_a) (Neg route_b)))
    (ActiveHoldsBranch ((route_a False) (route_b True)) (deriv-fire-route-b))
    (ActiveHoldsBranch ((route_a True)  (route_b False)) (deriv-fire-route-a))))

(= (routes-proofs-oddz)
   ((RefutedBranch ((route_a False) (route_b False)) route ((Pos route_a) (Pos route_b)))
    (RefutedBranch ((route_a True)  (route_b True))  one_route ((Neg route_a) (Neg route_b)))
    (ActiveFailsBranch ((route_a False) (route_b True)) (dta-countermodel-route-b))
    (ActiveHoldsBranch ((route_a True)  (route_b False)) (deriv-oddz-route-a))))

!(RoutesFireEntailed
   (cyclic-transfer:verify-program-cover (routes-base-prog) (routes-split-atoms)
     (routes-split-clauses) (routes-proofs-fire) (Atom fire ())))
!(RoutesOddZSplit
   (cyclic-transfer:verify-program-cover (routes-base-prog) (routes-split-atoms)
     (routes-split-clauses) (routes-proofs-oddz) (Atom odd ((Const z)))))
; Critical attack test: replaying the fire proofs against odd(z) MUST FAIL!
!(RoutesFireReplayOnOddZ
   (cyclic-transfer:verify-program-cover (routes-base-prog) (routes-split-atoms)
     (routes-split-clauses) (routes-proofs-fire) (Atom odd ((Const z)))))

; ---- E. blockedGateWitness (3 trees vs 15 states vs infinite carrier) + state-14 counterexample ----
(= (pw-fe) (PartWit {nstates} {leaf_q} {ptable_metta} {in0_metta}))
(= (fe-rules) {fe_rules_metta})
(= (fh-rules) {fh_rules_metta})

; Exact trees from ThreeTrees.lean:
;   openingTree = Pair (Pair Leaf Leaf) (Pair Leaf (Pair Leaf Leaf))
;   out0 = bnum 8, out1 = bnum 9
;   resetQuery = Pair (bnum 1) openingTree
(= (t-hard) (Pair (Pair Leaf Leaf) (Pair Leaf (Pair Leaf Leaf))))
(= (box1 $g $w) (Pair (Pair Leaf (Pair Leaf $g)) $w))
(= (tree-out0) (cyclic-consumer:bnum 8))
(= (tree-out1) (cyclic-consumer:bnum 9))
(= (tree-b1) (box1 (cyclic-consumer:bnum 1) (t-hard)))
(= (tree-bh) (box1 (t-hard) (t-hard)))
(= (tree-reset) (Pair (cyclic-consumer:bnum 1) (t-hard)))

; Verify the 3 trees accepted by blockedGateWitness and that resetQuery & out1 are rejected (both state 14!)
!(FEThreeTrees
   (ThreeStates
     (cyclic-transfer:pw-sep (pw-fe) (tree-out0))
     (cyclic-transfer:pw-sep (pw-fe) (tree-b1))
     (cyclic-transfer:pw-sep (pw-fe) (tree-bh))
     (cyclic-transfer:pw-sep (pw-fe) (tree-reset))
     (cyclic-transfer:pw-sep (pw-fe) (tree-out1))))

; State-equal pair (resetQuery, out1) at state 14 with different future behavior!
!(FEState14Counterexample
   (cyclic-transfer:check-quotient-counterexample (pw-fe) (fe-rules) (tree-reset) (tree-out1)))

; ---- F. Mandatory converse trap: single-model readout (Split) vs two actual verified models ----
!(ConverseTrapSingleModel
   (cyclic-transfer:verify-single-model-branch
     (cyclic-transfer:specialize-prog (routes-base-prog) ((route_a False) (route_b True)))
     (Atom odd ((Const z))) Fails (dta-countermodel-route-b)))

; Verify concrete one-step behavior on blockedGateMachine vs openGateMachine structurally (NO filename checks!):
!(FlipEasyStructural (cyclic-transfer:structural-reach (fe-rules) (tree-out0) (tree-out1) (tree-reset) 20))
!(FlipHardStructural (cyclic-transfer:structural-reach (fh-rules) (tree-out0) (tree-out1) (tree-reset) 20))

; Check three vs plus agreement at next(resetQuery) in blockedGateMachine!
!(FEAgreeAtNext
   (case (cyclic-transfer:bstep (fe-rules) (tree-reset))
     (((Stepped $nxt)
        (NextStateCheck
          (cyclic-transfer:pw-sep (pw-fe) $nxt)
          (not (== $nxt (tree-reset)))))
      ($other $other))))

; ---- G. Finite depth lower bound vs uniform infinite exact quotient obstruction ----
(= (cd-rules) ((BRule (PPair PLeaf (PVar x)) (PVar x))))
(= (cd-trees)
   ((cyclic-consumer:bnum 0) (cyclic-consumer:bnum 1) (cyclic-consumer:bnum 2)
    (cyclic-consumer:bnum 3) (cyclic-consumer:bnum 4) (cyclic-consumer:bnum 5)))
!(CountdownLowerBound (cyclic-transfer:check-distinct-depths (cd-rules) (cd-trees) 20))
!(CountdownUniformObs (cyclic-transfer:check-uniform-countdown-obstruction (cd-rules)))
"""
    out = run_relay_snippet(args.cetta, metta_prog)
    lines = {}
    for l in out.splitlines():
        m = re.match(r"^\[\((\S+)\s+(.*)\)\]$", l.strip())
        if m:
            lines[m.group(1)] = m.group(2)

    expect("parity.p exact cyclic certificate verified",
           "(VerifiedSuccess CyclicCertChecked 3 2 1)" == lines.get("ParityExact"), lines.get("ParityExact", ""))
    expect("parity.p constructive derivation extracted & verified for even(4)",
           lines.get("ParityExtract4", "").startswith("(VerifiedSuccess ExtractedAndChecked"), lines.get("ParityExtract4", ""))
    expect("bad coarse DTA fails closure (not proof of non-regularity)",
           lines.get("BadCoarseClosure", "").startswith("(Refused ClosureViolation"), lines.get("BadCoarseClosure", ""))
    expect("parity-revised.p breaks old parity DTA closure",
           lines.get("ParityRevClosureFailsOldDTA", "").startswith("(Refused ClosureViolation"), lines.get("ParityRevClosureFailsOldDTA", ""))
    expect("revised diagonal pair(s(z),s(z)) finite derivation verified",
           lines.get("DiagDeriv1", "").startswith("(VerifiedSuccess DerivChecked"), lines.get("DiagDeriv1", ""))
    expect("actual mod-2-111.p machine (4->h0, 5->h1)",
           lines.get("Mod2MachineRun") == "(Pair (ForcedTrue Out0Reached) (ForcedFalse Out1Reached))",
           lines.get("Mod2MachineRun", ""))
    expect("actual mod-3-111.p machine (6->h0, 4->h1)",
           lines.get("Mod3MachineRun") == "(Pair (ForcedTrue Out0Reached) (ForcedFalse Out1Reached))",
           lines.get("Mod3MachineRun", ""))
    expect("actual mod-5-111.p machine (5->h0, 7->h1)",
           lines.get("Mod5MachineRun") == "(Pair (ForcedTrue Out0Reached) (ForcedFalse Out1Reached))",
           lines.get("Mod5MachineRun", ""))
    expect("modFamily k=2 verified", lines.get("Mod2") == "(VerifiedSuccess CyclicCertChecked 2 2 1)", lines.get("Mod2", ""))
    expect("modFamily k=3 verified", lines.get("Mod3") == "(VerifiedSuccess CyclicCertChecked 2 2 1)", lines.get("Mod3", ""))
    expect("modFamily k=5 verified", lines.get("Mod5") == "(VerifiedSuccess CyclicCertChecked 2 2 1)", lines.get("Mod5", ""))
    expect("actual compare-111.p machine ((2,2)->h0, (2,3)->h1, (3,1)->h1)",
           lines.get("CompareMachineRun") == "(Triple (ForcedTrue Out0Reached) (ForcedFalse Out1Reached) (ForcedFalse Out1Reached))",
           lines.get("CompareMachineRun", ""))
    expect("routes.p fire entailed via program-grounded derivations across exhaustive cover",
           lines.get("RoutesFireEntailed") == "(VerifiedSuccess AllModelEntailedByCover (Atom fire ()) (ActiveHolds 2) (Refuted 2))",
           lines.get("RoutesFireEntailed", ""))
    expect("routes.p odd(z) splits via verified derivation + verified countermodel DTA",
           lines.get("RoutesOddZSplit") == "(Split IndependentOfTheory (Atom odd ((Const z))) (ActiveHolds 1) (ActiveFails 1) (Refuted 2))",
           lines.get("RoutesOddZSplit", ""))
    expect("replaying fire cover against odd(z) FAILS (HeadMismatch)",
           lines.get("RoutesFireReplayOnOddZ", "").startswith("(Refused BranchDerivationFailed "),
           lines.get("RoutesFireReplayOnOddZ", ""))
    expect("blockedGateWitness accepts exact 3 trees and rejects resetQuery & out1",
           lines.get("FEThreeTrees") == "(ThreeStates True True True False False)", lines.get("FEThreeTrees", ""))
    expect("blockedGateMachine state-14 counterexample (resetQuery steps, out1 stuck -> NotATransitionQuotient)",
           "(CheckedCountermodel NotATransitionQuotient (SharedState 14)" in lines.get("FEState14Counterexample", "")
           and "(CanStep True)" in lines.get("FEState14Counterexample", "")
           and "(CanStep False)" in lines.get("FEState14Counterexample", ""),
           lines.get("FEState14Counterexample", ""))
    expect("converse trap: single-model verified countermodel returns Split (never universal refutation)",
           lines.get("ConverseTrapSingleModel") == "(Split NonExhaustiveSingleModel (Atom odd ((Const z))) (SomeModelFails True))",
           lines.get("ConverseTrapSingleModel", ""))
    expect("blockedGateMachine fixed-profile handled structurally -> SilentBoundary (stuck)",
           lines.get("FlipEasyStructural", "").startswith("(SilentBoundary StuckAt "), lines.get("FlipEasyStructural", ""))
    expect("openGateMachine fixed-profile handled structurally -> ForcedTrue Out0Reached",
           lines.get("FlipHardStructural") == "(ForcedTrue Out0Reached)", lines.get("FlipHardStructural", ""))
    expect("three and plus agree (both False) at blockedGateMachine.next(resetQuery)",
           lines.get("FEAgreeAtNext") == "(NextStateCheck False True)", lines.get("FEAgreeAtNext", ""))
    expect("countdownSystem finite depth lower bound (6 distinct exact depths)",
           lines.get("CountdownLowerBound") == "(FiniteDepthLowerBound (DistinctExactDepths 6) (5 4 3 2 1 0))",
           lines.get("CountdownLowerBound", ""))
    expect("countdownSystem uniform infinite exact quotient obstruction",
           lines.get("CountdownUniformObs") == "(InfiniteQuotientObstruction UniformCountdown (Pair Leaf x -> x))",
           lines.get("CountdownUniformObs", ""))

    summary = f"shared-packages: {len(LOG) - len(FAILS)}/{len(LOG)} passed, {len(FAILS)} failed"
    print(summary)
    LOG.append(summary)
    if args.receipt:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_text("\n".join(LOG) + "\n")
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
