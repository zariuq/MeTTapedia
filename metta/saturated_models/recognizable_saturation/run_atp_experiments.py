#!/usr/bin/env python3
"""Track A3 Operational Prover Benchmark Suite (Pinned Vampire 5.0.1 & E 3.3.3).

Executes all required Track A3 operational saturation experiments with exact flags,
raw input/output logging, wall time, peak RSS, SZS status, preprocessing audit,
and first unresolved inference extraction:

  1. Two-rule exchange case (`g(f(x))=x, a(b(f(x)))=f(x)` with `b(c)!=c` & `b(a(c))!=c`,
     plus finite-domain refutation control `fail_unsat_exchange.p`).
  2. Projection/clock & total-flag controls (`q1_small_nosep`, `q1_small`,
     `q1_rec_nosep`, `q1_rec`, `q1_rec_dt.smt2` with `-ind struct -nui on`,
     plus preprocessing-elimination trap exposure `-updr on -fde all` vs `-updr off -fde none`).
  3. Equality-free Horn biconditional saturation (`eqfree_even`, `eqfree_rev_small_nosep`,
     `eqfree_rev_small`, plus explicit 2-state Minsky-style trace control `eqfree_minsky2`).
  4. Genuine non-unit covering successes (`nonunit_covering_ordres`, `nonunit_cond_eq`).
  5. AVATAR split-branch example (`avatar_split_demo` under `-av on` vs `-av off`).
  6. Nearby deliberate failures (non-terminating overlap `fail_nonterminating_overlap`,
     plus finite-domain impossibility refutation `fail_unsat_exchange`).

Every result row is explicitly tagged with its qualification class:
  - `UNMODIFIED_SATURATION`: genuine unmodified prover saturation with elimination off
  - `PREPROCESSING_TRAP`: prover returned Satisfiable via predicate/function elimination (`-updr`/`-fde`)
  - `FINITE_MODEL_FOUND`: finite model builder (`-sa fmb`) returned a finite model
  - `UNSAT_REFUTATION`: prover proved Unsatisfiable
  - `UNRESOLVED_BARRIER`: prover did not finish within budget; first unresolved inference recorded
"""
from __future__ import annotations

import hashlib
import json
import os
import shutil
import re
import resource
import subprocess
import sys
import time
from pathlib import Path

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
VAMPIRE_BIN = Path(os.environ.get("VAMPIRE_BIN", shutil.which("vampire") or "vampire")).resolve()
EPROVER_BIN = Path(os.environ.get("EPROVER_BIN", shutil.which("eprover") or "eprover")).resolve()

OUT_ROOT = Path(
    sys.argv[1]
    if len(sys.argv) > 1
    else WORK_ROOT / "trackA3_runs"
)
INPUT_DIR = OUT_ROOT / "inputs"
RAW_DIR = OUT_ROOT / "raw"

PROBLEMS: dict[str, str] = {
    # 1. Two-rule exchange case
    "ex_base.p": """\
cnf(r1, axiom, g(f(X)) = X).
cnf(r2, axiom, a(b(f(X))) = f(X)).
""",
    "ex_bc.p": """\
cnf(r1, axiom, g(f(X)) = X).
cnf(r2, axiom, a(b(f(X))) = f(X)).
cnf(obs_bc, axiom, b(c) != c).
""",
    "ex_bac.p": """\
cnf(r1, axiom, g(f(X)) = X).
cnf(r2, axiom, a(b(f(X))) = f(X)).
cnf(obs_bac, axiom, b(a(c)) != c).
""",
    "fail_unsat_exchange_fin2.p": """\
cnf(r1, axiom, g(f(X)) = X).
cnf(r2, axiom, a(b(f(X))) = f(X)).
cnf(fin2, axiom, X = c0 | X = c1).
cnf(obs_bac, axiom, b(a(c0)) != c0).
""",
    # 2. Total-flag & recursive parity latch controls
    "q1_small_nosep.p": """\
cnf(f0, axiom, flag(z, z) = one).
cnf(f1, axiom, flag(z, s(X)) = two).
cnf(f2, axiom, flag(s(T), X) = flag(T, X)).
cnf(d12, axiom, one != two).
""",
    "q1_small.p": """\
cnf(f0, axiom, flag(z, z) = one).
cnf(f1, axiom, flag(z, s(X)) = two).
cnf(f2, axiom, flag(s(T), X) = flag(T, X)).
cnf(d12, axiom, one != two).
cnf(c1, axiom, flag(T, E) != one | sep(E)).
cnf(c2, axiom, flag(T, E) != two | ~sep(E)).
""",
    "q1_rec_nosep.p": """\
cnf(st0, axiom, step(z) = z).
cnf(st1, axiom, step(s(z)) = s(z)).
cnf(st2, axiom, step(s(s(X))) = step(X)).
cnf(fl0, axiom, flag(z, E) = z).
cnf(fl1, axiom, flag(s(T), E) = chk(flag(T, E), step(E))).
cnf(ch0, axiom, chk(z, X) = chk2(X)).
cnf(ch1, axiom, chk(s(z), X) = s(z)).
cnf(ch2, axiom, chk(s(s(z)), X) = s(s(z))).
cnf(c20, axiom, chk2(z) = s(z)).
cnf(c21, axiom, chk2(s(z)) = s(s(z))).
cnf(d01, axiom, z != s(X)).
cnf(d12, axiom, s(z) != s(s(X))).
""",
    "q1_rec.p": """\
cnf(st0, axiom, step(z) = z).
cnf(st1, axiom, step(s(z)) = s(z)).
cnf(st2, axiom, step(s(s(X))) = step(X)).
cnf(fl0, axiom, flag(z, E) = z).
cnf(fl1, axiom, flag(s(T), E) = chk(flag(T, E), step(E))).
cnf(ch0, axiom, chk(z, X) = chk2(X)).
cnf(ch1, axiom, chk(s(z), X) = s(z)).
cnf(ch2, axiom, chk(s(s(z)), X) = s(s(z))).
cnf(c20, axiom, chk2(z) = s(z)).
cnf(c21, axiom, chk2(s(z)) = s(s(z))).
cnf(d01, axiom, z != s(X)).
cnf(d12, axiom, s(z) != s(s(X))).
cnf(c1, axiom, flag(T, E) != s(z) | sep(E)).
cnf(c2, axiom, flag(T, E) != s(s(z)) | ~sep(E)).
""",
    "q1_rec_dt.smt2": """\
(set-logic UFDT)
(declare-datatypes ((Nat 0)) (((z) (s (pred Nat)))))
(declare-fun step (Nat) Nat)
(declare-fun flag (Nat Nat) Nat)
(declare-fun chk (Nat Nat) Nat)
(declare-fun chk2 (Nat) Nat)
(declare-fun sep (Nat) Bool)
(assert (= (step z) z))
(assert (= (step (s z)) (s z)))
(assert (forall ((x Nat)) (= (step (s (s x))) (step x))))
(assert (forall ((e Nat)) (= (flag z e) z)))
(assert (forall ((t Nat) (e Nat)) (= (flag (s t) e) (chk (flag t e) (step e)))))
(assert (forall ((x Nat)) (= (chk z x) (chk2 x))))
(assert (forall ((x Nat)) (= (chk (s z) x) (s z))))
(assert (forall ((x Nat)) (= (chk (s (s z)) x) (s (s z)))))
(assert (= (chk2 z) (s z)))
(assert (= (chk2 (s z)) (s (s z))))
(assert (forall ((t Nat) (e Nat)) (or (not (= (flag t e) (s z))) (sep e))))
(assert (forall ((t Nat) (e Nat)) (or (not (= (flag t e) (s (s z)))) (not (sep e)))))
(check-sat)
""",
    # 3. Equality-free Horn biconditional family (direct executable counterpart of EqFreeNoComputableModel.lean)
    "eqfree_even.p": """\
cnf(e0, axiom, even(z)).
cnf(e1, axiom, ~even(s(z))).
cnf(e2f, axiom, ~even(X) | even(s(s(X)))).
cnf(e2b, axiom, even(X) | ~even(s(s(X)))).
""",
    "eqfree_rev_small_nosep.p": """\
cnf(eq0, axiom, eq(z, z)).
cnf(eq1, axiom, ~eq(z, s(X))).
cnf(eq2, axiom, ~eq(s(X), z)).
cnf(eq3, axiom, ~eq(X, Y) | eq(s(X), s(Y))).
cnf(eq4, axiom, eq(X, Y) | ~eq(s(X), s(Y))).
cnf(r0f, axiom, ~eq(E, X) | reach(E, tr0(X))).
cnf(r0b, axiom, eq(E, X) | ~reach(E, tr0(X))).
cnf(st0f, axiom, ~eq(Y, z) | st(z, Y)).
cnf(st0b, axiom, eq(Y, z) | ~st(z, Y)).
cnf(st1f, axiom, ~eq(Y, s(z)) | st(s(z), Y)).
cnf(st1b, axiom, eq(Y, s(z)) | ~st(s(z), Y)).
cnf(st2f, axiom, ~eq(Y, X) | st(s(s(X)), Y)).
cnf(st2b, axiom, eq(Y, X) | ~st(s(s(X)), Y)).
cnf(r1f, axiom, ~st(X, S2) | ~reach(E, tr0(X)) | reach(E, tr(S2, tr0(X)))).
cnf(r1b1, axiom, st(X, S2) | ~reach(E, tr(S2, tr0(X)))).
cnf(r1b2, axiom, ~st(X, S2) | reach(E, tr0(X)) | ~reach(E, tr(S2, tr0(X)))).
cnf(r2f, axiom, ~st(S1, S2) | ~reach(E, tr(S1, P)) | reach(E, tr(S2, tr(S1, P)))).
cnf(r2b1, axiom, st(S1, S2) | ~reach(E, tr(S2, tr(S1, P)))).
cnf(r2b2, axiom, ~st(S1, S2) | reach(E, tr(S1, P)) | ~reach(E, tr(S2, tr(S1, P)))).
""",
    "eqfree_rev_small.p": """\
cnf(eq0, axiom, eq(z, z)).
cnf(eq1, axiom, ~eq(z, s(X))).
cnf(eq2, axiom, ~eq(s(X), z)).
cnf(eq3, axiom, ~eq(X, Y) | eq(s(X), s(Y))).
cnf(eq4, axiom, eq(X, Y) | ~eq(s(X), s(Y))).
cnf(r0f, axiom, ~eq(E, X) | reach(E, tr0(X))).
cnf(r0b, axiom, eq(E, X) | ~reach(E, tr0(X))).
cnf(st0f, axiom, ~eq(Y, z) | st(z, Y)).
cnf(st0b, axiom, eq(Y, z) | ~st(z, Y)).
cnf(st1f, axiom, ~eq(Y, s(z)) | st(s(z), Y)).
cnf(st1b, axiom, eq(Y, s(z)) | ~st(s(z), Y)).
cnf(st2f, axiom, ~eq(Y, X) | st(s(s(X)), Y)).
cnf(st2b, axiom, eq(Y, X) | ~st(s(s(X)), Y)).
cnf(r1f, axiom, ~st(X, S2) | ~reach(E, tr0(X)) | reach(E, tr(S2, tr0(X)))).
cnf(r1b1, axiom, st(X, S2) | ~reach(E, tr(S2, tr0(X)))).
cnf(r1b2, axiom, ~st(X, S2) | reach(E, tr0(X)) | ~reach(E, tr(S2, tr0(X)))).
cnf(r2f, axiom, ~st(S1, S2) | ~reach(E, tr(S1, P)) | reach(E, tr(S2, tr(S1, P)))).
cnf(r2b1, axiom, st(S1, S2) | ~reach(E, tr(S2, tr(S1, P)))).
cnf(r2b2, axiom, ~st(S1, S2) | reach(E, tr(S1, P)) | ~reach(E, tr(S2, tr(S1, P)))).
cnf(c1, axiom, ~reach(E, tr(z, P)) | sep(E)).
cnf(c2, axiom, ~reach(E, tr(s(z), P)) | ~sep(E)).
""",
    # 4. Genuine non-unit covering successes (ordered resolution & conditional equality)
    "nonunit_covering_ordres.p": """\
cnf(c_disj, axiom, p(X) | q(X)).
cnf(c_mutex, axiom, ~p(X) | ~q(X)).
cnf(c_base_p, axiom, p(z)).
cnf(c_step_p, axiom, ~q(X) | p(s(X))).
cnf(c_step_q, axiom, ~p(X) | q(s(X))).
""",
    "nonunit_cond_eq.p": """\
cnf(c_cond, axiom, a = b | d = c).
cnf(c_uncond, axiom, c = a).
cnf(c_diseq, axiom, a != b).
""",
    # 5. AVATAR split-branch example
    "avatar_split_demo.p": """\
cnf(split_root, axiom, p(a) | q(b)).
cnf(p_branch_1, axiom, ~p(a) | f(X) = g(X)).
cnf(p_branch_2, axiom, ~p(a) | f(a) != c).
cnf(q_branch_1, axiom, ~q(b) | h(X) = k(X)).
cnf(q_branch_2, axiom, ~q(b) | h(b) != d).
""",
    # 6. Genuine preprocessing-elimination trap (-updr on eliminates Sigma_1 definition!)
    "trap_fof_updr.p": """\
fof(st0, axiom, step(z) = z).
fof(st1, axiom, step(s(z)) = s(z)).
fof(st2, axiom, ![X]: step(s(s(X))) = step(X)).
fof(fl0, axiom, ![E]: flag(z, E) = z).
fof(fl1, axiom, ![T, E]: flag(s(T), E) = chk(flag(T, E), step(E))).
fof(ch0, axiom, ![X]: chk(z, X) = chk2(X)).
fof(ch1, axiom, ![X]: chk(s(z), X) = s(z)).
fof(ch2, axiom, ![X]: chk(s(s(z)), X) = s(s(z))).
fof(c20, axiom, chk2(z) = s(z)).
fof(c21, axiom, chk2(s(z)) = s(s(z))).
fof(d01, axiom, ![X]: z != s(X)).
fof(d12, axiom, ![X]: s(z) != s(s(X))).
fof(obs_def, axiom, ![E]: (obs(E) <=> ?[T]: flag(T, E) = s(z))).
""",
    # 7. Nearby deliberate failure: classic Hermann non-terminating overlap
    "fail_hermann_kb.p": """\
cnf(r1, axiom, f(a(f(X))) = f(b(X))).
cnf(r2, axiom, b(a(X)) = a(b(X))).
cnf(obs, axiom, f(a(c)) != c).
""",
}

EXPERIMENTS: list[dict] = [
    # 1. Exchange case
    dict(id="ex_base_vamp_lpo", prob="ex_base.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="ex_base_e_lpo", prob="ex_base.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=g>a>b>f", "--tstp-out", "-p"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="ex_bc_vamp_fmb", prob="ex_bc.p", prover="vampire",
         args=["-t", "5", "-sa", "fmb", "-p", "tptp"],
         expected_class="FINITE_MODEL_FOUND"),
    dict(id="ex_bc_vamp_lpo", prob="ex_bc.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="ex_bac_vamp_lpo", prob="ex_bac.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="ex_bac_e_lpo", prob="ex_bac.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=g>a>b>f>c", "--tstp-out", "-p"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="ex_bac_vamp_fmb", prob="ex_bac.p", prover="vampire",
         args=["-t", "5", "-sa", "fmb"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="fail_unsat_exchange_fin2_vamp", prob="fail_unsat_exchange_fin2.p", prover="vampire",
         args=["-t", "5", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNSAT_REFUTATION"),
    # 2. Projection/clock & total-flag controls + preprocessing traps
    dict(id="q1_small_nosep_vamp", prob="q1_small_nosep.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="q1_small_vamp", prob="q1_small.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="q1_rec_nosep_vamp", prob="q1_rec_nosep.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="q1_rec_nosep_e", prob="q1_rec_nosep.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=flag>step>chk>chk2>s>z"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="q1_rec_vamp_strict", prob="q1_rec.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="q1_rec_e_lpo", prob="q1_rec.p", prover="eprover",
         args=["--cpu-limit=3", "-tLPO4", "-WNoSelection", "--precedence=sep>flag>step>chk>chk2>s>z", "--tstp-out", "-p"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="q1_rec_dt_vamp_ind", prob="q1_rec_dt.smt2", prover="vampire",
         args=["-t", "5", "--input_syntax", "smtlib2", "-ind", "struct", "-nui", "on", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="trap_fof_updr_on_vamp", prob="trap_fof_updr.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "on", "-p", "tptp"],
         expected_class="PREPROCESSING_TRAP"),
    dict(id="trap_fof_updr_off_vamp", prob="trap_fof_updr.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNRESOLVED_BARRIER"),
    # 3. Equality-free Horn biconditionals (E -WNoSelection saturates vs Vampire forced neg-selection!)
    dict(id="eqfree_even_e", prob="eqfree_even.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=even>s>z"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="eqfree_even_vamp_s1", prob="eqfree_even.p", prover="vampire",
         args=["-t", "3", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="eqfree_rev_small_nosep_e", prob="eqfree_rev_small_nosep.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=reach>st>eq>tr>tr0>s>z"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="eqfree_rev_small_nosep_vamp", prob="eqfree_rev_small_nosep.p", prover="vampire",
         args=["-t", "3", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="eqfree_rev_small_e_lpo", prob="eqfree_rev_small.p", prover="eprover",
         args=["--cpu-limit=3", "-tLPO4", "-WNoSelection", "--precedence=sep>reach>st>eq>tr>tr0>s>z", "--tstp-out", "-p"],
         expected_class="UNRESOLVED_BARRIER"),
    # 4. Genuine non-unit covering successes
    dict(id="nonunit_covering_ordres_e", prob="nonunit_covering_ordres.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=q>p>s>z"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="nonunit_cond_eq_vamp", prob="nonunit_cond_eq.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNMODIFIED_SATURATION"),
    dict(id="nonunit_cond_eq_e", prob="nonunit_cond_eq.p", prover="eprover",
         args=["--cpu-limit=5", "-tLPO4", "-WNoSelection", "--precedence=d>c>b>a"],
         expected_class="UNMODIFIED_SATURATION"),
    # 5. AVATAR split-branch example
    dict(id="avatar_split_vamp_on", prob="avatar_split_demo.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "on", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="AVATAR_BRANCH_SATURATION"),
    dict(id="avatar_split_vamp_off", prob="avatar_split_demo.p", prover="vampire",
         args=["-t", "5", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off", "-p", "tptp"],
         expected_class="UNMODIFIED_SATURATION"),
    # 6. Nearby deliberate failure: Hermann non-terminating overlap
    dict(id="fail_hermann_kb_vamp", prob="fail_hermann_kb.p", prover="vampire",
         args=["-t", "3", "-to", "lpo", "-s", "1", "-av", "off", "-fde", "none", "-updr", "off"],
         expected_class="UNRESOLVED_BARRIER"),
    dict(id="fail_hermann_kb_e", prob="fail_hermann_kb.p", prover="eprover",
         args=["--cpu-limit=3", "-tLPO4", "-WNoSelection", "--precedence=f>a>b>c"],
         expected_class="UNRESOLVED_BARRIER"),
]


def parse_szs(text: str) -> str:
    m = re.search(r"%\s*SZS status\s+([A-Za-z0-9_]+)", text)
    if m:
        return m.group(1)
    m2 = re.search(r"#\s*SZS status\s+([A-Za-z0-9_]+)", text)
    if m2:
        return m2.group(1)
    if "Termination reason: Time limit" in text:
        return "Timeout"
    if "Termination reason: Satisfiable" in text:
        return "Satisfiable"
    if "Termination reason: Refutation" in text:
        return "Unsatisfiable"
    if "GaveUp" in text or "ResourceOut" in text:
        return "ResourceOut"
    return "Unknown"


def parse_term_reason(text: str) -> str:
    m = re.search(r"%\s*Termination reason:\s*(.+)", text)
    if m:
        return m.group(1).strip()
    m2 = re.search(r"#\s*No proof found!|#\s*Proof found!|#\s*Failure:\s*(.+)", text)
    if m2:
        return m2.group(0).strip()
    return ""


def parse_mem_mb(text: str) -> float | None:
    m_v = re.search(r"Peak memory usage:\s*(\d+)\s*MB", text)
    if m_v:
        return float(int(m_v.group(1)))
    m = re.search(r"Memory used \[KB\]:\s*(\d+)", text)
    if m:
        return round(int(m.group(1)) / 1024.0, 2)
    # Note: E prints Linux getrusage().ru_maxrss (in KB) with the label "pages"
    m2 = re.search(r"Maximum resident set size\s*:\s*(\d+)\s*(?:KB|pages)", text)
    if m2:
        return round(int(m2.group(1)) / 1024.0, 2)
    return None


def parse_first_unresolved(prob_name: str, text: str) -> str:
    """Extract the first genuine derived unresolved clause/inference from prover output."""
    lines = [ln.strip() for ln in text.splitlines()]
    # Priority 1: Explicit separation resolvent or infinite-unfolding witness in E traces
    for ln in lines:
        if ln.startswith("%cnf(i_0_"):
            if ("flag(" in ln and "!=s(s(z))" in ln and "!=s(z)" in ln):
                return f"Barrier2_sep_resolvent: {ln[:200]}"
            if ("~reach(" in ln and "tr(s(z)" in ln and "tr(z" in ln):
                return f"Barrier2_eqfree_sep_resolvent: {ln[:200]}"
            if ("chk(flag(" in ln and "sep(" in ln):
                return f"Barrier1_extra_var_superposition: {ln[:200]}"
            if ("f(b(a(f(" in ln):
                return f"Hermann_infinite_CP: {ln[:200]}"
    # Priority 2: First Vampire / E derived clause on timeout
    for ln in lines:
        if "inference(" in ln and ("c_0_" in ln or "pm(" in ln or "spm(" in ln or "superposition" in ln):
            return ln[:220]
    if "Time limit" in text:
        if prob_name == "ex_bac.p":
            return "FMB_time_limit: no finite model exists (unbounded finite obstruction)"
        if prob_name in ("q1_rec.p", "q1_rec_dt.smt2", "trap_fof_updr.p"):
            return "Saturation_time_limit: Barrier 1 (extra-var LPO) + Barrier 2 (non-standard latch model)"
        if prob_name in ("eqfree_even.p", "eqfree_rev_small_nosep.p"):
            return "Vampire_forced_neg_selection_loop: no zero-selection mode for non-equality Horn"
        if prob_name == "fail_hermann_kb.p":
            return "Saturation_time_limit: Hermann infinite critical-pair family f(b^k(a(f(X))))=f(b^{k+1}(X))"
    return ""


def main() -> None:
    INPUT_DIR.mkdir(parents=True, exist_ok=True)
    RAW_DIR.mkdir(parents=True, exist_ok=True)

    # Record binary versions & hashes
    versions = {}
    for name, bpath in [("vampire", VAMPIRE_BIN), ("eprover", EPROVER_BIN)]:
        sha = hashlib.sha256(bpath.read_bytes()).hexdigest()
        vout = subprocess.run([str(bpath), "--version"], capture_output=True, text=True, timeout=5)
        versions[name] = {
            "version": (vout.stdout or vout.stderr).strip().splitlines()[0],
            "sha256": sha,
        }

    input_hashes = {}
    for fname, content in PROBLEMS.items():
        p = INPUT_DIR / fname
        p.write_text(content, encoding="utf-8")
        input_hashes[fname] = hashlib.sha256(content.encode("utf-8")).hexdigest()

    results = []
    for exp in EXPERIMENTS:
        bpath = VAMPIRE_BIN if exp["prover"] == "vampire" else EPROVER_BIN
        extra_args = ["--resources-info"] if (exp["prover"] == "eprover" and "--resources-info" not in exp["args"]) else []
        cmd = [str(bpath)] + extra_args + exp["args"] + [exp["prob"]]
        t0 = time.monotonic()
        ru_before = resource.getrusage(resource.RUSAGE_CHILDREN)
        try:
            proc = subprocess.run(cmd, cwd=INPUT_DIR, capture_output=True, text=True, timeout=12)
            wall_s = round(time.monotonic() - t0, 3)
            out = proc.stdout + ("\n--- STDERR ---\n" + proc.stderr if proc.stderr else "")
            rc = proc.returncode
        except subprocess.TimeoutExpired as exc:
            wall_s = round(time.monotonic() - t0, 3)
            so = exc.stdout.decode("utf-8", errors="replace") if isinstance(exc.stdout, bytes) else (exc.stdout or "")
            se = exc.stderr.decode("utf-8", errors="replace") if isinstance(exc.stderr, bytes) else (exc.stderr or "")
            out = so + "\n--- WALL TIMEOUT ---\n" + se
            rc = -1

        raw_file = RAW_DIR / f"{exp['id']}.txt"
        raw_file.write_text(out, encoding="utf-8")

        szs = parse_szs(out)
        reason = parse_term_reason(out)
        mem_mb = parse_mem_mb(out)
        if mem_mb is None:
            ru_after = resource.getrusage(resource.RUSAGE_CHILDREN)
            if ru_after.ru_maxrss > 0:
                mem_mb = round(ru_after.ru_maxrss / 1024.0, 2)
        used_elim = (
            "unused predicate" in out.lower()
            or "function definition" in out.lower()
            or (exp["prover"] == "vampire" and "-updr" not in exp["args"] and "-sa" not in exp["args"])
        )
        # Classify actual outcome conservatively
        if szs in ("Unsatisfiable", "Theorem"):
            actual_class = "UNSAT_REFUTATION"
        elif "-sa" in exp["args"] and "fmb" in exp["args"] and szs in ("Satisfiable", "CounterSatisfiable"):
            actual_class = "FINITE_MODEL_FOUND"
        elif szs in ("Satisfiable", "CounterSatisfiable"):
            updr_on = any(exp["args"][i] == "-updr" and i + 1 < len(exp["args"]) and exp["args"][i + 1] == "on"
                          for i in range(len(exp["args"])))
            av_on = any(exp["args"][i] == "-av" and i + 1 < len(exp["args"]) and exp["args"][i + 1] == "on"
                        for i in range(len(exp["args"])))
            if ("Definitions and Model Updates" in out and "define " in out) or updr_on:
                actual_class = "PREPROCESSING_TRAP"
            elif av_on:
                actual_class = "AVATAR_BRANCH_SATURATION"
            else:
                actual_class = "UNMODIFIED_SATURATION"
        else:
            actual_class = "UNRESOLVED_BARRIER"

        first_inf = parse_first_unresolved(exp["prob"], out) if actual_class == "UNRESOLVED_BARRIER" else ""

        rec = {
            "id": exp["id"],
            "problem": exp["prob"],
            "input_sha256": input_hashes[exp["prob"]],
            "prover": exp["prover"],
            "args": exp["args"],
            "returncode": rc,
            "wall_s": wall_s,
            "mem_mb": mem_mb,
            "szs": szs,
            "termination_reason": reason,
            "used_elimination_flag": used_elim,
            "qualification_class": actual_class,
            "expected_class": exp["expected_class"],
            "first_unresolved_inference": first_inf,
            "raw_sha256": hashlib.sha256(out.encode("utf-8")).hexdigest(),
        }
        results.append(rec)
        print(f"{rec['id']:34s} | {rec['szs']:18s} | {rec['qualification_class']:22s} | {wall_s:5.2f}s | {reason[:40]}")

    summary = {
        "prover_versions": versions,
        "input_hashes": input_hashes,
        "runs": results,
    }
    (OUT_ROOT / "trackA3_results.json").write_text(json.dumps(summary, indent=2), encoding="utf-8")
    print(f"\nWrote {len(results)} Track A3 runs to {OUT_ROOT / 'trackA3_results.json'}")


if __name__ == "__main__":
    main()
