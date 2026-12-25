#!/usr/bin/env python3
"""
tptp_interp_verifier.py — Independent Second-Parser Verifier for TPTP/TSTP
Interpretations following Sutcliffe, Steen, Fontaine, Kondylidou (arXiv:2406.06108).

Independence:
- Imports no code from `vampire_extract.py`, `ordered_cert_engine.py`, or
  `nonunit_avatar_engine.py`.
- Parses exported `arXiv:2406.06108` TPTP interpretation files (`fof(..., interpretation-domains, ...)`
  + `fof(..., interpretation-mappings, ...)` using TPTP distinct objects `"d0"`, `"d1"`, ...)
  using a completely independent recursive-descent parser.
- Cross-checks every exported interpretation against the original CNF problem via two
  independent verification routes:
  1. Independent Python Tarskian universal-clause evaluator (all variable assignments in D^V),
  2. Exact arXiv:2406.06108 Appendix A.3 FOF Verification Problem proved `SZS status Theorem`
     by an external ATP (**E Prover** `eprover --auto`).
"""

from __future__ import annotations

import itertools
import re
import subprocess
import sys
import tempfile
from pathlib import Path
from typing import Dict, List, Optional, Sequence, Tuple

AIHUB = (Path(__file__).resolve().parent / "../../..").resolve()
EPROVER_BIN = AIHUB / "atps/eprover-standard/PROVER/eprover"


# ============================================================================
# 1. Faithful arXiv:2406.06108 TPTP Interpretation Exporter (Medium-Grained FOF)
# ============================================================================

def export_finite_model_tptp(
    name: str,
    dom_size: int,
    const_tab: Dict[str, int],
    func_tab: Dict[str, Dict[Tuple[int, ...], int]],
    pred_tab: Dict[str, Dict[Tuple[int, ...], bool]],
    provenance_comment: str = "",
) -> str:
    """Export a finite Tarskian model in arXiv:2406.06108 §3.5 Medium-Grained FOF format
    using TPTP distinct objects "d0", ..., "d{n-1}" (which are guaranteed pairwise distinct)."""
    safe_name = re.sub(r"[^a-z0-9_]", "_", name.lower())
    if not safe_name or not safe_name[0].isalpha():
        safe_name = "m_" + safe_name
    dom_elems = [f'"d{i}"' for i in range(dom_size)]
    lines = [
        f"% SZS output start FiniteModel for {name}",
        f"% Format: TPTP World Interpretation (arXiv:2406.06108, §3.5 medium-grained FOF)",
    ]
    if provenance_comment:
        lines.append(f"% Provenance: {provenance_comment}")

    # 1. Domain specification
    dom_disj = " | ".join(f"X = {d}" for d in dom_elems)
    lines.append(f"fof({safe_name}_domain,interpretation-domains,")
    lines.append(f"    ! [X] : ( {dom_disj} ) ).")

    # 2. Term mappings (constants + functions)
    term_eqs: List[str] = []
    for c in sorted(const_tab.keys()):
        term_eqs.append(f'{c} = "d{const_tab[c]}"')
    for f in sorted(func_tab.keys()):
        for tup, out in sorted(func_tab[f].items()):
            args_s = ",".join(f'"d{i}"' for i in tup)
            term_eqs.append(f'{f}({args_s}) = "d{out}"')
    if term_eqs:
        lines.append(f"fof({safe_name}_term_mappings,interpretation-mappings,")
        lines.append("    ( " + "\n    & ".join(term_eqs) + " ) ).")

    # 3. Predicate mappings
    pred_lits: List[str] = []
    for p in sorted(pred_tab.keys()):
        for tup, val in sorted(pred_tab[p].items()):
            if tup:
                args_s = ",".join(f'"d{i}"' for i in tup)
                atom_s = f"{p}({args_s})"
            else:
                atom_s = p
            pred_lits.append(atom_s if val else f"~ {atom_s}")
    if pred_lits:
        lines.append(f"fof({safe_name}_predicate_mappings,interpretation-mappings,")
        lines.append("    ( " + "\n    & ".join(pred_lits) + " ) ).")

    lines.append(f"% SZS output end FiniteModel for {name}")
    return "\n".join(lines) + "\n"


def export_affine_int_model_tptp(
    name: str,
    consts: Dict[str, int],
    funcs: Dict[str, Tuple[int, List[int]]],
    rels: Dict[str, Tuple[int, List[int], int]],
    provenance_comment: str = "",
) -> str:
    """Export an infinite integer-domain affine Tarskian interpretation in arXiv:2406.06108
    TFF arithmetic format (`$int`, `$sum`, `$product`)."""
    safe_name = re.sub(r"[^a-z0-9_]", "_", name.lower())
    if not safe_name or not safe_name[0].isalpha():
        safe_name = "m_" + safe_name
    lines = [
        f"% SZS output start Interpretation for {name}",
        f"% Format: TPTP World Infinite TFF Interpretation over $int (arXiv:2406.06108, §3.6)",
    ]
    if provenance_comment:
        lines.append(f"% Provenance: {provenance_comment}")
    lines.append(f"tff({safe_name}_d2i_type,type,d2i: $int > $i).")
    lines.append(f"tff({safe_name}_domain,interpretation-domains($i,$int),")
    lines.append("    ( ! [X:$i] : ? [N:$int] : X = d2i(N)")
    lines.append("    & ! [N1:$int,N2:$int] : ( d2i(N1) = d2i(N2) => N1 = N2 ) ) ).")
    map_lits: List[str] = []
    for c, v in sorted(consts.items()):
        map_lits.append(f"{c} = d2i({v})")
    for f, (c0, coeffs) in sorted(funcs.items()):
        vars_s = ",".join(f"X{i}:$int" for i in range(len(coeffs)))
        args_s = ",".join(f"d2i(X{i})" for i in range(len(coeffs)))
        expr = str(c0)
        for i, a in enumerate(coeffs):
            expr = f"$sum({expr},$product({a},X{i}))"
        map_lits.append(f"! [{vars_s}] : {f}({args_s}) = d2i({expr})")
    for r, (c0, coeffs, mod_m) in sorted(rels.items()):
        vars_s = ",".join(f"X{i}:$int" for i in range(len(coeffs)))
        args_s = ",".join(f"d2i(X{i})" for i in range(len(coeffs)))
        expr = str(c0)
        for i, a in enumerate(coeffs):
            expr = f"$sum({expr},$product({a},X{i}))"
        map_lits.append(f"! [{vars_s}] : ( {r}({args_s}) <=> $remainder_e({expr},{mod_m}) = 0 )")
    if map_lits:
        lines.append(f"tff({safe_name}_mappings,interpretation-mappings,")
        lines.append("    ( " + "\n    & ".join(map_lits) + " ) ).")
    lines.append(f"% SZS output end Interpretation for {name}")
    return "\n".join(lines) + "\n"


# ============================================================================
# 2. COMPLETELY independent Second Parser for Exported TPTP Finite Models
# ============================================================================

def parse_exported_tptp_finite_model(tptp_text: str) -> Dict:
    """Independent parser for arXiv:2406.06108 FOF finite interpretations."""
    # Strip line comments
    clean = "\n".join(ln for ln in tptp_text.splitlines() if not ln.lstrip().startswith("%"))
    # Extract domain elements from `X = "d..."` inside interpretation-domains
    dom_block = re.search(r"fof\([^,]+,\s*interpretation-domains\s*,(.*?)\)\s*\.", clean, re.S)
    if not dom_block:
        raise ValueError("Missing interpretation-domains formula")
    dom_strs = re.findall(r'X\s*=\s*"([^"]+)"', dom_block.group(1))
    if not dom_strs or len(dom_strs) != len(set(dom_strs)):
        raise ValueError(f"Invalid or duplicate domain objects: {dom_strs}")
    dom_idx = {d: i for i, d in enumerate(dom_strs)}

    const_tab: Dict[str, int] = {}
    func_tab: Dict[str, Dict[Tuple[int, ...], int]] = {}
    pred_tab: Dict[str, Dict[Tuple[int, ...], bool]] = {}

    for m in re.finditer(r"fof\([^,]+,\s*interpretation-mappings\s*,(.*?)\)\s*\.", clean, re.S):
        body = m.group(1).strip()
        # Strip outer parens
        while body.startswith("(") and body.endswith(")"):
            body = body[1:-1].strip()
        for part in body.split("&"):
            lit = part.strip()
            if not lit:
                continue
            # Function mapping: f("d0","d1") = "d2"
            fm = re.fullmatch(r'([a-z][a-zA-Z0-9_]*)\(([^)]*)\)\s*=\s*"([^"]+)"', lit)
            if fm:
                fn = fm.group(1)
                args = tuple(dom_idx[a] for a in re.findall(r'"([^"]+)"', fm.group(2)))
                func_tab.setdefault(fn, {})[args] = dom_idx[fm.group(3)]
                continue
            # Constant mapping: c = "d0"
            cm = re.fullmatch(r'([a-z][a-zA-Z0-9_]*)\s*=\s*"([^"]+)"', lit)
            if cm:
                const_tab[cm.group(1)] = dom_idx[cm.group(2)]
                continue
            # Predicate mapping: [~] p("d0",...) or [~] p
            pm = re.fullmatch(r'(~?)\s*([a-z][a-zA-Z0-9_]*)(?:\(([^)]*)\))?', lit)
            if pm:
                val = (pm.group(1) != "~")
                pr = pm.group(2)
                args = tuple(dom_idx[a] for a in re.findall(r'"([^"]+)"', pm.group(3))) if pm.group(3) else ()
                pred_tab.setdefault(pr, {})[args] = val
                continue
            raise ValueError(f"Unparseable mapping literal in TPTP interpretation: {lit!r}")

    return {
        "domain": dom_strs,
        "size": len(dom_strs),
        "const_tab": const_tab,
        "func_tab": func_tab,
        "pred_tab": pred_tab,
    }


# ============================================================================
# 3. Independent Second-Parser CNF Evaluator + Appendix A.3 E-Prover Check
# ============================================================================

_TOK_RE = re.compile(r"\s*(?:(%[^\n]*)|(!=|=|~|\||\(|\)|,|\.)|([A-Za-z0-9_]+))")


def _parse_cnf_independent(cnf_text: str) -> List[List[Tuple[str, bool, object]]]:
    """Standalone CNF parser completely independent of `vampire_extract.py`."""
    toks: List[str] = []
    pos = 0
    while pos < len(cnf_text):
        m = _TOK_RE.match(cnf_text, pos)
        if not m:
            if cnf_text[pos].isspace():
                pos += 1
                continue
            raise ValueError(f"Unexpected char {cnf_text[pos]!r} at {pos}")
        pos = m.end()
        if m.group(1):
            continue
        toks.append(m.group(2) or m.group(3))

    idx = 0

    def peek() -> Optional[str]:
        return toks[idx] if idx < len(toks) else None

    def eat(exp: Optional[str] = None) -> str:
        nonlocal idx
        t = toks[idx]
        if exp is not None and t != exp:
            raise ValueError(f"Expected {exp!r}, got {t!r}")
        idx += 1
        return t

    def parse_term():
        name = eat()
        if name[0].isupper():
            return ("var", name)
        if peek() == "(":
            eat("(")
            args = [parse_term()]
            while peek() == ",":
                eat(",")
                args.append(parse_term())
            eat(")")
            return ("app", name, tuple(args))
        return ("const", name)

    def parse_lit():
        neg = False
        if peek() == "~":
            eat("~")
            neg = True
        lhs = parse_term()
        if peek() in ("=", "!="):
            op = eat()
            rhs = parse_term()
            pos_flag = (op == "=") != neg
            return ("eq", pos_flag, (lhs, rhs))
        if lhs[0] == "const":
            return ("rel", not neg, (lhs[1], ()))
        if lhs[0] == "app":
            return ("rel", not neg, (lhs[1], lhs[2]))
        raise ValueError(f"Invalid literal head: {lhs}")

    clauses = []
    while idx < len(toks):
        kw = eat()
        if kw != "cnf":
            raise ValueError(f"Only cnf supported in independent checker, got {kw!r}")
        eat("(")
        _cname = eat()
        eat(",")
        _role = eat()
        eat(",")
        parens = 0
        while peek() == "(":
            eat("(")
            parens += 1
        lits = [parse_lit()]
        while peek() == "|":
            eat("|")
            lits.append(parse_lit())
        for _ in range(parens):
            eat(")")
        eat(")")
        eat(".")
        clauses.append(lits)
    return clauses


def verify_tptp_interp_independent(cnf_text: str, interp_text: str) -> Tuple[bool, str]:
    """Independent Route 1: parse exported TPTP interpretation + original CNF independently
    and exhaustively evaluate every universal clause across D^V."""
    model = parse_exported_tptp_finite_model(interp_text)
    clauses = _parse_cnf_independent(cnf_text)
    n = model["size"]
    ctab = model["const_tab"]
    ftab = model["func_tab"]
    ptab = model["pred_tab"]

    def collect_vars(t, out: set) -> None:
        if t[0] == "var":
            out.add(t[1])
        elif t[0] == "app":
            for a in t[2]:
                collect_vars(a, out)

    def eval_t(t, env: Dict[str, int]) -> int:
        if t[0] == "var":
            return env[t[1]]
        if t[0] == "const":
            return ctab[t[1]]
        args = tuple(eval_t(a, env) for a in t[2])
        return ftab[t[1]][args]

    for ci, cl in enumerate(clauses):
        vs: set = set()
        for kind, _pol, payload in cl:
            if kind == "eq":
                collect_vars(payload[0], vs)
                collect_vars(payload[1], vs)
            else:
                for a in payload[1]:
                    collect_vars(a, vs)
        vlist = sorted(vs)
        for vals in itertools.product(range(n), repeat=len(vlist)):
            env = dict(zip(vlist, vals))
            sat = False
            for kind, pol, payload in cl:
                if kind == "eq":
                    h = (eval_t(payload[0], env) == eval_t(payload[1], env))
                else:
                    args = tuple(eval_t(a, env) for a in payload[1])
                    h = ptab[payload[0]][args]
                if h == pol:
                    sat = True
                    break
            if not sat:
                return False, f"Clause {ci} falsified under {env}"
    return True, f"IndependentRoute1Verified(size={n},clauses={len(clauses)})"


def verify_tptp_interp_via_eprover_appendix_a3(
    cnf_text: str, interp_text: str, timeout_s: float = 5.0
) -> Tuple[bool, str]:
    """Independent Route 2 (Sutcliffe et al. arXiv:2406.06108 Appendix A.3):
    Transform the exported TPTP interpretation into `axiom`s and the universally quantified
    conjunction of original CNF clauses into a `conjecture`, then ask E Prover (`eprover --auto`)
    to prove `SZS status Theorem`."""
    clauses = _parse_cnf_independent(cnf_text)

    def fmt_term(t) -> str:
        if t[0] in ("var", "const"):
            return t[1]
        return f"{t[1]}({','.join(fmt_term(a) for a in t[2])})"

    def collect_vars(t, out: set) -> None:
        if t[0] == "var":
            out.add(t[1])
        elif t[0] == "app":
            for a in t[2]:
                collect_vars(a, out)

    conj_parts: List[str] = []
    for cl in clauses:
        vs: set = set()
        lits_s: List[str] = []
        for kind, pol, payload in cl:
            if kind == "eq":
                collect_vars(payload[0], vs)
                collect_vars(payload[1], vs)
                op = "=" if pol else "!="
                lits_s.append(f"{fmt_term(payload[0])} {op} {fmt_term(payload[1])}")
            else:
                for a in payload[1]:
                    collect_vars(a, vs)
                atom = f"{payload[0]}({','.join(fmt_term(a) for a in payload[1])})" if payload[1] else payload[0]
                lits_s.append(atom if pol else f"~ {atom}")
        body = " | ".join(lits_s)
        if vs:
            conj_parts.append(f"( ! [{','.join(sorted(vs))}] : ( {body} ) )")
        else:
            conj_parts.append(f"( {body} )")

    # Convert `interpretation-domains` / `interpretation-mappings` to `axiom` per Appendix A.3.
    ax_text = re.sub(r"interpretation-(?:domains|mappings)", "axiom", interp_text)
    # Prove each clause C_i individually (logically equivalent to M |- /\_i C_i, avoids Skolem blowup)
    proved = 0
    for idx_c, conj in enumerate(conj_parts):
        verif_prob = f"{ax_text}\nfof(verify_clause_{idx_c},conjecture,\n    {conj} ).\n"
        with tempfile.NamedTemporaryFile("w", suffix=".p", delete=False) as tf:
            tf.write(verif_prob)
            tname = tf.name
        try:
            proc = subprocess.run(
                [str(EPROVER_BIN), "--auto", "--tstp-format", f"--cpu-limit={max(2, int(timeout_s))}", tname],
                capture_output=True, text=True, timeout=timeout_s + 2.0,
            )
            if "SZS status Theorem" not in proc.stdout:
                return False, f"EProverFailedClause({idx_c}/{len(conj_parts)})"
            proved += 1
        except Exception as exc:
            return False, f"EProverError({exc!r})"
        finally:
            Path(tname).unlink(missing_ok=True)
    return True, f"EProverAppendixA3Theorem({proved}/{len(conj_parts)}_clauses)"


if __name__ == "__main__":
    # Quick self-test on Associative Semigroup 2-element left-zero model.
    cnf = "cnf(assoc, axiom, m(m(X, Y), Z) = m(X, m(Y, Z))).\ncnf(sep, negated_conjecture, m(a, b) != m(b, a)).\n"
    exp = export_finite_model_tptp(
        "assoc_left_zero", 2, {"a": 0, "b": 1},
        {"m": {(0, 0): 0, (0, 1): 0, (1, 0): 1, (1, 1): 1}}, {},
        provenance_comment="Left-zero 2-element semigroup self-test",
    )
    ok1, d1 = verify_tptp_interp_independent(cnf, exp)
    ok2, d2 = verify_tptp_interp_via_eprover_appendix_a3(cnf, exp)
    print("Route 1 (independent parser):", ok1, d1)
    print("Route 2 (E Prover Appendix A.3):", ok2, d2)
    sys.exit(0 if (ok1 and ok2) else 1)
