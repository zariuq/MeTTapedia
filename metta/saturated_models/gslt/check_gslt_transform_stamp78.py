#!/usr/bin/env python3
"""Find finite-obstruction witnesses over the marked STAMP rows.
Use one GSLT theory per input law, a scoped disequality, and exact
conclusion replay. This checks direct proofs, not ATP status lines.
"""

from __future__ import annotations

import json
import argparse
import tempfile
from collections import Counter
from hashlib import sha256
import sys
from pathlib import Path
from typing import Dict, List

HERE = Path(__file__).resolve().parent
SAT_DIR = HERE.parent
AIHUB = (SAT_DIR / "../../..").resolve()
sys.path.insert(0, str(SAT_DIR))

from vampire_extract import App, Const, Term, Var, term_vars

from gslt import check_gslt_transform as engine
from stamp_replay import problem


def parse_sexpr(text: str):
    tokens = text.replace("(", " ( ").replace(")", " ) ").split()
    pos = 0

    def parse():
        nonlocal pos
        tok = tokens[pos]
        pos += 1
        if tok == "(":
            out = []
            while tokens[pos] != ")":
                out.append(parse())
            pos += 1
            return out
        return tok

    proof = parse()
    if pos != len(tokens):
        raise ValueError('trailing proof data')
    return proof


def sexpr_to_term(sx) -> Term:
    if sx[0] == "Var":
        return Var(sx[1])
    if sx[0] == "Const":
        return Const(sx[1])
    if sx[0] == "App":
        return App(sx[1], tuple(sexpr_to_term(a) for a in sx[2]))
    raise ValueError(f"Unknown term sexpr: {sx}")


def term_to_tcalc(t: Term, bmap: Dict[str, str]) -> str:
    if isinstance(t, Var):
        if t.name in bmap:
            return bmap[t.name]
        raise KeyError(f"unbound variable {t.name}")
    if isinstance(t, Const):
        return f'("{t.name.upper()}")'
    if isinstance(t, App):
        args = " ".join(term_to_tcalc(a, bmap) for a in t.args)
        return f'("{t.func.upper()}" {args})'
    raise ValueError(t)


def term_to_module(t: Term, vmap: Dict[str, str]) -> str:
    if isinstance(t, Var):
        return vmap[t.name]
    if isinstance(t, Const):
        return f'"{t.name.upper()}"()'
    if isinstance(t, App):
        args = ", ".join(term_to_module(a, vmap) for a in t.args)
        return f'"{t.func.upper()}"({args})'
    raise ValueError(t)


def translate_proof_to_ho_tcalc(
    pf_sx,
    ax_head: str,
    ax_vars: List[str],
    bmap: Dict[str, str],
    counter: List[int],
) -> str:
    def fresh(prefix: str = "v") -> str:
        counter[0] += 1
        return f"{prefix}{counter[0]}"

    head = pf_sx[0]
    if head == "FEqAxiom":
        if pf_sx[1] != "0":
            raise ValueError("foreign axiom")
        args = " ".join(term_to_tcalc(Var(v), bmap) for v in ax_vars)
        return f'("{ax_head}" {args})' if args else f'("{ax_head}")'
    if head == "FEqRefl":
        t = sexpr_to_term(pf_sx[1])
        return f'("PRefl" {term_to_tcalc(t, bmap)})'
    if head == "FEqSymm":
        return f'("PSymm" {translate_proof_to_ho_tcalc(pf_sx[1], ax_head, ax_vars, bmap, counter)})'
    if head == "FEqTrans":
        p1 = translate_proof_to_ho_tcalc(pf_sx[1], ax_head, ax_vars, bmap, counter)
        p2 = translate_proof_to_ho_tcalc(pf_sx[2], ax_head, ax_vars, bmap, counter)
        return f'("PTrans" {p1} {p2})'
    if head == "FEqSubst":
        # Interpret all right-hand sides in the old scope, simultaneously.
        # A later binder of the same name must not capture an earlier argument.
        arguments = {key: term_to_tcalc(sexpr_to_term(term), bmap) for key, term in pf_sx[1]}
        if len(arguments) != len(pf_sx[1]):
            raise ValueError("ambiguous substitution")
        return translate_proof_to_ho_tcalc(
            pf_sx[2], ax_head, ax_vars, {**bmap, **arguments}, counter)
    if head == "FEqRotate":
        x0 = pf_sx[1]
        F = sexpr_to_term(pf_sx[2])
        G = sexpr_to_term(pf_sx[3])
        pf_fg = pf_sx[4]
        bx = fresh("x")
        b_in = dict(bmap)
        b_in[x0] = bx
        F_s = f"({bx}. {term_to_tcalc(F, b_in)})"
        G_s = f"({bx}. {term_to_tcalc(G, b_in)})"
        p_s = f"({bx}. {translate_proof_to_ho_tcalc(pf_fg, ax_head, ax_vars, b_in, counter)})"
        t_s = term_to_tcalc(Var(x0), bmap)
        return f'("PRotate" {F_s} {G_s} {p_s} {t_s})'
    if head == "FEqRotateImage":
        x0 = pf_sx[1]
        F = sexpr_to_term(pf_sx[2])
        G = sexpr_to_term(pf_sx[3])
        H = sexpr_to_term(pf_sx[4])
        envF = {pair[0]: sexpr_to_term(pair[1]) for pair in pf_sx[5]}
        envG = {pair[0]: sexpr_to_term(pair[1]) for pair in pf_sx[6]}
        pf_fgh = pf_sx[7]
        h_vars = sorted(term_vars(H))
        if len(h_vars) != 2:
            raise ValueError("expected a binary image")
        u_v, v_v = h_vars
        bx = fresh("x")
        bu = fresh("u")
        bv = fresh("v")
        b_x = dict(bmap); b_x[x0] = bx
        b_uv = dict(bmap); b_uv[u_v] = bu; b_uv[v_v] = bv
        F_s = f"({bx}. {term_to_tcalc(F, b_x)})"
        G_s = f"({bx}. {term_to_tcalc(G, b_x)})"
        H_s = f"({bu}. ({bv}. {term_to_tcalc(H, b_uv)}))"
        aF1 = f"({bx}. {term_to_tcalc(envF[u_v], b_x)})"
        aF2 = f"({bx}. {term_to_tcalc(envF[v_v], b_x)})"
        aG1 = f"({bx}. {term_to_tcalc(envG[u_v], b_x)})"
        aG2 = f"({bx}. {term_to_tcalc(envG[v_v], b_x)})"
        p_s = f"({bu}. ({bv}. {translate_proof_to_ho_tcalc(pf_fgh, ax_head, ax_vars, b_uv, counter)}))"
        y1_s = term_to_tcalc(Var(u_v), bmap)
        y2_s = term_to_tcalc(Var(v_v), bmap)
        return f'("PRotateImage2" {F_s} {G_s} {H_s} {aF1} {aF2} {aG1} {aG2} {p_s} {y1_s} {y2_s})'
    if head == "FEqCancelL":
        x0 = pf_sx[1]
        F = sexpr_to_term(pf_sx[2])
        G = sexpr_to_term(pf_sx[3])
        u_t = sexpr_to_term(pf_sx[4])
        v_t = sexpr_to_term(pf_sx[5])
        pf_fg = pf_sx[6]
        pf_eq = pf_sx[7]
        bx = fresh("x")
        b_in = dict(bmap); b_in[x0] = bx
        F_s = f"({bx}. {term_to_tcalc(F, b_in)})"
        G_s = f"({bx}. {term_to_tcalc(G, b_in)})"
        u_s = term_to_tcalc(u_t, bmap)
        v_s = term_to_tcalc(v_t, bmap)
        pfg_s = f"({bx}. {translate_proof_to_ho_tcalc(pf_fg, ax_head, ax_vars, b_in, counter)})"
        peq_s = translate_proof_to_ho_tcalc(pf_eq, ax_head, ax_vars, bmap, counter)
        return f'("PCancelL" {F_s} {G_s} {u_s} {v_s} {pfg_s} {peq_s})'
    if head == "FEqBinarySwapFiber":
        x0, y0, z0 = pf_sx[1], pf_sx[2], pf_sx[3]
        L = sexpr_to_term(pf_sx[4])
        G = sexpr_to_term(pf_sx[5])
        f_t = sexpr_to_term(pf_sx[6])
        a_t = sexpr_to_term(pf_sx[7])
        y1_t = sexpr_to_term(pf_sx[8])
        y2_t = sexpr_to_term(pf_sx[9])
        pf_lg = pf_sx[10]
        pf_swap = pf_sx[11]
        pf_coll = pf_sx[12]
        by, bx, bz = fresh("y"), fresh("x"), fresh("z")
        b_yx = dict(bmap); b_yx[y0] = by; b_yx[x0] = bx
        b_xz = dict(bmap); b_xz[x0] = bx; b_xz[z0] = bz
        L_s = f"({by}. ({bx}. {term_to_tcalc(L, b_yx)}))"
        G_s = f"({by}. ({bx}. {term_to_tcalc(G, b_yx)}))"
        f_s = f"({bx}. ({bz}. {term_to_tcalc(f_t, b_xz)}))"
        a_s = term_to_tcalc(a_t, bmap)
        y1_s = term_to_tcalc(y1_t, bmap)
        y2_s = term_to_tcalc(y2_t, bmap)
        plg_s = f"({by}. ({bx}. {translate_proof_to_ho_tcalc(pf_lg, ax_head, ax_vars, b_yx, counter)}))"
        psw_s = f"({by}. ({bx}. {translate_proof_to_ho_tcalc(pf_swap, ax_head, ax_vars, b_yx, counter)}))"
        pco_s = translate_proof_to_ho_tcalc(pf_coll, ax_head, ax_vars, bmap, counter)
        return f'("PBinarySwapFiber" {L_s} {G_s} {f_s} {a_s} {y1_s} {y2_s} {plg_s} {psw_s} {pco_s})'
    raise ValueError(f"Unsupported rule {head}")


def module_for(axiom):
    """Compile one open law. The goal is supplied by the caller, not by the law."""
    names = sorted(term_vars(axiom.lhs) | term_vars(axiom.rhs))
    args = [f"v{i}" for i in range(len(names))]
    env = dict(zip(names, args, strict=True))
    params = ", ".join(f"{a}:Term" for a in args)
    left, right = (term_to_module(t, env) for t in (axiom.lhs, axiom.rhs))
    source = (HERE / "FiniteBijectivity.module").read_text()
    prefix, end, _ = source.partition("  Theory Stamp477(")
    if not end:
        raise ValueError("missing finite-question theory")
    return prefix + f'''  Theory Law(base:FiniteQuestion) {{
    base
    Terms {{
      C . |- "c" : Term;
      PAx . {params} |- "ax" {" ".join(args)} : Proof;
    }}
    Inferences {{
      Ax . {params} |- proves("PAx"({", ".join(args)}), {left}, {right});
    }}
  }}
  Theory RunLaw() {{ Law(FiniteQuestion(MagmaSig(Base()))) }}
  theory RunLaw()
}}
''', names


def compile_law(source, workspace):
    key = sha256(source.encode()).hexdigest()
    module = workspace / f"{key}.module"
    dest = module.with_suffix(".tcalc")
    if not dest.exists():
        module.write_text(source)
        ok, detail, _ = engine.compile_theory(module, "RunLaw", dest)
        if not ok:
            raise RuntimeError(f"GSLT compilation: {detail}")
    return dest.read_text()


def confirm(program, proof, left, right):
    # The source disequality may have the reverse orientation. Require the
    # positive proof to match exactly one orientation, then use native Symm.
    cmd = f"(derive proves {proof})"
    rc, lines, err = engine.run_tcalc(program, [cmd], "orient")
    answers = [s for s in lines if s.startswith("(answer ")]
    if rc or len(answers) != 1:
        raise ValueError(f"expected a unique equation: {err} {lines[:1]}")
    if answers[0].startswith(f"(answer proves (arguments {right} {left}) (evidence "):
        proof = f'("PSymm" {proof})'
    elif not answers[0].startswith(f"(answer proves (arguments {left} {right}) (evidence "):
        raise ValueError("proof concludes a different equation")
    goal = f"(refutes {proof} {left} {right})"
    ok, detail, receipt = engine.derive_and_replay(program, f"(derive {goal[1:]}", "refute")
    if not ok:
        raise ValueError(detail)
    return goal, receipt


def replay_saved(program, script, left, right):
    """Use only the checked program and this case's requested output ports."""
    if not script.startswith(program + "\n(read-judgment "):
        raise ValueError("receipt compiled in a different theory")
    command = script[len(program):].strip()
    if len(command.splitlines()) != 1 or not command.endswith(f" {left} {right})))"):
        raise ValueError("wrong conclusion endpoints")
    receipt, sep, body = command.removeprefix("(read-judgment ").partition(" (conclusion ")
    if not sep or not body.startswith("(refutes "):
        raise ValueError("missing refutation conclusion")
    goal = body[:-2]
    for term in (receipt, goal):
        parse_sexpr(term)  # exactly one tree
    rc, lines, err = engine.run_tcalc(program, [command], "saved")
    if rc or len(lines) != 1 or not lines[0].startswith("(judgment-proof checked (refutes "):
        raise ValueError(f"saved receipt did not replay: {err} {lines[:1]}")
    return goal, receipt


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--data", type=Path, default=AIHUB / "scratch/saturated-models/stamp")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--replay", type=Path, help="check saved receipts without proof search")
    mode.add_argument("--save", type=Path, help="new directory for proof receipts")
    args = parser.parse_args()
    rows = json.loads((args.data / "manifest_817.json").read_text())["rows"]
    targets = [row for row in rows if row["needs_infin_color"]]
    if len(targets) != 304 or len({row["id"] for row in targets}) != 304:
        raise ValueError("unexpected STAMP denominator")
    if args.save:
        args.save.mkdir(parents=True, exist_ok=False)
    if not args.replay:
        import obstruction_synth as obs
    counts = Counter()
    seen = set()
    with tempfile.TemporaryDirectory(prefix="stamp-") as directory:
        engine.WORK = Path(directory)
        for row in targets:
            clauses, _ = problem(row)
            name = row["cnf_sha256"]
            ax, neg = (c[0] for c in clauses)
            src, names = module_for(ax)
            left, right = (term_to_tcalc(t, {}) for t in (neg.lhs, neg.rhs))
            if args.replay:
                path = args.replay / (name + ".tcalc")
                if not path.exists():
                    continue
                program = compile_law(src, engine.WORK)
                goal, receipt = replay_saved(program, path.read_text(), left, right)
                rule = "saved"
            else:
                hit = obs.synthesize_tier1_finite_eq_proof(clauses)
                if hit is None:
                    continue
                index, raw, rule = hit
                if index != 1 or not obs.verify_tier1_in_cetta(clauses, index, raw).startswith("(CertifiedNoFiniteModel "):
                    raise ValueError(f"{row['id']}: source proof not checked")
                program = compile_law(src, engine.WORK)
                proof = translate_proof_to_ho_tcalc(parse_sexpr(raw), "PAx", names, {}, [0])
                goal, receipt = confirm(program, proof, left, right)
            # A different endpoint is well sorted but must fail with this receipt.
            wrong = goal.removesuffix(right + ")") + left + ")"
            rc, lines, err = engine.run_tcalc(program, [
                f"(read-judgment {receipt} (conclusion {wrong}))"], "other")
            if rc or lines != ["(judgment-proof invalid)"]:
                raise ValueError(f"{row['id']}: wrong conclusion: {lines[:1]} {err}")
            if args.save:
                (args.save / (name + ".module")).write_text(src)
                (args.save / (name + ".tcalc")).write_text(
                    program + f"\n(read-judgment {receipt} (conclusion {goal}))\n")
            counts[rule] += 1
            seen.add(src)
            print(row["id"], rule, "checked", flush=True)
    total = sum(counts.values())
    print(f"{total}/{len(targets)} direct proofs, {len(seen)} isolated laws, "
          f"{total} changed conclusions refused: {dict(counts)}")
    return int(total < 78)


if __name__ == "__main__":
    raise SystemExit(main())
