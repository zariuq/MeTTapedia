"""Shared fixed-cardinality CNF translation and RUP replay; no solver calls."""
from __future__ import annotations

import itertools
import json
from pathlib import Path
from typing import Any, Dict, List, Optional, Sequence, Tuple

from cert_format import ast_vars


def lift_ast(ast: Any, inc: Dict[str, Any]) -> Any:
    if ast[0] == "V":
        return ast
    if ast[0] == "C":
        return ["C", inc["const_map"][ast[1]]]
    return ["F", inc["func_map"][ast[1]], [lift_ast(x, inc) for x in ast[2]]]


def get_task_equations(task: Dict[str, Any], *, include_source: bool = True, include_final: bool = True) -> List[Tuple[Any, Any]]:
    """Collect deduplicated equations over `task['signature']`."""
    seen: set[str] = set()
    eqs: List[Tuple[Any, Any]] = []
    if include_final:
        for l, r in task["final_equations"]:
            key = json.dumps([l, r], separators=(",", ":"))
            if key not in seen:
                seen.add(key)
                eqs.append((l, r))
    if include_source:
        inc = task["inclusion"]
        for l, r in task.get("source_obligations", []):
            ll, rr = lift_ast(l, inc), lift_ast(r, inc)
            key = json.dumps([ll, rr], separators=(",", ":"))
            if key not in seen:
                seen.add(key)
                eqs.append((ll, rr))
    return eqs


# ---------------------------------------------------------------------------
# Independent Pure-Python RUP Proof Verifier
# ---------------------------------------------------------------------------

def verify_rup_proof(
    cnf_clauses: Sequence[Sequence[int]],
    rup_lines: Sequence[str],
) -> Tuple[bool, str]:
    """
    Independently verify a RUP (Reverse Unit Propagation) proof against `cnf_clauses`.
    Each line in `rup_lines` is a space-separated list of non-zero ints ending with `0`.
    Returns `(True, msg)` iff every step is a valid RUP step and the final derived
    clause is the empty clause `[]`. Fail-closed on any malformed step or non-RUP clause.
    """
    clauses: List[List[int]] = []
    pos_occ: Dict[int, List[int]] = {}
    units: List[int] = []
    empty = False

    def add_clause(cl: List[int]) -> None:
        nonlocal empty
        if not cl:
            empty = True
        elif len(cl) == 1:
            units.append(cl[0])
        idx = len(clauses)
        clauses.append(cl)
        for lit in cl:
            pos_occ.setdefault(lit, []).append(idx)

    for cl in cnf_clauses:
        cl_list = list(dict.fromkeys(cl))
        if any(-lit in cl_list for lit in cl_list):
            continue
        add_clause(cl_list)

    def unit_propagate_conflict(assumed_true: List[int]) -> bool:
        val: Dict[int, bool] = {}
        queue: List[int] = []

        def assign(lit: int) -> bool:
            v = abs(lit)
            sign = lit > 0
            if v in val:
                return val[v] == sign
            val[v] = sign
            queue.append(lit)
            return True

        if empty:
            return True
        for lit in units:
            if not assign(lit):
                return True
        for lit in assumed_true:
            if not assign(lit):
                return True

        head = 0
        while head < len(queue):
            true_lit = queue[head]
            head += 1
            false_lit = -true_lit
            for ci in pos_occ.get(false_lit, ()):
                c = clauses[ci]
                sat = False
                unassigned_lit = 0
                unassigned_cnt = 0
                for lit in c:
                    v = abs(lit)
                    if v in val:
                        if val[v] == (lit > 0):
                            sat = True
                            break
                    else:
                        unassigned_lit = lit
                        unassigned_cnt += 1
                        if unassigned_cnt > 1:
                            break
                if sat:
                    continue
                if unassigned_cnt == 0:
                    return True
                if unassigned_cnt == 1:
                    if not assign(unassigned_lit):
                        return True
        return False

    derived_empty = False
    step_no = 0
    for raw in rup_lines:
        line = raw.strip()
        if not line or line.startswith("c") or line.startswith("d "):
            continue
        if derived_empty:
            return False, "unexpected proof step after the empty clause"
        parts = line.split()
        try:
            nums = [int(p) for p in parts]
        except ValueError:
            return False, f"malformed RUP line {step_no}: {line!r}"
        if not nums or nums[-1] != 0:
            return False, f"RUP line {step_no} missing terminating 0: {line!r}"
        cl = list(dict.fromkeys(nums[:-1]))
        if any(x == 0 for x in cl):
            return False, f"RUP line {step_no} has embedded 0"
        step_no += 1
        if not unit_propagate_conflict([-lit for lit in cl]):
            return False, f"RUP check failed at step {step_no}: clause {cl}"
        add_clause(cl)
        if len(cl) == 0:
            derived_empty = True

    if not derived_empty and empty:
        derived_empty = True
    if not derived_empty:
        return False, f"RUP proof ended after {step_no} steps without deriving empty clause"
    return True, f"RUP verified ({step_no} steps)"


# ---------------------------------------------------------------------------
# Exact SAT Flattening Encoder for Arbitrary Ranked Signatures
# ---------------------------------------------------------------------------

class ExactFiniteModelEncoder:
    """
    Encodes: "There exists a total Σ-structure on Fin k validating every equation
    under every valuation ρ : Vars → Fin k and separating every ground goal pair in Δ."
    """

    def __init__(
        self,
        task: Dict[str, Any],
        k: int,
        sym_break: bool = False,
        max_clauses: int = 2_500_000,
        equations_override: Optional[List[Tuple[Any, Any]]] = None,
        signature_override: Optional[Dict[str, Any]] = None,
        goals_override: Optional[List[Tuple[Any, Any]]] = None,
    ):
        self.task = task
        self.k = k
        self.sym_break = sym_break
        self.max_clauses = max_clauses

        sig = signature_override if signature_override is not None else task["signature"]
        self.constants: List[str] = list(sig["constants"])
        self.functions: List[Tuple[str, int]] = sorted((str(f), int(a)) for f, a in sig["functions"].items())
        self.func_arity: Dict[str, int] = dict(self.functions)
        self.equations: List[Tuple[Any, Any]] = (
            equations_override if equations_override is not None else get_task_equations(task)
        )
        self.goals: List[Tuple[Any, Any]] = (
            goals_override if goals_override is not None else [(g[0], g[1]) for g in task["goal_distinctions"]]
        )

        self.next_var = 1
        self.clauses: List[List[int]] = []
        self.const_vars: Dict[str, List[int]] = {}
        self.func_vars: Dict[Tuple[str, Tuple[int, ...]], List[int]] = {}
        self.ground_memo: Dict[str, Any] = {}
        self.trivially_unsat = False
        self.encoding_aborted = False
        self.abort_reason = ""

    def _new_var(self) -> int:
        v = self.next_var
        self.next_var += 1
        return v

    def _add_clause(self, cl: List[int]) -> None:
        if len(self.clauses) >= self.max_clauses:
            self.encoding_aborted = True
            self.abort_reason = f"clause budget {self.max_clauses} exceeded at k={self.k}"
            return
        self.clauses.append(cl)
        if len(cl) == 0:
            self.trivially_unsat = True

    def _new_domain_vec(self) -> List[int]:
        vec = [self._new_var() for _ in range(self.k)]
        self._add_clause(list(vec))
        for i in range(self.k):
            for j in range(i + 1, self.k):
                self._add_clause([-vec[i], -vec[j]])
        return vec

    def encode(self) -> bool:
        k = self.k
        for c in self.constants:
            self.const_vars[c] = self._new_domain_vec()

        if self.sym_break and self.constants:
            for idx, c in enumerate(self.constants):
                if idx >= k - 1:
                    break
                vec = self.const_vars[c]
                for v in range(idx + 1, k):
                    self._add_clause([-vec[v]])
                if idx >= 1:
                    for v in range(1, min(idx + 1, k)):
                        cl = [-vec[v]] + [self.const_vars[self.constants[j]][v - 1] for j in range(idx)]
                        self._add_clause(cl)

        total_cells = sum(k ** ar for _, ar in self.functions)
        if total_cells * (k * k // 2 + 2) > self.max_clauses:
            self.encoding_aborted = True
            self.abort_reason = f"function table size {total_cells} too large for k={k}"
            return False

        for fname, ar in self.functions:
            for tup in itertools.product(range(k), repeat=ar):
                self.func_vars[(fname, tup)] = self._new_domain_vec()
                if self.encoding_aborted:
                    return False

        for s, t in self.goals:
            rs = self._encode_term(s, {}, {})
            rt = self._encode_term(t, {}, {})
            if self.encoding_aborted:
                return False
            self._enforce_neq(rs, rt)
            if self.trivially_unsat:
                return True

        for lhs, rhs in self.equations:
            vs = sorted(ast_vars(lhs) | ast_vars(rhs))
            n_vals = k ** len(vs)
            if n_vals > 400_000:
                self.encoding_aborted = True
                self.abort_reason = f"equation has {len(vs)} vars ({n_vals} valuations at k={k})"
                return False
            for vals in itertools.product(range(k), repeat=len(vs)):
                env = dict(zip(vs, vals))
                local_memo: Dict[str, Any] = {}
                rl = self._encode_term(lhs, env, local_memo)
                rr = self._encode_term(rhs, env, local_memo)
                if self.encoding_aborted:
                    return False
                self._enforce_eq(rl, rr)
                if self.trivially_unsat:
                    return True
        return not self.encoding_aborted

    def _encode_term(self, term: Any, env: Dict[str, int], local_memo: Dict[str, Any]) -> Tuple[str, Any]:
        tag = term[0]
        if tag == "V":
            return ("fixed", env[term[1]])
        if tag == "C":
            return ("vec", self.const_vars[term[1]])

        fname = term[1]
        args = term[2]
        is_ground = not env
        key = json.dumps(term, separators=(",", ":"))
        if is_ground and key in self.ground_memo:
            return self.ground_memo[key]
        if key in local_memo:
            return local_memo[key]

        child_reps = [self._encode_term(a, env, local_memo) for a in args]
        if self.encoding_aborted:
            return ("fixed", 0)

        if all(r[0] == "fixed" for r in child_reps):
            tup = tuple(r[1] for r in child_reps)
            res = ("vec", self.func_vars[(fname, tup)])
            if is_ground:
                self.ground_memo[key] = res
            local_memo[key] = res
            return res

        out_vec = self._new_domain_vec()
        if self.encoding_aborted:
            return ("vec", out_vec)

        k = self.k
        non_fixed_pos = [i for i, r in enumerate(child_reps) if r[0] == "vec"]
        fixed_vals = [r[1] if r[0] == "fixed" else 0 for r in child_reps]

        for combo in itertools.product(range(k), repeat=len(non_fixed_pos)):
            tup_list = list(fixed_vals)
            prefix_lits: List[int] = []
            for pos, val in zip(non_fixed_pos, combo):
                tup_list[pos] = val
                prefix_lits.append(-child_reps[pos][1][val])
            f_vec = self.func_vars[(fname, tuple(tup_list))]
            for out_val in range(k):
                self._add_clause(prefix_lits + [-f_vec[out_val], out_vec[out_val]])
            if self.encoding_aborted:
                return ("vec", out_vec)

        res = ("vec", out_vec)
        if is_ground:
            self.ground_memo[key] = res
        local_memo[key] = res
        return res

    def _enforce_eq(self, r1: Tuple[str, Any], r2: Tuple[str, Any]) -> None:
        t1, v1 = r1
        t2, v2 = r2
        if t1 == "fixed" and t2 == "fixed":
            if v1 != v2:
                self._add_clause([])
        elif t1 == "fixed" and t2 == "vec":
            self._add_clause([v2[v1]])
        elif t1 == "vec" and t2 == "fixed":
            self._add_clause([v1[v2]])
        else:
            for val in range(self.k):
                self._add_clause([-v1[val], v2[val]])
                self._add_clause([-v2[val], v1[val]])

    def _enforce_neq(self, r1: Tuple[str, Any], r2: Tuple[str, Any]) -> None:
        t1, v1 = r1
        t2, v2 = r2
        if t1 == "fixed" and t2 == "fixed":
            if v1 == v2:
                self._add_clause([])
        elif t1 == "fixed" and t2 == "vec":
            self._add_clause([-v2[v1]])
        elif t1 == "vec" and t2 == "fixed":
            self._add_clause([-v1[v2]])
        else:
            for val in range(self.k):
                self._add_clause([-v1[val], -v2[val]])

    def write_dimacs(self, path: Path) -> None:
        nvars = self.next_var - 1
        with open(path, "w") as f:
            f.write(f"p cnf {nvars} {len(self.clauses)}\n")
            for cl in self.clauses:
                f.write(" ".join(str(x) for x in cl) + " 0\n")

    def decode_model(self, model_lits: Sequence[int]) -> Tuple[Dict[str, int], Dict[str, List[int]]]:
        true_vars = {lit for lit in model_lits if lit > 0}
        const_interp: Dict[str, int] = {}
        for c, vec in self.const_vars.items():
            chosen = [v for v, lit in enumerate(vec) if lit in true_vars]
            if len(chosen) != 1:
                raise ValueError(f"Constant {c} has non-unique SAT values {chosen}")
            const_interp[c] = chosen[0]

        func_tables: Dict[str, List[int]] = {}
        k = self.k
        for fname, ar in self.functions:
            flat: List[int] = []
            for tup in itertools.product(range(k), repeat=ar):
                vec = self.func_vars[(fname, tup)]
                chosen = [v for v, lit in enumerate(vec) if lit in true_vars]
                if len(chosen) != 1:
                    raise ValueError(f"Function {fname}{tup} has non-unique SAT values {chosen}")
                flat.append(chosen[0])
            func_tables[fname] = flat
        return const_interp, func_tables
