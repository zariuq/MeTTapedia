#!/usr/bin/env python3
"""
Results of model recovery, by claim and outcome.

Claims: `SystemCertified, ModelRecovered,
AlternativeModel, FiniteModel, QuotientCardinality, NoFiniteModel, InfiniteOnly,
Refuted`.
Outcomes: `ACCEPTED, MISSING_ARTIFACT,
UNSUPPORTED, DECLINED, TIMEOUT, MALFORMED, REJECTED, CHECKER_ERROR, UNKNOWN`.

Only a named witness that is bound to its input and accepted by an independent replay
counts as accepted. Declined, unknown, unsupported and timed-out runs are listed as such.
"""

from __future__ import annotations

import hashlib
import json
import pathlib
from collections import Counter, defaultdict
from dataclasses import asdict, dataclass, field
from enum import Enum
from typing import Dict, List, Optional, Sequence, Set, Tuple


class Claim(str, Enum):
    SYSTEM_CERTIFIED = "SystemCertified"
    MODEL_RECOVERED = "ModelRecovered"
    ALTERNATIVE_MODEL = "AlternativeModel"
    FINITE_MODEL = "FiniteModel"
    QUOTIENT_CARDINALITY = "QuotientCardinality"
    NO_FINITE_MODEL = "NoFiniteModel"
    INFINITE_ONLY = "InfiniteOnly"
    REFUTED = "Refuted"


class Outcome(str, Enum):
    ACCEPTED = "ACCEPTED"
    ATP_REPORTED = "ATP_REPORTED"  # solver status, not a replayed certificate
    MISSING_ARTIFACT = "MISSING_ARTIFACT"
    UNSUPPORTED = "UNSUPPORTED"
    DECLINED = "DECLINED"
    TIMEOUT = "TIMEOUT"
    MALFORMED = "MALFORMED"
    REJECTED = "REJECTED"
    CHECKER_ERROR = "CHECKER_ERROR"
    UNKNOWN = "UNKNOWN"


def sha256_str(s: str) -> str:
    return hashlib.sha256(s.encode("utf-8")).hexdigest()


@dataclass
class ScoreRow:
    problem_id: str
    input_sha256: str
    run_id: str
    provenance: str  # e.g. archived_original | fresh_vampire | fresh_eprover | paper_fig1 | synthetic_control | out_of_sample
    claim: Claim
    method: str      # e.g. ceta_3_10_kbo | cetta_ordered_gj | lean_kernel_replay | cetta_rqm_dta | cetta_finite_table | cetta_gobs_rotate
    outcome: Outcome
    witness_id: str = ""
    witness_sha256: str = ""
    cardinality_value: Optional[str] = None
    gen_ms: float = 0.0
    replay_ms: float = 0.0
    cert_bytes: int = 0
    detail: str = ""

    def is_valid_acceptance(self) -> bool:
        return (
            self.outcome == Outcome.ACCEPTED
            and bool(self.input_sha256)
            and bool(self.witness_id)
            and bool(self.witness_sha256)
        )

    def to_dict(self) -> Dict:
        d = asdict(self)
        d["claim"] = self.claim.value
        d["outcome"] = self.outcome.value
        d["valid_acceptance"] = self.is_valid_acceptance()
        return d


@dataclass
class NegativeControlRow:
    control_id: str
    category: str
    method: str
    expected_outcomes: Tuple[Outcome, ...]
    actual_outcome: Outcome
    passed: bool
    detail: str = ""

    def to_dict(self) -> Dict:
        return {
            "control_id": self.control_id,
            "category": self.category,
            "method": self.method,
            "expected_outcomes": [o.value for o in self.expected_outcomes],
            "actual_outcome": self.actual_outcome.value,
            "passed": self.passed,
            "detail": self.detail,
        }


class Scoreboard:
    def __init__(self, suite_name: str, denominator_ids: Optional[Sequence[str]] = None):
        self.suite_name = suite_name
        self.denominator_ids: List[str] = list(denominator_ids) if denominator_ids is not None else []
        self.rows: List[ScoreRow] = []
        self.negative_controls: List[NegativeControlRow] = []

    def add(self, row: ScoreRow) -> None:
        # Enforce strict input/witness binding: never allow an un-bound accepted.
        if row.outcome == Outcome.ACCEPTED and not row.is_valid_acceptance():
            row.outcome = Outcome.CHECKER_ERROR
            row.detail = f"Unbound acceptance downgraded to CHECKER_ERROR: {row.detail}"
        self.rows.append(row)

    def add_negative_control(self, ctrl: NegativeControlRow) -> None:
        self.negative_controls.append(ctrl)

    def unique_accepted_by_claim(self) -> Dict[str, Set[str]]:
        out: Dict[str, Set[str]] = defaultdict(set)
        for r in self.rows:
            if r.is_valid_acceptance():
                out[r.claim.value].add(r.problem_id)
        return dict(out)

    def unique_accepted_by_claim_and_method(self) -> Dict[Tuple[str, str], Set[str]]:
        out: Dict[Tuple[str, str], Set[str]] = defaultdict(set)
        for r in self.rows:
            if r.is_valid_acceptance():
                out[(r.claim.value, r.method)].add(r.problem_id)
        return dict(out)

    def outcome_breakdown(self) -> Dict[str, Dict[str, int]]:
        by_claim: Dict[str, Counter] = defaultdict(Counter)
        for r in self.rows:
            by_claim[r.claim.value][r.outcome.value] += 1
        return {k: dict(v) for k, v in by_claim.items()}

    def positive_failures(self, required_claims: Sequence[Tuple[str, Claim]]) -> List[Tuple[str, Claim, List[str]]]:
        """Return every (problem_id, required_claim) lacking a valid accepted row."""
        accepted_pairs = {(r.problem_id, r.claim) for r in self.rows if r.is_valid_acceptance()}
        misses = []
        for pid, claim in required_claims:
            if (pid, claim) not in accepted_pairs:
                seen = [f"{r.method}:{r.outcome.value}" for r in self.rows if r.problem_id == pid and r.claim == claim]
                misses.append((pid, claim, seen or ["NO_ROW"]))
        return misses

    def summary(self) -> Dict:
        denom = len(self.denominator_ids) if self.denominator_ids else len({r.problem_id for r in self.rows})
        uniq_claim = {k: len(v) for k, v in self.unique_accepted_by_claim().items()}
        uniq_cm = {f"{c}::{m}": len(v) for (c, m), v in self.unique_accepted_by_claim_and_method().items()}
        neg_pass = sum(1 for c in self.negative_controls if c.passed)
        return {
            "suite_name": self.suite_name,
            "denominator": denom,
            "total_rows": len(self.rows),
            "unique_accepted_by_claim": uniq_claim,
            "unique_accepted_by_claim_and_method": uniq_cm,
            "outcome_breakdown": self.outcome_breakdown(),
            "negative_controls_passed": neg_pass,
            "negative_controls_total": len(self.negative_controls),
        }

    def save_jsonl(self, path: pathlib.Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        with path.open("w", encoding="utf-8") as fp:
            for r in self.rows:
                fp.write(json.dumps(r.to_dict()) + "\n")

    def save_summary_json(self, path: pathlib.Path) -> None:
        path.parent.mkdir(parents=True, exist_ok=True)
        data = self.summary()
        data["negative_controls"] = [c.to_dict() for c in self.negative_controls]
        path.write_text(json.dumps(data, indent=2), encoding="utf-8")
