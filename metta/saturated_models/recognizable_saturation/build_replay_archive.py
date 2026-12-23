#!/usr/bin/env python3
"""Build a reproducible snapshot without replacing previous evidence."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import shutil
import tempfile
import sys
import zipfile

WORK_ROOT = Path(os.environ.get("SATURATION_WORK_ROOT", Path.cwd() / "recog-sat-asym")).resolve()
BASELINE_DIR = Path(os.environ.get("FINITE_IMAGES_BASELINE_DIR", WORK_ROOT / "baseline_unpack")).resolve()
EXCHANGE_DIR = Path(__file__).resolve().parent / "exchange_fixture"
EXCHANGE_VERIFIER = Path(__file__).resolve().parent / "verify_exchange_and_receipts.py"
A3_DIR = WORK_ROOT / "trackA3_runs"
TC_DIR = WORK_ROOT / "trackC_runs"

OUT_ZIP = Path(sys.argv[1]) if len(sys.argv) > 1 else (WORK_ROOT / "recog-sat-asym-replay.zip")

REPLAY_TXT = """# Reproducible Replay Instructions — Recognizable Saturation & Asymmetric Finite Images

The Python verifier checks the saved evidence, not the discovery history or the Lean proofs.
Check the zip digest against a separately obtained copy before running its code.
The internal manifest detects accidental changes, not a replacement of both verifier and data.

## 1. Standalone replay (Python 3.10+, standard library only)

```bash
sha256sum -c SHA256SUMS
python3 -I -B verify_all.py
```

Expected checks:
1. All manifest SHA-256 hashes match (`SHA256SUMS`).
2. Exchange Case fixture (`exchange_fixture/`): 14/14 checks pass, including acceptance of the
   2-point swap model for `b(c) != c`, acceptance of the adjacent negative case dropping
   `g(f(x)) = x`, all 6 structured receipts (`disagreeing_model_pair`, `invalid_expansion`,
   `inapplicable_recognizer`, `suspended_attempt`, `verified_bound`, `unbounded_obstruction`),
   and refusal of the missing-observations control and 3 rehashed mutations (`goal_collapsed`, `equation_falsified`,
   `source_obligations_mismatch`).
3. Track A3 raw Vampire 5.0.1 and E 3.3.3 traces (`trackA3/`): all 29 runs match input and raw
   SHA-256 digests; no preprocessing-elimination (`-updr on`) or AVATAR branch (`-av on`) trace
   is mislabeled as unmodified saturation.
4. Track C certificates (`trackC/`): 78/78 single-table size-21 certificates, 78/78 best-found
   certificates (68 size-11 + 10 size-21), and 64 transfer certificates (two modes; not 64 distinct problems)
   pass fail-closed `cert_format.verify_certificate_strict` against stripped `producer_inputs/`.
5. 20 RUP proofs: both laws at sizes 2–5 for raw CNFs regenerated from source,
   and 2–7 for the supplied structural CNFs. Structural encoding correctness and
   the table-search ablations are not independently replayed here. These are
   not proofs of minimum model size.

## 2. Independent Receiving-Side Lean 4 Replay

From the Lean workspace root, stage `discovered_certs/` from either `trackC/certs_min_78/` or
`trackC/certs_size21_78/` alongside `trackC/producer_inputs/` and run:

```bash
lake env lean --run Mettapedia/Tools/Formats/SaturatedModels/FiniteImages/Replay.lean <staged_dir>
```

Expected output:
`78 accepted, 78 changed questions and 78 impossible goals refused`

## 3. Lean 4 Kernel Theory & 78-Task Validation Build

Build all 6 theory modules plus the 78-task kernel validation module with strict warnings:

```bash
lake build \\
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.Promises \\
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFreeNoComputableModel \\
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.PromiseSeparations \\
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.CoveringSuperposition \\
  Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ExchangeCase \\
  Mettapedia.Logic.SaturatedModels.AsymmetricImages.Law1486Structure \\
  Mettapedia.Validation.SaturatedModels.AsymmetricImages.Discovered78Proofs
```

All principal theorems depend strictly on standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`) with zero `sorry`, zero `admit`, zero `native_decide`, and zero extra axioms.
"""


def sha256_file(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def assemble(STAGE_DIR: Path) -> None:
    # Top-level standalone verifier & pure codecs (NO producers!)
    shutil.copy2(BASELINE_DIR / "cert_format.py", STAGE_DIR / "cert_format.py")
    shutil.copy2(BASELINE_DIR / "finite_encoding.py", STAGE_DIR / "finite_encoding.py")
    shutil.copy2(Path(__file__).with_name("verify_replay.py"), STAGE_DIR / "verify_all.py")
    (STAGE_DIR / "REPLAY.txt").write_text(REPLAY_TXT, encoding="utf-8")

    # Exchange fixture + standalone reader
    ex_dst = STAGE_DIR / "exchange_fixture"
    shutil.copytree(EXCHANGE_DIR, ex_dst)
    shutil.copy2(EXCHANGE_VERIFIER, ex_dst / EXCHANGE_VERIFIER.name)

    # Preserve the raw trace bytes.
    a3_dst = STAGE_DIR / "trackA3"
    # Other experiments may share the scratch directory. Include only recorded runs.
    (a3_dst / "raw").mkdir(parents=True)
    (a3_dst / "inputs").mkdir()
    ledger = A3_DIR / "trackA3_results.json"
    shutil.copy2(ledger, a3_dst)
    data = json.loads(ledger.read_text())
    for name in data["input_hashes"]:
        if name != Path(name).name:
            raise ValueError(name)
        shutil.copy2(A3_DIR / "inputs" / name, a3_dst / "inputs")
    for run in data["runs"]:
        name = run["id"] + ".txt"
        if name != Path(name).name:
            raise ValueError(name)
        shutil.copy2(A3_DIR / "raw" / name, a3_dst / "raw")

    # Only successful transfer certificates need stripped inputs.
    tc_dst = STAGE_DIR / "trackC"
    tc_dst.mkdir()
    for sub in ("certs_size21_78", "certs_min_78", "certs_transfer", "rup_exclusions"):
        shutil.copytree(TC_DIR / sub, tc_dst / sub)
    for jf in ("blind_tables.json", "ablation_results.json", "exclusion_results.json",
               "transfer_results.json", "trackC_summary.json"):
        shutil.copy2(TC_DIR / jf, tc_dst / jf)

    # Copy stripped producer_inputs for every referenced cert
    pin_dst = tc_dst / "producer_inputs"
    pin_dst.mkdir()
    needed_hashes = set()
    for cdir in (tc_dst / "certs_size21_78", tc_dst / "certs_min_78", tc_dst / "certs_transfer"):
        for cf_path in cdir.glob("cert_*.json"):
            needed_hashes.add(cf_path.stem.split("_")[-1])
    for th16 in sorted(needed_hashes):
        src_p = BASELINE_DIR / "producer_inputs" / f"task_{th16}.json"
        shutil.copy2(src_p, pin_dst / f"task_{th16}.json")

    # Generate SHA256SUMS over every file in STAGE_DIR (except SHA256SUMS itself)
    all_files = sorted(p for p in STAGE_DIR.rglob("*") if p.is_file())
    sums_lines = [f"{sha256_file(p)}  {p.relative_to(STAGE_DIR).as_posix()}" for p in all_files]
    (STAGE_DIR / "SHA256SUMS").write_text("\n".join(sums_lines) + "\n", encoding="utf-8")

    # Build deterministic zip archive
    with zipfile.ZipFile(OUT_ZIP, "x") as zf:
        for p in sorted(STAGE_DIR.rglob("*")):
            if p.is_file():
                info = zipfile.ZipInfo(p.relative_to(STAGE_DIR).as_posix())
                info.external_attr = 0o100644 << 16
                zf.writestr(info, p.read_bytes(), compress_type=zipfile.ZIP_DEFLATED)

    zhash = sha256_file(OUT_ZIP)
    zsize = OUT_ZIP.stat().st_size
    print(f"Built {OUT_ZIP} ({zsize} bytes, {len(sums_lines)} files, SHA-256={zhash})")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="replay-") as stage:
        assemble(Path(stage))
