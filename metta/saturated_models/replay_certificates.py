"""Check ordered completion certificates with the MeTTa checker, without the program that made them.

    python3 replay_certificates.py --cetta CETTA [DIRECTORY]

DIRECTORY has files `*.occ.metta`; the default is `out/certificates`, filled by `certify_completions.py`.
Each file is read by `trs_model.metta` and `ordered_completion_cert.metta` in CeTTa and must be accepted.
"""
import argparse
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("directory", type=Path, nargs="?", default=HERE / "out" / "certificates")
    ap.add_argument("--cetta", required=True)
    a = ap.parse_args()
    files = sorted(a.directory.glob("*.occ.metta"))
    if not files:
        sys.exit(f"no certificates in {a.directory}; certify_completions.py makes them")
    checker = "\n".join((HERE / f).read_text() for f in ("trs_model.metta", "ordered_completion_cert.metta"))
    failed = 0
    with tempfile.TemporaryDirectory() as tmp:
        for f in files:
            program = Path(tmp) / "check.metta"
            program.write_text(checker + "\n" + f.read_text() + "\n")
            p = subprocess.run([a.cetta, "--quiet", "--lang", "petta", str(program)], capture_output=True, text=True, timeout=120)
            ok = p.returncode == 0 and p.stdout.strip().startswith("(AcceptedOrderedCompletionModel")
            failed += not ok
            print("ok  " if ok else "FAIL", f.name, (p.stdout.strip() or p.stderr.strip())[:100])
    print(f"{len(files)} certificates, {failed} refused")
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main()
