"""Write the rules of a negsel.py certificate as Relay data: (= (NAME) ((Rule LEFT RIGHT) ...)).

  python3 -I -B model_to_metta.py CERT.json --name NAME
"""
import argparse, json, sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent.parent))
sys.path.insert(0, str(Path(__file__).resolve().parent))
from regular import parse_term
from to_metta import term


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("certificate", type=Path)
    ap.add_argument("--name", required=True)
    a = ap.parse_args()
    d = json.loads(a.certificate.read_text())
    rules = " ".join(f"(Rule {term(parse_term(l))} {term(parse_term(r))})" for l, r in d["rule list"])
    print(f"(= ({a.name}) ({rules}))")


if __name__ == "__main__":
    main()
