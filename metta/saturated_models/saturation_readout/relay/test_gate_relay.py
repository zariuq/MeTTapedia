"""Run the gate in Relay and check it against the fixture and the Python reader.

  python3 -I -B test_gate_relay.py --cetta CETTA --fixture clocked-gate-v1.json [--receipt OUT.txt]

Checked: the source digest; the 27 labels against the fixture's expected labels (Relay never sees them) and
against gate_reader.py's own evaluation; budgets; resumption; that every revised answer equals a fresh run;
the three forged results; and that renaming the rule variable changes no output.
"""
import argparse, json, re, subprocess, sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
import gate_reader as gr

FAILS = []


def expect(name, ok, detail=""):
    print("ok  " if ok else "FAIL", name, "" if ok else detail)
    if not ok:
        FAILS.append(name)


def relay(cetta, fixture, client):
    cmd = [cetta, "--quiet", "--lang", "relay", "--relay-input", "gate", str(fixture.resolve()), client]
    out = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True, timeout=300)
    if out.returncode or not out.stdout.strip() or "[(Error " in out.stdout:
        raise RuntimeError(f"{client}: exit {out.returncode}: {out.stderr[-500:]} {out.stdout[-500:]}")
    return out.stdout


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--cetta", required=True)
    ap.add_argument("--fixture", type=Path, required=True)
    ap.add_argument("--receipt", type=Path)
    a = ap.parse_args()
    out = relay(a.cetta, a.fixture, "gate.metta")
    renamed = relay(a.cetta, a.fixture, "gate_renamed.metta")
    if a.receipt:
        a.receipt.write_text(out)
    lines = [l for l in out.splitlines() if l.startswith("[")]
    expect("a line per question", len(lines) == 14, f"{len(lines)} lines")
    expect("the source digest", lines[0] == "[(Source True 868)]", lines[0])
    fixture = json.loads(a.fixture.read_text())
    outputs = {gr.nat(fixture["outputs"][0]): "zero", gr.nat(fixture["outputs"][1]): "one"}
    roots = [gr.encode(x, 0, None) for x in fixture["initial"]]
    labels = {}
    for line in lines[1:4]:
        m = re.match(r"\[\(Labels (\d+) \((.*)\)\)\]", line)
        labels[int(m[1])] = m[2].split()
    for inst in fixture["instances"]:
        t = inst["t"]
        mine = ["silent" if l.startswith("silent") else l for l in labels[t]]
        expect(f"reset {t}: the fixture's labels", mine == inst["expected"], f"{mine}")
        rules = gr.rules_for(fixture, t)
        py = []
        for r in roots:
            res = gr.run(rules, outputs, r, 100)
            py.append({"reached": lambda: res[1], "stuck": lambda: "silent-stuck", "cycle": lambda: "silent-cycle"}[res[0]]())
        expect(f"reset {t}: the Python reader, reasons included", py == labels[t], f"{py}")
    expect("budgets for B(2,6)", "((0 budget) (1 budget) (2 budget) (3 budget) (4 zero))" in lines[5], lines[5])
    expect("B(2,4) at reset 1", "(2 zero)" in lines[6], lines[6])
    expect("resumption", lines[7] == "[(Resumed zero)]", lines[7])
    fresh = {t: labels[t] for t in labels}
    for line, (src, dst) in zip(lines[8:11], [(2, 1), (1, 3), (3, 2)]):
        got = re.findall(r"\((?:Reused|Recomputed) ([a-z-]+)\)", line)
        expect(f"revision {src} -> {dst} equals a fresh run", got == fresh[dst], f"{got} vs {fresh[dst]}")
        expect(f"revision {src} -> {dst} reuses some and recomputes some",
               "Reused" in line and (src == dst or "Recomputed" in line))
    expect("forged: a result of another reset", "WrongSuccessor" in lines[11], lines[11])
    expect("forged: a changed label", "NotOutput one" in lines[12], lines[12])
    expect("forged: another root", "Rejected (Root" in lines[13], lines[13])
    expect("renaming the rule variable changes no output", renamed == out, "outputs differ")
    print("failures:", len(FAILS))
    sys.exit(1 if FAILS else 0)


if __name__ == "__main__":
    main()
