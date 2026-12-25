"""Finite-model fallback on the 158 survey problems: Vampire's finite model building, the model checked by
fol.py against the problem with its includes. A finite model of the input helps a user; it closes no
extraction row.

  python3 -I -B survey_finite.py --manifest e-survey-frozen.json --vampire V --tptp TPTP OUT_DIR [--seconds 5]

Writes OUT_DIR/finite.ndjson (one line per problem) and the outputs; resumes.
"""
import argparse, hashlib, json, os, re, subprocess, sys, time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from fresh_check import finite_check


def main():
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--manifest", type=Path, required=True)
    ap.add_argument("--vampire", required=True)
    ap.add_argument("--tptp", type=Path, required=True)
    ap.add_argument("--seconds", type=int, default=5)
    ap.add_argument("--instructions", type=int, help="million instructions per run instead of --seconds, which is wall-clock time")
    ap.add_argument("--memory", type=int, default=3000)
    ap.add_argument("out", type=Path)
    a = ap.parse_args()
    a.out.mkdir(parents=True, exist_ok=True)
    rows = a.out / "finite.ndjson"
    done = {json.loads(l)["problem"] for l in rows.read_text().splitlines()} if rows.exists() else set()
    vsha = hashlib.sha256(Path(a.vampire).read_bytes()).hexdigest()
    with rows.open("a") as f:
        for p in json.loads(a.manifest.read_text())["tptp"]:
            if p["name"] in done:
                continue
            src = a.tptp / p["file"]
            limit = ["-t", "180", "-i", str(a.instructions)] if a.instructions else ["-t", str(a.seconds)]
            cmd = [a.vampire, "--mode", "vampire", "-sa", "fmb", *limit, "-m", str(a.memory),
                   "--include", str(a.tptp), str(src)]
            t = time.monotonic()
            run = subprocess.run(["systemd-run", "--user", "--scope", "-q", "-p", f"MemoryMax={a.memory + 512}M",
                                  "-p", "MemorySwapMax=0", "--", "timeout", "240", *cmd],
                                 capture_output=True, text=True, env={**os.environ, "TPTP": str(a.tptp)})
            out = a.out / f"{p['name']}.fmb.out"
            out.write_text(run.stdout)
            szs = re.search(r"SZS status (\w+)", run.stdout)
            row = {"problem": p["name"], "status": szs[1] if szs else None, "seconds": round(time.monotonic() - t, 2),
                   "command": ["vampire", *cmd[1:]], "vampire sha256": vsha,
                   "output sha256": hashlib.sha256(run.stdout.encode()).hexdigest()}
            if row["status"] == "Satisfiable":
                c = finite_check(src, out, a.tptp)
                row.update({**c, "result": {"checked": "finite model"}.get(c["result"], c["result"])})
            else:
                row["result"] = "no model"
            f.write(json.dumps(row) + "\n")
            f.flush()
            print(p["name"], row["status"], row["result"], flush=True)


if __name__ == "__main__":
    main()
