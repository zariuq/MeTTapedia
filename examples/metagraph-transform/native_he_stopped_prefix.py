"""Emit original CeTTa visitor stops for the HE prefix checker.

Use only the rank-labelled fixture of the isolated index-visits probe.
No identity is inferred for arbitrary equal terms. The probe observes the
candidate and emission callbacks and does not run returned guest bodies.
"""
import argparse
import json
from pathlib import Path
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("index_probe", type=Path)
    exe = parser.parse_args().index_probe.resolve(strict=True)
    records = []
    for layout, limit in [(".WEM", 1), (".WEM", 2), (".EMOW", 1), (".EMOW", 2),
                          (".MEEW", 2), ("OO.WME", 3), ("WOMEEOMW", 4), ("E..", 1)]:
        label = "stop-" + layout.replace(".", "d").lower() + "-" + str(limit)
        expected = [n for n, code in enumerate(layout) if code in "WOE"][:limit]
        run = subprocess.run([exe, "--lookup", label, layout, str(limit), "-1"],
                             capture_output=True, text=True, check=True, timeout=15)
        reports = [json.loads(line) for line in run.stdout.splitlines()]
        configs = {(x["wide"], x["indexed"]) for x in reports}
        if len(reports) != 4 or configs != {(a,b) for a in (True,False) for b in (True,False)}:
            raise ValueError(("missing or duplicate configuration", label))
        for x in reports:
            if x["id"] != label or not x["visitorStopped"] or len(x["offeredRanks"]) != limit:
                raise ValueError(("not the requested original stop",x))
            records.append({**x, "layout":layout, "canonical":x["offeredRanks"] == expected})
    print(json.dumps(records))


if __name__ == "__main__":
    main()

