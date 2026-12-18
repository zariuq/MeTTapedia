"""Median of five fresh processes. Run from the example directory."""
import os
import statistics
import subprocess
import sys
from pricing import METHODS, verify

verify()
env = dict(os.environ, LC_ALL="C", PYTHONHASHSEED="0")
print("k method checksum peak_python_bytes instructions_init_and_edits init_ns edits_ns")
for k in (128,32768):
    expected = None
    for name in METHODS:
        cmd = [sys.executable,"-B","pricing.py","--method",name,"--k",str(k)]
        output = subprocess.check_output(cmd+["--memory"],text=True,env=env)
        digest, peak, _, _ = output.split()
        if expected is not None and digest != expected:
            raise RuntimeError("cross-engine disagreement")
        expected = digest
        results = []
        for _ in range(5):
            p = subprocess.run(["perf","stat","-x;","-e","instructions:u","--"]+cmd,
                               text=True,capture_output=True,check=True,env=env)
            check, _, init, edits = p.stdout.split()
            if check != digest:
                raise RuntimeError("unstable result")
            cost = next(row.split(";")[0] for row in p.stderr.splitlines()
                        if ";instructions:u;" in row)
            results.append((int(cost), int(init), int(edits)))
        print(k,name,digest,peak,*map(statistics.median,zip(*results)))
