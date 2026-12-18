"""Compare the existing evaluator on two source programs, not two runtimes."""
import argparse
import os
from pathlib import Path
import statistics
import subprocess

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("binary", type=Path)
parser.add_argument("--samples", type=int, default=3)
args = parser.parse_args()
binary = args.binary.resolve()
source = Path(__file__).with_name("shadows.metta").read_text().split("!(count-pairs")[0]
print("profile k method user_instructions peak_rss_KiB")
for profile in ("native","eager"):
    for k in (3,5,6):
        for method in ("count-pairs","pruned","products","scan"):
            term = "!(" + method + " (" + " ".join(["fresh"]*k) + "))"
            result = f"[(Mass {2**k} {4**k})]"
            costs, peaks = [], []
            for _ in range(args.samples):
                run = subprocess.run(["perf","stat","-x;","-e","instructions:u","--",
                                      "/usr/bin/time","-f","rss=%M",str(binary),
                                      "--lang","tmetta","--profile",profile,
                                      "--expr",source+term], text=True, cwd=binary.parent,
                                     env=dict(os.environ,LC_ALL="C"),capture_output=True,
                                     timeout=45,check=True)
                if run.stdout.strip() != result:
                    raise ValueError((run.stdout,result,run.stderr))
                costs.append(int(next(line.split(";")[0] for line in run.stderr.splitlines()
                                      if ";instructions:u;" in line)))
                peaks.append(int(next(line[4:] for line in run.stderr.splitlines()
                                      if line.startswith("rss="))))
            print(profile,k,method,int(statistics.median(costs)),int(statistics.median(peaks)),
                  flush=True)
