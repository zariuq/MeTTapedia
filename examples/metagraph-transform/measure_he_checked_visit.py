"""Price the dormant, sampled and fully checked paths on one native read."""
import argparse
import csv
from pathlib import Path
import platform
import random
import re
import shutil
import subprocess
import sys
import tempfile

from build_he_checked_visit import ROUTE
from build_petta_application_observer import digest
from check_he_checked_visit import environment, require

WORKLOADS = (
    ("setup", 128, 0, "stable"),
    ("first", 128, 1, "stable"),
    ("warm", 128, 4000, "stable"),
    ("warm-large", 2048, 1000, "stable"),
    ("edit", 128, 4000, "edit"),
)
VARIANTS = {
    "stock": ("boundary-control", None),
    "compiled-out": ("boundary-out", None),
    "off": ("boundary-checked", None),
    "sampled:8": ("boundary-checked", "sampled:8"),
    "checked": ("boundary-checked", "checked"),
}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("build", type=Path)
    parser.add_argument("--trials", type=int, default=5)
    opts = parser.parse_args()
    require(opts.trials > 0, "positive trial count required")
    root = opts.build.resolve(strict=True)
    require(shutil.which("perf") is not None, "perf required")
    layout = ["setarch", platform.machine(), "-R"]
    probe = subprocess.run([*layout, "/usr/bin/true"], capture_output=True)
    layouts = [("fixed", layout), ("random", [])] if probe.returncode == 0 else [("random", [])]
    pins = dict((line.split("  ",1)[1],line.split("  ",1)[0])
                for line in (root / "inputs.sha256").read_text().splitlines())
    require(all(pins[binary] == digest(root / binary) for binary,_ in VARIANTS.values()),
            "unqualified native measurement inputs")
    pairs = list(VARIANTS)
    rand = random.Random(37)
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["workload","prefix","visits","schedule","layout","trial","variant","instructions"])
    with tempfile.TemporaryDirectory(dir=root, prefix="instruction-samples.") as tmp:
        stats = Path(tmp) / "stat"
        for name, pad, visits, schedule in WORKLOADS:
            args = [str(pad), str(visits), schedule]
            want = f"measure: {pad} {visits} {int(schedule == 'edit')}\n"
            for trial in range(opts.trials):
                rand.shuffle(pairs)
                for variant in pairs:
                    binary, mode = VARIANTS[variant]
                    env = environment()
                    if mode:
                        env["CETTA_CHECK"] = f"{ROUTE}={mode}"
                    for label, fixed in layouts:
                        p = subprocess.run([*fixed, "perf", "stat", "-x,", "-e", "instructions:u",
                                            "-o", stats, "--", root / binary, *args],
                                           env=env, capture_output=True, text=True, timeout=60)
                        require(p.returncode == 0 and not p.stderr and p.stdout == want,
                                (binary,name,p.returncode,p.stdout,p.stderr))
                        count = re.search(r"^(\d+),,instructions:u,",stats.read_text(),re.M)
                        require(count is not None, ("no retired instruction count",label,name,variant))
                        out.writerow([name,pad,visits,schedule,label,trial,variant,int(count[1])])
                        sys.stdout.flush()


if __name__ == "__main__":
    main()
