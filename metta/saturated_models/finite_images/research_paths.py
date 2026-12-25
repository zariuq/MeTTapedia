"""Where the searches find their data, and the two C programs, compiled when needed."""
import os
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
WORKSPACE = HERE.parents[3]
DATA = Path(os.environ.get("FINITE_IMAGES_DATA", WORKSPACE / "scratch/finite-images-20261222"))


def program(name):
    """`out/NAME`, compiled from `NAME.c` if it is missing or older than its source."""
    source, binary = HERE / f"{name}.c", HERE / "out" / name
    if not binary.exists() or binary.stat().st_mtime < source.stat().st_mtime:
        binary.parent.mkdir(exist_ok=True)
        part = binary.with_suffix(f".{os.getpid()}")
        subprocess.run([os.environ.get("CC", "cc"), "-std=c11", "-O2", "-o", str(part), str(source), "-lm"], check=True)
        part.replace(binary)
    return binary
