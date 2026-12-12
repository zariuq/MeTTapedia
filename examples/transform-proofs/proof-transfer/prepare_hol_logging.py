"""Build the HOL4 proof-recording heap used to export curriculum articles."""

import argparse, os, subprocess
from pathlib import Path
from common import WORKSPACE, HOL


def build(directory):
    directory = directory.resolve()
    directory.mkdir(parents=True, exist_ok=True)
    tree = directory / "hol-logging"
    if (
        (tree / "bin/hol.state").exists()
        and (tree / "sigobj/Logging.uo").exists()
        and "--otknl" in (tree / "tools/lastbuildoptions").read_text()
    ):
        return tree
    tree.mkdir()  # A fresh build cannot overwrite a checkout.
    with subprocess.Popen(
        ["git", "-C", HOL, "archive", "HEAD"], stdout=subprocess.PIPE
    ) as archive:
        subprocess.run(["tar", "-x", "-C", tree], stdin=archive.stdout, check=True)
        if archive.wait():
            raise ValueError("HOL4 source archive failed")
    poly = Path(os.environ.get("POLYML_HOME", str(WORKSPACE / "CakeML/polyml-local")))
    env = {
        **os.environ,
        "PATH": os.pathsep.join(
            map(str, [WORKSPACE / "CakeML/hol-shims", poly / "bin", os.environ["PATH"]])
        ),
        "LD_LIBRARY_PATH": str(poly / "lib")
        + os.pathsep
        + os.environ.get("LD_LIBRARY_PATH", ""),
    }
    subprocess.run(
        [poly / "bin/poly", "--script", "tools/smart-configure.sml"],
        cwd=tree,
        env=env,
        check=True,
    )
    # Library distribution articles are optional targets alongside the proof-recording heap.
    # The transfer runner exports each requested original theorem from that heap.
    for p in (tree / "src").rglob("Holmakefile"):
        original = p.read_text()
        kept = [
            l
            for l in original.splitlines(True)
            if not (l.startswith("all:") and ("%.ot.art" in l or "hol4-base.art" in l))
        ]
        if "".join(kept) != original:
            p.write_text("".join(kept))
    core = (tree / "tools/sequences/core-theories").read_text().splitlines()
    i = core.index("src/boss")
    seq = tree / "tools/transfer-sequence"
    seq.write_text("#include sequences/kernel\n" + "\n".join(core[: i + 1]) + "\n")
    subprocess.run(
        [
            tree / "bin/build",
            "--otknl",
            "--selftest=0",
            "--seq=" + str(seq),
            "-j1",
            "--nograph",
        ],
        cwd=tree,
        env=env,
        check=True,
    )
    if (
        not (tree / "sigobj/Logging.uo").exists()
        or not (tree / "bin/hol.state").exists()
    ):
        raise ValueError("missing proof-recording heap")
    return tree


if __name__ == "__main__":
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("directory", type=Path)
    print(build(p.parse_args().directory))
