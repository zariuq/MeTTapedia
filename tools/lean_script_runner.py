"""Prepare a private compiled entry point for repeated calls to a Lean tool."""

from contextlib import nullcontext
import json
from pathlib import Path
import subprocess

from recheck_lean_snapshot import module_artifacts


def script_command(lean, source, directory=None, *, cwd=None, env=None, guard_source_copy=None,
                   lean_args=(), run_command=subprocess.run):
    source = Path(source).resolve()
    command = [lean, *lean_args]
    if directory is None:
        return [*command, "--run", str(source)]
    # Each script defines its own main. Import precisely one compiled script
    # into the driver without adding anything to the package's search path.
    module = source.stem
    directory = Path(directory).resolve()
    obj = directory / (module + ".olean")
    driver = directory / (module + "_driver.lean")
    setup = driver.with_suffix(".setup.json")
    compiled = run_command([*command, "--root", str(source.parent), "-o", str(obj), str(source)],
                           cwd=cwd, env=env, text=True, capture_output=True)
    if compiled.returncode:
        raise RuntimeError(f"compiling {source.name}: {(compiled.stderr or compiled.stdout).strip()}")
    data = f"import {module}\n".encode()
    with guard_source_copy(data) if guard_source_copy else nullcontext():
        driver.write_bytes(data)
    parts = module_artifacts(directory, Path(obj.name), lambda part: (directory / part).is_file())
    setup.write_text(json.dumps(dict(name=driver.stem, isModule=False, plugins=[], dynlibs=[], options={},
                                     importArts={module: parts})))
    return [*command, "--setup", str(setup), "--run", str(driver)]
