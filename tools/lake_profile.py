"""Run a MeTTapedia profile with its own cached Lake root configuration.

Examples: ``python3 tools/lake_profile.py ordinary build --no-build Mettapedia``,
``python3 tools/lake_profile.py tcalc build TCalcIntegration`` and
``python3 tools/lake_profile.py tcalc+conleche build TCalcConLecheIntegration``.
``python3 tools/lake_profile.py ordinary local-packages`` reads the declared
local package directories for planning without running Lake.

Lake 4.36 caches configuration by resolved filename, not by ``-K`` options.
Use a small, content-bound copy below .lake for each profile instead of a
symlink, which Lake resolves back to the ordinary lakefile. The manifest,
package checkouts and build products remain shared as before.
"""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile


PROJECT = Path(__file__).resolve().parents[1] / "lean" / "mettapedia"
COMMANDS = {"build", "env", "lean", "exe", "script", "local-packages"}


def atomic_config(path, body):
    if path.is_file() and not path.is_symlink() and path.read_bytes() == body:
        return
    with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
        temp = Path(handle.name)
        try:
            handle.write(body)
            handle.flush()
            temp.replace(path)
        finally:
            temp.unlink(missing_ok=True)


def profile_packages(project, profile):
    """Return the normalized profile and manifest overrides passed to Lake."""
    parts = profile.split("+")
    if any(not re.fullmatch(r"[a-z][a-z0-9_]*", part) for part in parts):
        raise ValueError(f"invalid profile {profile!r}")
    parts = sorted(set(parts))
    ordinary = profile == "ordinary"
    if "ordinary" in parts and not ordinary:
        raise ValueError("the ordinary profile cannot be combined with optional packages")
    packages = {}
    versions = set()
    for name in (() if ordinary else parts):
        path = project / f"{name}-packages.json"
        data = json.loads(path.read_bytes())
        versions.add(data["version"])
        for entry in data["packages"]:
            package = entry["name"]
            previous = packages.setdefault(package, entry)
            if entry != previous:
                raise ValueError(f"conflicting overrides for package {package!r}")
    if not ordinary and len(versions) != 1:
        raise ValueError("profile overrides use different Lake manifest versions")
    return parts, (None if ordinary else {"version": versions.pop(), "packages": list(packages.values())})


def local_packages(project, profile):
    """Read package directories without starting Lake or asserting module freshness."""
    parts, overrides = profile_packages(project, profile)
    manifest = json.loads((project / "lake-manifest.json").read_bytes())
    packages = {entry["name"]: entry for entry in manifest["packages"]}
    if len(packages) != len(manifest["packages"]):
        raise ValueError("duplicate package names in the Lake manifest")
    selected = {entry["name"]: entry for entry in overrides["packages"]} if overrides else {}
    packages.update(selected)
    result = []
    for name, entry in sorted(packages.items()):
        if entry["type"] != "path":
            continue
        directory = (project / entry["dir"]).resolve()
        result.append(dict(name=name, directory=str(directory), present=directory.is_dir(),
                           origin="override" if name in selected else "manifest"))
    return {"profile": "+".join(parts), "packages": result}


def profile_options(project, profile):
    parts, entries = profile_packages(project, profile)
    ordinary = entries is None
    overrides = b"" if ordinary else json.dumps(entries, sort_keys=True, separators=(",", ":")).encode() + b"\n"
    source = (project / "lakefile.lean").read_bytes()
    key = hashlib.sha256(b"\0".join([source, "+".join(parts).encode(), overrides])).hexdigest()
    folder = project / ".lake" / "profile-configs"
    folder.mkdir(parents=True, exist_ok=True)
    config = folder / f"lakefile.profile-{key}.lean"
    manifest = folder / f"lakefile.profile-{key}.packages.json"
    atomic_config(config, source)
    if ordinary:
        return ["-f", str(config)]
    atomic_config(manifest, overrides)
    return ["-f", str(config), *(f"-K{name}" for name in parts), f"--packages={manifest}"]


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--project", type=Path, default=PROJECT)
    parser.add_argument("profile", help="Profile names joined by +")
    parser.add_argument("command", choices=sorted(COMMANDS))
    parser.add_argument("arguments", nargs=argparse.REMAINDER)
    opts = parser.parse_args(argv)
    project = opts.project.resolve()
    # The arguments after `env` are the child command's arguments, not Lake's.
    if opts.command == "local-packages":
        if opts.arguments:
            parser.error("local-packages accepts no command arguments")
        try:
            print(json.dumps(local_packages(project, opts.profile), indent=2))
        except (OSError, ValueError, KeyError) as error:
            parser.error(str(error))
        return 0
    if opts.command != "env":
        flags = ("-K", "-f", "-d", "-U", "--file", "--dir", "--update", "--packages")
        lake_args = opts.arguments[:opts.arguments.index("--")] if "--" in opts.arguments else opts.arguments
        if any(arg.startswith(flags) for arg in lake_args):
            parser.error("set the Lake profile through the profile argument")
    try:
        profile = profile_options(project, opts.profile)
    except (OSError, ValueError, KeyError) as error:
        parser.error(str(error))
    return subprocess.call(["lake", *profile, opts.command, *opts.arguments], cwd=project)


if __name__ == "__main__":
    raise SystemExit(main())
