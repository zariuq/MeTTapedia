"""Round-trip Lean module names and their relative source or artifact paths."""

import json
from pathlib import Path
import re
import subprocess


_COMPONENT = re.compile(r"«([^»]*)»|([^.«»]+)")
_ORDINARY = re.compile(r"[A-Za-z_][A-Za-z0-9_']*")
_READER = Path(__file__).with_name("lean_import_graph.lean")


def module_package(name, default, roots):
    """Select the most specific package route for a Lean module."""
    namespace = max((key for key in roots if name == key or name.startswith(key + ".")),
                    key=len, default=None)
    return roots[namespace] if namespace is not None else default


def module_file(name, extension):
    """Split only the separators between components of a printed Lean name."""
    parts = []
    start = 0
    while True:
        match = _COMPONENT.match(name, start)
        if match is None:
            raise ValueError(f"invalid module name {name!r}")
        part = match[1] if match[1] is not None else match[2]
        if part in ("", ".", "..") or any(c in part for c in "/\\\0\n\r"):
            raise ValueError(f"invalid module name {name!r}")
        parts.append(part)
        end = match.end()
        if end == len(name):
            return Path(*parts[:-1], part + extension)
        if name[end] != ".":
            raise ValueError(f"invalid module name {name!r}")
        start = end + 1


def names_for_files(files, lean_bin, env):
    """Let the pinned Lean printer name paths containing nonordinary components."""
    names = []
    unusual = {}
    for i, file in enumerate(files):
        parts = file.with_suffix("").parts
        names.append(".".join(parts))
        if any(not _ORDINARY.fullmatch(part) for part in parts):
            unusual[i] = parts
    if unusual:
        output = subprocess.check_output([lean_bin, "--run", _READER, "--path-names"], env=env,
                                         text=True, input=json.dumps(list(unusual.values())))
        for i, printed in zip(unusual, json.loads(output), strict=True):
            names[i] = printed
    return names
