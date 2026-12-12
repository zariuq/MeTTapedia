from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
CURRICULUM = HERE.parent / "curriculum"
sys.path.insert(0, str(CURRICULUM))
from inventory import declarations as declarations
from sources import HOL as HOL, WORKSPACE as WORKSPACE
from sources import COURSE as COURSE, LEAN_ROOT, run
from lean_finish import LeanChapter
import json, re


class Missing(Exception):
    def __init__(self, capability, detail):
        super().__init__(detail)
        self.capability = capability


def lean_export(path, names, work):
    src = LeanChapter(path)
    ns = src.namespace

    def orig(n):
        return "pinned_" + n.replace("#", "_") if "#" in n else n

    q = {((ns + ".") if ns else "") + orig(n): n for n in names}
    text = (
        "import Lean\n"
        + src.source
        + "\n"
        + (HERE / "Export.lean").read_text()
        + "\n#eval CurriculumTransfer.dump ["
        + ", ".join("``" + k for k in q)
        + "]\n"
    )
    p = work / "SourceBodies.lean"
    p.write_text(text)
    out = run(["lean", p], LEAN_ROOT)
    nodes = []
    entries = {}
    helpers = {}
    families = {}
    levels = {}
    for l in out.splitlines():
        if l.startswith("XFER "):
            tag, *data = json.loads(l[5:])
            if tag == "node":
                i, node = data
                if i != len(nodes):
                    raise ValueError("out-of-order exported expression")
                nodes.append(node)
            elif tag == "family":
                k, *decl = data
                families[k] = decl
            else:
                k, t, b, us = data
                levels[k] = us
                if tag == "helper":
                    helpers[k] = (t, b)
                elif tag == "entry":
                    entries[q[k]] = (t, b)
                else:
                    raise ValueError(tag)
    if set(entries) != set(names):
        raise ValueError("incomplete source export")
    return nodes, entries, helpers, families, levels


selection = None


def save_directory(name):
    if selection is None:
        return None
    target, root, path = selection
    if name != target:
        return None
    folder = (
        root / re.sub(r"[^A-Za-z0-9._-]+", "_", path) / re.sub(r"[^\w.-]+", "_", name)
    )
    folder.mkdir(parents=True, exist_ok=True)
    return folder


def timed_items(items, shared, path, source_name):
    """Include all receiver attempts for one original body, excluding shared chapter setup."""
    from time import perf_counter

    timing = shared.get("timings")
    if timing is None:
        yield from items
        return
    for item in items:
        name = source_name(item)
        start = perf_counter()
        try:
            yield item
        finally:
            if name:
                stats = timing.setdefault(path + "#" + name, {})
                stats["item_s"] = stats.get("item_s", 0.0) + perf_counter() - start
