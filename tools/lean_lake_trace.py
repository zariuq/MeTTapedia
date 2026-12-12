"""Read the build inputs recorded for a specific Lean artifact."""
import json
from pathlib import Path
import re
import subprocess

def stamp(path):
    try:
        stat = path.stat()
    except FileNotFoundError:
        return None
    return (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)


OLEAN_OUTPUT = re.compile(r"^[0-9a-f]{16}\.olean$")


def successful_lake_batches(package, modules, facet, *, query=False):
    """Report successful target batches, splitting failed batches to retain fresh siblings."""
    action = ["-J", "query"] if query else ["build"]

    def probe(batch):
        output = subprocess.run(["lake", "--no-build", *action,
                                 *(f"+{name}:{facet}" for name in batch)],
                                cwd=package, text=True, capture_output=True)
        if output.returncode == 0:
            yield batch, output.stdout
        elif len(batch) > 1:
            midpoint = len(batch) // 2
            yield from probe(batch[:midpoint])
            yield from probe(batch[midpoint:])

    names = list(dict.fromkeys(modules))
    for offset in range(0, len(names), 64):
        yield from probe(names[offset:offset + 64])


def fresh_olean_paths(package, modules):
    """Identify the artifact Lake selects for each fresh module target."""
    names = list(dict.fromkeys(modules))
    if not names:
        return {}
    outputs = _lake_target_outputs(package, names, "olean")
    if outputs is not None:
        try:
            return {name: (package / json.loads(output)).resolve()
                    for name, output in zip(names, outputs, strict=True) if output is not None}
        except (ValueError, TypeError):
            pass
    fresh = {}
    for batch, paths in successful_lake_batches(package, names, "olean", query=True):
        for name, line in zip(batch, paths.splitlines(), strict=True):
            fresh[name] = (package / json.loads(line)).resolve()
    return fresh


def _lake_target_outputs(package, modules, facet):
    """Query individual targets in a single no-build Lake computation."""
    helper = Path(__file__).with_name("check_lake_dependencies.lean")
    try:
        prefix = subprocess.check_output(["lean", "--print-prefix"], cwd=package, text=True).strip()
        library = Path(prefix) / "lib/lean/libLake_shared.so"
        if not library.is_file():
            return None
        output = subprocess.run(["lean", f"--load-dynlib={library}", "--run", helper, facet], cwd=package,
                                input=json.dumps(modules), text=True, capture_output=True, check=True)
        packet = json.loads(output.stdout.splitlines()[-1])
        outputs = packet["outputs"]
        if (isinstance(outputs, list) and len(outputs) == len(modules)
                and all(value is None or isinstance(value, str) for value in outputs)
                and packet["complete"] is all(value is not None for value in outputs)):
            return outputs
    except (OSError, ValueError, IndexError, KeyError, TypeError, subprocess.SubprocessError):
        pass
    return None


def lake_dependency_statuses(package, modules):
    """Query fresh and stale inputs when Lake's shared library is available."""
    outputs = _lake_target_outputs(package, modules, "deps")
    if outputs is not None:
        return [value is not None for value in outputs]
    return None


def fresh_module_dependencies(package, modules):
    """Check Lake's actual build inputs for source replays, including native dependencies."""
    names = list(dict.fromkeys(modules))
    if not names:
        return set()
    statuses = lake_dependency_statuses(package, names)
    if statuses is not None:
        return {name for name, ready in zip(names, statuses, strict=True) if ready}
    return {name for batch, _ in successful_lake_batches(package, names, "deps") for name in batch}


def recorded_dependency_hash(trace_path, output_hash):
    """Return Lake's input hash for the specified public artifact."""
    trace = json.loads(trace_path.read_bytes())
    outputs = trace.get("outputs", {}).get("o", [])
    value = trace.get("depHash")
    if not outputs or outputs[0] != output_hash + ".olean" or not isinstance(value, str) or not value:
        raise ValueError(f"{trace_path.name}: no matching build inputs for this artifact")
    return value


def trace_inputs(items):
    for label, value in items:
        if isinstance(value, list):
            yield from trace_inputs(value)
        else:
            yield label, value


def read_input_trace(path, expected):
    trace_path = path.with_suffix(".trace")
    stamp_path = path.with_suffix(".olean.hash")
    try:
        if stamp(path) != expected:
            return "displaced", ()
        trace_identity = stamp(trace_path)
        stamp_identity = stamp(stamp_path)
        with trace_path.open() as stream:
            trace = json.load(stream)
        outputs = trace.get("outputs", {}).get("o", [])
        output_hash = stamp_path.read_text().strip()
        if not outputs or not OLEAN_OUTPUT.fullmatch(outputs[0]) or outputs[0] != output_hash + ".olean":
            return "unlinked_trace", ()
        has_inputs = isinstance(trace.get("inputs"), list)
        inputs = tuple(trace_inputs(trace["inputs"])) if has_inputs else ()
        if (stamp(path) != expected or stamp(trace_path) != trace_identity
                or stamp(stamp_path) != stamp_identity):
            return "displaced", ()
    except (OSError, ValueError, TypeError, AttributeError, KeyError):
        return "unavailable_trace", ()
    return ("matched_trace", inputs) if has_inputs else ("unrecorded_inputs", ())



def lake_inputs(path, expected):
    status, pairs = read_input_trace(path, expected)
    rows = []
    for label, digest in pairs:
        if not isinstance(label, str) or not isinstance(digest, str):
            return "unavailable_trace", []
        file_path = Path(label)
        match = re.fullmatch(r".+?:([A-Za-z][A-Za-z0-9_]*(?: \(meta\))?)", label)
        facet = match[1] if match and not file_path.is_absolute() else None
        row = {"label": label, "facet": facet, "digest": digest}
        if file_path.is_absolute():
            row["path"] = label
        rows.append(row)
    return status, rows
