"""Shared verdict-line and panic-guard verification for Lean->MM0 verification gates.

Every invocation of `arenaMM0`, `scripts/arena_mm0.lean`, or `scripts/arena_statements.lean`
must exit with a code matching an explicit line-anchored verdict prefix (`ACCEPT:`/`EMITTED:`/
`VERIFIED:` for 0, or `INDUCTIVES ADMITTED (other declarations not checked in this mode):`
exclusively for `--admit-inducts` exit 0, `REJECT:` for 1, `DECLINE:` for 2,
`PRODUCER-ERROR:` for 3). Moreover,
no subprocess invocation in any gate may surface a Lean runtime `INTERNAL PANIC` under exit
codes 0, 1, or 2 (preventing an OOM crash from mimicking a refutation).
"""

from pathlib import Path


def is_arena_verdict_cmd(cmd) -> bool:
    tokens = [str(c) for c in cmd]
    for tok in tokens:
        name = Path(tok).name
        if name == "arenaMM0" or name.startswith("arenaMM0-"):
            return True
        if name in ("arena_mm0.lean", "arena_statements.lean"):
            return True
    return False


def _decode(val) -> str:
    if val is None:
        return ""
    if isinstance(val, bytes):
        return val.decode("utf-8", errors="replace")
    return str(val)


def assert_arena_verdict(cmd, proc, label=None):
    """Fail loudly if a command crashed with INTERNAL PANIC or if an arenaMM0 /
    arena_statements exit code does not match its explicit verdict line."""
    combined = _decode(proc.stdout) + "\n" + _decode(proc.stderr)
    rc = proc.returncode
    ctx = label or " ".join(str(c) for c in cmd)
    if "INTERNAL PANIC" in combined and rc != 3:
        raise RuntimeError(
            f"Crash-as-verdict violation on {ctx}: INTERNAL PANIC with exit {rc} (must be 3)\n{combined}"
        )
    if not is_arena_verdict_cmd(cmd):
        return
    lines = combined.splitlines()
    tokens = [str(c) for c in cmd]
    is_admit_inducts = "--admit-inducts" in tokens
    if rc == 0:
        if is_admit_inducts:
            has_partial = any(
                ln.startswith("INDUCTIVES ADMITTED (other declarations not checked in this mode):")
                for ln in lines
            )
            has_accept = any(ln.startswith("ACCEPT:") for ln in lines)
            ok = has_partial and not has_accept
        else:
            ok = any(ln.startswith(("ACCEPT:", "EMITTED:", "VERIFIED:")) for ln in lines)
    elif rc == 1:
        ok = any(ln.startswith("REJECT:") for ln in lines)
    elif rc == 2:
        ok = any(ln.startswith("DECLINE:") for ln in lines)
    elif rc == 3:
        ok = any(ln.startswith("PRODUCER-ERROR:") for ln in lines)
    else:
        ok = False
    if not ok:
        raise RuntimeError(
            f"Exit code {rc} did not match any explicit verdict line on {ctx}:\n{combined}"
        )
