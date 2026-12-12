"""Run a numbered lesson; check the actual emitted proof against its requested goal."""

from importlib import import_module
import os
from pathlib import Path
import sys
import tempfile

from sources import HERE, WORKSPACE, run

sys.path.insert(0, str(HERE.parent))
syntax = import_module("proof_source")


def parse(text):
    return syntax.frozen(syntax.read_sexpr(text))


CETTA = Path(os.environ.get("CETTA", WORKSPACE / "hyperon/cetta-megalodon-source-20261104/cetta"))


def source_forms(path):
    return parse(
        "(" + "\n".join(line.partition(";")[0] for line in path.read_text().splitlines()) + ")"
    )


def display(t):
    return "(" + " ".join(map(display, t)) + ")" if isinstance(t, tuple) else t


def has_outcome_atom(cmd, work, atom):
    """Select one direct member of the terminal outcome without materializing the store."""
    import subprocess

    needle = display(atom).encode()
    if not needle:
        raise ValueError("empty atom spelling")
    delimiters = b" \t\n\r()"
    compound = isinstance(atom, tuple)
    depth, previous = 0, None
    quoted = escaped = False

    def scan(data):
        nonlocal depth, previous, quoted, escaped
        if not data:
            return
        previous = data[-1]
        if not quoted and b'"' not in data:
            depth += data.count(b"(") - data.count(b")")
            return
        for c in data:
            if quoted and escaped:
                escaped = False
            elif quoted and c == 92:
                escaped = True
            elif c == 34:
                quoted = not quoted
            elif not quoted:
                depth += (c == 40) - (c == 41)

    at_start = True
    outcomes = 0
    in_outcome = found = finished = False
    carry = b""
    with (
        tempfile.TemporaryFile() as err,
        subprocess.Popen(
            list(map(str, cmd)), cwd=work, stdout=subprocess.PIPE, stderr=err
        ) as proc,
    ):
        for chunk in iter(lambda: proc.stdout.readline(1 << 20), b""):
            if at_start:
                in_outcome = chunk.startswith((b"(outcome ", b"(outcome)"))
                if in_outcome:
                    outcomes += 1
                    depth, previous = 1, None
                    quoted = escaped = False
                    chunk = chunk[len(b"(outcome") :]
                    carry = b""
                elif chunk.startswith(b"(explored "):
                    finished = b"(finished true)" in chunk
            at_start = chunk.endswith(b"\n")
            if not in_outcome or found:
                continue
            buf = carry + chunk
            # Retain a possible split spelling and one byte of lookahead for a symbol.
            end = len(buf) if at_start else max(0, len(buf) - len(needle))
            pos = 0
            while pos < end:
                i = buf.find(needle, pos)
                if i < 0 or i >= end:
                    scan(buf[pos:end])
                    pos = end
                    break
                scan(buf[pos:i])
                right = i + len(needle)
                if (
                    depth == 1
                    and not quoted
                    and (
                        compound
                        or (
                            previous is not None
                        and previous in delimiters
                            and right < len(buf)
                            and buf[right] in delimiters
                        )
                    )
                ):
                    found = True
                    break
                scan(buf[i : i + 1])
                pos = i + 1
            carry = b"" if found else buf[pos:]
        if proc.wait():
            err.seek(0)
            raise ValueError(
                "native replay failed: " + err.read(2000).decode(errors="replace")
            )
    if not finished or outcomes != 1:
        raise ValueError("expected one finished Transform outcome")
    return found


def native(forms, work, extra_rules=(), measure=False, *, select=None):
    def numbers(t):
        if isinstance(t, tuple):
            for x in t:
                yield from numbers(x)
        elif t.isdecimal():
            yield int(t)

    maximum = max((v for f in forms for v in numbers(f)), default=0)
    forms = [*forms, *(("decimal", str(i)) for i in range(1, maximum + 1))]
    # Imported lesson libraries may request the same program discipline.
    # Preserve it once, and refuse a conflicting interpretation.
    config = {}
    program = []
    for file in [HERE / "rules.tcalc", *extra_rules]:
        for atom in source_forms(file):
            if atom[0] in ("step", "store", "observe"):
                if atom[0] in config and config[atom[0]] != atom:
                    raise ValueError(f"conflicting declarations: {atom}")
                config[atom[0]] = atom
            else:
                program.append(atom)
    path = work / "lesson.tcalc"
    path.write_text(
        "\n".join(display(t) for t in [*config.values(), *program, *forms]) + "\n"
    )
    profile = "step=one;observe=run" if measure else "step=every;observe=outcomes"
    if select is not None:
        if measure:
            raise ValueError("select requires the terminal outcome")
        found = has_outcome_atom(
            [CETTA, "--lang", "tcalc", "--profile", profile, path], work, select
        )
        return ([select] if found else []), None
    lines = run([CETTA, "--lang", "tcalc", "--profile", profile, path], work).splitlines()
    if "(finished true)" not in lines[-1]:
        raise ValueError("lesson did not reach a fixed point")
    if measure:
        states = [x for x in lines if x.startswith("(state ")]
        final, steps = states[-1], len(states) - 1
    else:
        (final,) = [x for x in lines if x.startswith("(outcome ")]
        steps = None
    return parse(final)[1:], steps


def roots(facts):
    out = {}
    for f in facts:
        if f[0] != "proved":
            continue
        key = f[1]
        answer = (f[2], f[3])
        if key in out and out[key] != answer:
            raise ValueError(f"ambiguous proof root for {key}")
        out[key] = answer
    return out


def equality(work):
    from equality_backends import check_receivers

    authored = source_forms(HERE / "01-equality.tcalc")
    ctx = [v for v in authored if v[0] == "given" and v[1] in ("x", "y")]
    _, n, goal, proof = next(v for v in authored if v[0] == "prove" and v[3] == "refl")
    if proof != "refl":
        raise ValueError("unexpected first exercise")

    def check(method, target):
        f, steps = native([*ctx, ("prove", n, target, method)], work, measure=True)
        return roots(f), steps

    compact, native_steps = check(proof, goal)
    full, expanded_steps = check(("refl", goal[1]), goal)
    if compact != full or n not in compact:
        raise ValueError("the two spellings disagree")
    target, witness = compact[n]
    compare = ("=", goal[1], "y")
    refused, _ = check(proof, compare)
    if target != goal or n in refused:
        raise ValueError("incorrect equality root")
    print(
        f"01: {display(goal)}, {proof} / {display(witness)}: "
        f"{len(proof)}/{len(display(witness))} proof characters, {native_steps}/{expanded_steps} firings"
    )
    check_receivers(work, ctx, target, witness, compare)
    results, _ = native(authored, work)
    tr = roots(results)["through"]
    assert tr == (("=", "x", "z"), ("trans", "xy", "yz"))
    bad = [t for t in authored if t[:2] != ("prove", "through")]
    refused, _ = native([*bad, ("prove", "through", tr[0], ("trans", "yz", "xy"))], work)
    assert "through" not in roots(refused)
    from sources import LEAN_ROOT, run

    _, a, b = tr[1]
    lean = work / "Chain.lean"
    lean.write_text(f"example (x y z : Nat) ({a} : x=y) ({b} : y=z) : x=z := Eq.trans {a} {b}\n")
    run(["lean", lean], LEAN_ROOT)
    coq = work / "Chain.v"
    coq.write_text(
        f"Definition chain (x y z:nat) ({a}:x=y) ({b}:y=z) : x=z := eq_trans {a} {b}.\nFail Definition reversed (x y z:nat) ({a}:x=y) ({b}:y=z) : x=z := eq_trans {b} {a}."
    )
    run(["rocq", "c", coq], work)
    print("  Ordered transitivity: shared middle inferred, reversed parents refused.")
    symmetric, _ = native([*authored, ("allows", "symmetric-equality")], work)
    assert roots(symmetric)["backwards"] == (("=", "y", "x"), ("symm", "xy"))
    assert "backwards" not in roots(results)
    a = work / "Sym.lean"
    a.write_text("example (x y:Nat) (xy:x=y) : y=x := Eq.symm xy\n")
    run(["lean", a], LEAN_ROOT)
    a = work / "Sym.v"
    a.write_text(
        "Definition ret (x y:nat) (xy:x=y) : y=x := eq_sym xy.\nFail Definition bad (x y:nat) (xy:x=y) : x=y := eq_sym xy.\n"
    )
    run(["rocq", "c", a], work)
    from lean_equality import check as equality_chapter
    print("  Lean equality chapter:", ", ".join(equality_chapter(work)))
    print(
        "  Symmetry: needs the receiving equality law. Reflexivity and transitivity alone also hold of ≤."
    )


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as d:
        equality(Path(d))
