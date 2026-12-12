"""Recover two actual proof terms from each source prover and check them on Transform."""

from pathlib import Path
import shutil
import tempfile

from check import choose, execute, rich_check, transform
from proof_source import HERE, PROJECT, frozen, read_sexpr, read_source
from dependent import Families


def import_term(wire, telescope):
    if isinstance(wire, str) and wire.isdecimal() and int(wire) < len(telescope):
        return telescope[-1 - int(wire)]
    match wire:
        case ("move", a, f, x, y, h, u):
            return ("transport-at", *(import_term(t, telescope) for t in (a, f, x, y, h, u)))
        case _:
            raise ValueError(f"unrecognized proof object {wire!r}")


def read_terms(stdout):
    found = {}
    for line in stdout.splitlines():
        if line.startswith("WIRE "):
            _, n, wire = line.split(maxsplit=2)
            if n in found:
                raise ValueError(f"duplicate source proof {n}")
            found[n] = frozen(read_sexpr(wire))
    if set(found) != {"once", "twice"}:
        raise ValueError("the source prover did not return both proof terms")
    return found


def run():
    env = read_source((HERE / "transport.tcalc").read_text())
    context = tuple(f for f in env.forms if f[0] == "given")
    workspace = PROJECT.parent
    cetta = Path(
        choose("cetta", workspace / "hyperon/cetta-megalodon-source-20261104/cetta")
    ).resolve()
    answers = []
    with tempfile.TemporaryDirectory() as d:
        work = Path(d)
        probes = HERE / "reflection"
        for path in probes.iterdir():
            if path.suffix in (".agda", ".v", ".lean"):
                shutil.copyfile(path, work / path.name)
        programs = [
            (
                "agda",
                [
                    choose("agda", workspace / "repos/agda-2.8.0.2/bin/agda"),
                    "--no-libraries",
                    "-i",
                    work,
                    "-v",
                    "transform.proof:1",
                    work / "ReadAgda.agda",
                ],
                work,
            ),
            ("lean", [choose("lean", "lean"), work / "ReadLean.lean"], PROJECT / "lean/mettapedia"),
            ("rocq", [choose("rocq", "rocq"), "c", work / "ReadRocq.v"], work),
        ]
        for lang, cmd, cwd in programs:
            terms = read_terms(execute(cmd, cwd))
            goals = tuple(
                ("prove", n, env.claims[n][0], import_term(t, tuple(env.params)))
                for n, t in terms.items()
            )
            src = Families.read(context + goals)
            facts = transform(src, cetta, work)
            rich_check(src.render(lang, facts), work, workspace, lang)
            answers.append(terms)
            print(f"{lang} → Transform: checked both extracted terms")
        if not all(item == answers[0] for item in answers):
            raise ValueError("the sources chose different proof operations")

        # Keep the actual proof and its goal; change just the intermediate index
        # claimed by its outer move. An unchecked erasure of the index would pass.
        outer = next(g for g in goals if g[1] == "twice")
        tag, a, f, x, y, h, u = outer[3]
        bad = ("prove", "changedIndex", outer[2], (tag, a, f, x, x, h, u))
        src = Families.read(context + (bad,))
        if any(t[0] == "proved" for t in transform(src, cetta, work)):
            raise ValueError("accepted a changed index on a checked source proof")
        print(
            "Source readback agreed on the carrier, family, endpoints and witnesses; changed index refused."
        )


if __name__ == "__main__":
    run()
