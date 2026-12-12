"""Exchange all constructor nodes of the recorded HOL binder certificate through CeTTa."""
import argparse
from collections import Counter
import json
from pathlib import Path
import subprocess

from hol_sequent_identity import read_sexpr


def natural(raw):
    if not isinstance(raw, str) or not raw.isascii() or not raw.isdigit():
        raise ValueError(f"invalid address or atom {raw!r}")
    return int(raw)


def receive(output):
    rows = {}
    roots = []
    joins = Counter()
    for line in output.splitlines():
        match read_sexpr(line):
            case ["got", slot, [tag, *operands]]:
                i = natural(slot)
                fields = [natural(s) for s in operands]
                if (tag, len(fields)) not in {("pair", 2), ("atom", 1)} or i in rows:
                    raise ValueError("ambiguous constructor slot or incorrect arity")
                rows[i] = fields
            case ["root", entry]:
                roots.append(natural(entry))
            case ["linked", i, left, right]:
                joins[(natural(i), natural(left), natural(right))] += 1
            case _:
                raise ValueError("unexpected CeTTa answer")
    if len(roots) != 1 or roots[0] not in rows or set(rows) != set(range(len(rows))):
        raise ValueError("missing root or noncontiguous constructor addresses")
    pairs = Counter((i, *ops) for i, ops in rows.items() if len(ops) == 2)
    if pairs != joins or any(max(l, r) >= i for i, l, r in pairs):
        raise ValueError("pair did not resolve to two earlier rows in the Space")
    return {"entry": roots[0], "rows": [rows[i] for i in range(len(rows))]}


def exchange(cetta, script, submitted):
    facts = []
    for i, row in reversed(list(enumerate(submitted["rows"]))):
        tag = "atom" if len(row) == 1 else "pair"
        facts.append(f"(hol-row {i} ({tag} {' '.join(map(str, row))}))")
    facts.append(f"(hol-entry {submitted['entry']})")
    facts += [
        "!(match &self (hol-row $i $ctor) (got $i $ctor))",
        "!(match &self (hol-entry $i) (root $i))",
        "!(match &self (hol-row $i (pair $l $r))"
        " (match &self (hol-row $l $ll) (match &self (hol-row $r $rr) (linked $i $l $r))))",
    ]
    script.write_text("\n".join(facts) + "\n")
    proc = subprocess.run([cetta, "--lang", "petta", script], capture_output=True, check=True, text=True)
    return receive(proc.stdout)


def main():
    here = Path(__file__).resolve().parent
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--nodes", type=Path, default=here / "HOLLightBinderPublication.nodes.jsonl", help="stock HOL Light proof event JSONL")
    parser.add_argument("--roots", type=Path, default=here / "HOLLightBinderPublication.roots.jsonl", help="stock BINDER_PUBLICATION root JSONL")
    parser.add_argument("--cetta", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    project = here.parents[2] / "lean/mettapedia"
    directory = args.output.resolve()
    directory.mkdir(exist_ok=True, parents=True)
    carrier = directory / "payload-source.json"
    returned = directory / "payload-return.json"
    subprocess.run(["lake", "build", "Mettapedia.Logic.TierZero.Adequacy.HOLBindingCompilation"],
                   cwd=project, check=True)
    lean = ["lake", "env", "lean", "--run", here / "BinderPublicationExport.lean",
            args.nodes.resolve(), args.roots.resolve()]
    subprocess.run([*lean, "export-space", carrier], cwd=project, check=True)
    source = json.loads(carrier.read_text())
    graph = exchange(args.cetta.resolve(), directory / "shared-payload.metta", source)
    returned.write_text(json.dumps(graph))
    subprocess.run([*lean, "receive-space", returned], cwd=project, check=True)
    # A missing child has zero successful joins even if another row has the same value.
    damaged = dict(source, rows=[*source["rows"], [len(source["rows"]) + 1, 0]])
    try:
        exchange(args.cetta.resolve(), directory / "missing-child.metta", damaged)
    except ValueError as exc:
        if "pair did not resolve" not in str(exc):
            raise
    else:
        raise ValueError("dangling child passed live Space reception")
    sizes = []
    for row in graph["rows"]:
        sizes.append(1 if len(row) == 1 else 1 + sizes[row[0]] + sizes[row[1]])
    print(f"{len(sizes)} shared constructor nodes, {sizes[graph['entry']]} occurrences in the unfolded packet")


if __name__ == "__main__":
    main()
