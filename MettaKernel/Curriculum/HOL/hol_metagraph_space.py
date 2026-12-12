"""Exchange proof incidence through a live CeTTa Space.

The HOL reader owns the typed term/witness table and independently validates
the returned ports. The Space can change its search relation without acquiring
the authority to issue theorems.
"""
import json
from pathlib import Path
import subprocess
import sys
from hol_sequent_identity import read_sexpr


def exchange(cetta, directory):
    submitted = json.loads((directory / "metagraph-input.json").read_text())
    facts = []
    for row in reversed(submitted):
        slot = row["slot"]
        origin, event_id = row["origin"]
        ports = " ".join(f"({role} {index})" for role, index in row["ports"])
        facts.append(f'(hol-proof-node {slot} {json.dumps(row["world"])} '
                     f'{json.dumps(origin)} {event_id} ({ports}))')
    facts.append('!(match &self (hol-proof-node $i $w $name $id $ports) (row $i $w $name $id $ports))')
    program = directory / "metagraph-space.metta"
    program.write_text("\n".join(facts) + "\n")
    proc = subprocess.run([cetta, "--lang", "petta", program], check=True,
                          capture_output=True, text=True)
    returned = []
    for line in proc.stdout.splitlines():
        tag, slot, world, name, event_id, ports = read_sexpr(line)
        if tag != "row":
            raise ValueError("unexpected CeTTa incidence readout")
        returned.append(dict(slot=int(slot), world=world, origin=[name, int(event_id)],
                             ports=[[role, int(index)] for role, index in ports]))
    returned.sort(key=lambda row: row["slot"])
    (directory / "metagraph-output.json").write_text(json.dumps(returned))


if __name__ == "__main__":
    exchange(sys.argv[1], Path(sys.argv[2]))
