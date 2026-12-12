#!/usr/bin/env python3
"""Verify the authored realization guards and their live CeTTa compiler-input rows."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

PROJECT = Path(__file__).resolve().parents[3]
PACKAGE = PROJECT / "lean/mettapedia"
MODULE = "Mettapedia.Languages.Megalodon.RealizationSource"
SOURCE = PROJECT / "metta/gslt/module/MegalodonKernel.module"


def run(argv, cwd):
    proc = subprocess.run(argv, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
    if proc.returncode:
        diagnostic = (proc.stdout + proc.stderr).decode(errors="replace")[-2400:]
        raise RuntimeError(f"{Path(argv[0]).name} exited {proc.returncode}\n{diagnostic}")
    return proc.stdout


def check(tree, binary):
    generated = tree / "native/megalodon_module/generated"
    source = SOURCE.read_bytes()
    wire = (generated / "MegalodonKernel.wire").read_bytes()
    digest = hashlib.sha256(source).hexdigest()
    header = f"; source-digest {digest}\n".encode()
    if not wire.startswith(header):
        raise ValueError("the tracked wire's module digest differs from the authored source")
    run(["lake", "build", MODULE], PACKAGE)
    with tempfile.TemporaryDirectory(prefix="mg-realization-source-") as directory:
        work = Path(directory)
        module = work / SOURCE.name
        module.write_bytes(source)
        lean = work / "LiveRows.lean"
        lean.write_text(f"""import {MODULE}
import Mettapedia.GSLT.LanguageDef.InferenceCettaWireFormat
namespace ActualInput
section
open Mettapedia.GSLT.LanguageDef.ModuleSource.Commands
set_option maxRecDepth 16384
#module_file {json.dumps(str(module))}
end
set_option maxRecDepth 16384 in
example : MegalodonKernel.module = {MODULE}.MegalodonKernel.module := rfl
end ActualInput

def main (args : List String) : IO Unit := do
  let dst := args.head!
  let file ← IO.FS.Handle.mk dst .write
  for r in {MODULE}.rows do
    file.putStrLn (Mettapedia.GSLT.LanguageDef.CettaWire.Term.render
      (Mettapedia.GSLT.LanguageDef.InferenceCettaWire.AuthoredRule.rewriteTerm r))
""", encoding="utf-8")
        rows_path = work / "authored.rows"
        run(["lake", "env", "lean", "--run", str(lean), str(rows_path)], PACKAGE)
        authored = rows_path.read_bytes().splitlines()

        # Use the same portable reader and dump procedure as the module's normal regeneration.
        dump = work / "dump.metta"
        dump.write_text(f'!(import! &self {json.dumps(str(tree / "tools/rulec/dump_wire.metta"))})\n'
                        f'!(wire:dump {json.dumps(str(module))} "Kernel")\n', encoding="utf-8")
        output = run([binary, "--lang", "he", dump], tree).splitlines()
        wire_rows = [line for line in output if line.startswith(b"(")]
        if header + b"\n".join(wire_rows) + b"\n" != wire:
            raise ValueError("fresh CeTTa output differs from the complete tracked wire")

        counts = re.fullmatch(rb"\(wire-end (\d+) (\d+) (\d+) (\d+)\)", wire_rows[-1])
        if not counts or wire_rows[0] != b'(wire-module "Kernel" "Kernel")':
            raise ValueError("invalid wire envelope")
        types, constructors, equations, rewrites = map(int, counts.groups())
        if len(wire_rows) != types + constructors + equations + rewrites + 2:
            raise ValueError("wire row counts differ from the packet")
        if authored != wire_rows[1 + types + constructors + equations:-1]:
            raise ValueError("ordered rewrite rows differ from the Lean-certified source AST")

        snapshot = work / "MegalodonKernel.wire"
        snapshot.write_bytes(wire)
        dag = work / "MegalodonKernel.dag"
        dag.write_bytes((generated / dag.name).read_bytes())
        emitted = work / "mgk_module.c"
        emitted.write_bytes((generated / emitted.name).read_bytes())
        validator = work / "rulec_validate"
        run(["cc", "-std=gnu11", "-O2", tree / "tools/rulec/rulec_validate.c", "-o", validator], tree)
        run([validator, snapshot, dag, emitted], tree)
    print(f"PASS {digest}: {types} types, {constructors} constructors, {equations} equations, "
          f"{rewrites} exact rewrite rows; fresh wire, DAG and emitted C validated")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cetta-tree", type=Path, required=True)
    parser.add_argument("--cetta", type=Path)
    args = parser.parse_args()
    tree = args.cetta_tree.resolve()
    check(tree, (args.cetta or tree / "cetta").resolve())
