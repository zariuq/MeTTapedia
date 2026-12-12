#!/usr/bin/env python3
"""Check a generated PeTTa receipt against Lean's original streaming observers.

Run from the ordinary Lake environment with the receipt modules built, or
pass a retained module-to-artifact map with --import-map for isolated replay.
The producer's Lean source is streamed directly into the independent checker.
Pass --elaborator to use the same command as an in-source receipt instead.
"""

import argparse
import json
from pathlib import Path
import subprocess
from tempfile import TemporaryDirectory


PACKAGE = Path(__file__).resolve().parents[1] / "lean" / "mettapedia"

FIXTURE = '''
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
private def app (head : String) (data : List Atom) : Atom := .expression (.symbol head :: data)
private def seen (value : Atom) : Atom := app "seen" [value]
private def item (n : Int) : Atom := app "item" [.grounded (.int n)]
private def mark (n : Int) : Atom := seen (.grounded (.int n))
private def sizeInput : Atom := app "size-atom" [app "collapse" [app "match" [.symbol "&self", seen (.var "z"), .var "z"]]]
private def input : List Atom := [item 1, item 2]
private def program : Atom :=
  app "collapse" [app "match" [.symbol "&self", app "item" [.var "x"],
    app "let" [.var "ack", app "add-atom" [.symbol "&self", seen (.var "x")], sizeInput]]]
private def receiptRegistry : SpaceSemantics.Program := { equations := [], declarations := [] }
private def entry : Streaming.State := Streaming.enter {state := NamedSpaces.Store.new input []} program
'''


def check(lean, package=PACKAGE, import_map=None, *, use_elaborator=False):
    def streamed(label, source, module):
        source_name = package / "Mettapedia" / "Tools" / (label + ".lean")
        with TemporaryDirectory() as work:
            setup_args = []
            if import_map is not None:
                setup = Path(work) / "setup.json"
                setup.write_text(json.dumps({
                    "name": "Mettapedia.Tools." + label, "package": "Mettapedia",
                    "isModule": module, "importArts": import_map,
                    "dynlibs": [], "plugins": [], "options": {},
                }))
                setup_args = ["--setup", setup]
            run = subprocess.run([*lean, "--root", package, *setup_args, "--stdin", source_name],
                                 cwd=package, input=source, text=True, capture_output=True)
            if run.returncode:
                raise RuntimeError(f"{label} failed\n{run.stdout}{run.stderr}")
            return run.stdout

    if use_elaborator:
        meta_import = 'meta import Mettapedia.Tools.PeTTaSelfSpaceReceiptCommand\n'
        proof = 'derive_petta_self_space_receipt 61 from entry\n'
    else:
        meta_import = ''
        emitter = 'import Mettapedia.Tools.PeTTaSelfSpaceReceipt\n' + FIXTURE + '''
#eval match Mettapedia.Tools.PeTTaSelfSpaceReceipt.propose receiptRegistry entry 61 with
  | .error problem => throw (IO.userError problem)
  | .ok text => IO.println ("RECEIPT_BEGIN\\n" ++ text ++ "RECEIPT_END")
'''
        generated = streamed('SelfSpaceReceiptSmokeInput', emitter, False)
        if generated.count('RECEIPT_BEGIN') != 1 or generated.count('RECEIPT_END') != 1:
            raise RuntimeError(f"expected one delimited receipt proposal\n{generated[:1000]}")
        proof = generated.split('RECEIPT_BEGIN\n',1)[1].split('RECEIPT_END',1)[0]
    checker = 'module\n' + meta_import + '''import Mettapedia.Languages.MeTTa.PeTTa.StreamingCutReceipt
import all Mettapedia.Languages.MeTTa.PeTTa.Unifying
import all Mettapedia.Languages.MeTTa.PeTTa.Streaming
import all Init.Data.Repr
''' + FIXTURE + '''
open Mettapedia.Languages.MeTTa.PeTTa.StreamingOnTheStep
private def receiptView (world : Streaming.World) : List Atom := world.state.core
''' + proof + '''
private def cutValues (cut : List Atom × Option Unifying.Answer) : List Atom × Option Atom :=
  (cut.1, cut.2.map (fun answer => Unifying.resolve answer.bindings answer.value))
private def finalAnswer : Atom := .expression [.grounded (.int 1), .grounded (.int 2)]
private def expected : List (List Atom × Option Atom) :=
  [(input ++ [mark 1], none), (input ++ [mark 1, mark 2], none),
    (input ++ [mark 1, mark 2], some finalAnswer)]
private def Postcondition (last : Streaming.State) (word : List (List Atom × Option Unifying.Answer)) : Prop :=
  (last.agenda = [] ∧ receiptView last.world = input ++ [mark 1, mark 2] ∧ Streaming.values last = [finalAnswer]) ∧
    word.map cutValues = expected
private theorem finalReadout : Postcondition receiptFinal receiptWord0 := ⟨⟨rfl, rfl, rfl⟩, rfl⟩
private theorem checked : Postcondition (Streaming.advance receiptRegistry 61 entry)
    (cutWord receiptRegistry receiptView 61 entry) :=
  CutReceipt.certify (registry := receiptRegistry) (project := receiptView) (fuel := 61)
    receiptCertificate0 (show entry = receiptState0 from rfl) Postcondition finalReadout
example : (cutWord receiptRegistry receiptView 61 entry).map cutValues = expected := checked.2
example : let last := Streaming.advance receiptRegistry 61 entry
    last.agenda = [] ∧ last.world.state.core = input ++ [mark 1, mark 2] ∧ Streaming.values last = [finalAnswer] := checked.1
example : (cutWord receiptRegistry receiptView 61 entry).map cutValues ≠
    [(input ++ [mark 1, mark 2], none), (input ++ [mark 1], none),
      (input ++ [mark 1, mark 2], some finalAnswer)] := by
  have ordered := checked.2
  change (cutWord receiptRegistry receiptView 61 entry).map cutValues = expected at ordered
  rw [ordered]
  intro wrong
  have neq : (3 : Nat) = 4 := congrArg (fun word => (word.head?.map (fun cut => cut.1.length)).getD 0) wrong
  exact (by decide : (3 : Nat) ≠ 4) neq
'''
    streamed("SelfSpaceReceiptSmokeKernel", checker, True)
    print("Checked the original 61-fuel effectful size observation and refused a reordered cut word")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--import-map", type=Path)
    parser.add_argument("--elaborator", action="store_true")
    args = parser.parse_args()
    import_map = json.loads(args.import_map.read_text()) if args.import_map else None
    check(["lean"], import_map=import_map, use_elaborator=args.elaborator)


if __name__ == "__main__":
    main()
