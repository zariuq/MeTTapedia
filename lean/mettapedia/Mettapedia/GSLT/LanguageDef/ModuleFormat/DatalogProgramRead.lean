module

public import Mettapedia.GSLT.LanguageDef.CettaAuthoredSyntaxWire
public import Mettapedia.GSLT.LanguageDef.CettaWireData
public import Mettapedia.GSLT.LanguageDef.ModuleFormat.SouffleDatalogFrontend
public import Mettapedia.Languages.Datalog.IRCodec
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL.CettaWireAtomRead
public import Mettapedia.Languages.MeTTa.PeTTa.SpaceSemantics

/-! Program admission shared by the snapshot provider and the private-call compiler. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

open Mettapedia.GSLT.LanguageDef
open Mettapedia.Languages.Datalog
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.MeTTaIL

def readProgram (source packet : String) : Except String Program := do
  let .ok [tree] := SpaceSemantics.readSource packet
    | .error "expected one whole-input syntax packet"
  SouffleDatalog.Frontend.read source tree

def programWire (program : Program) : String :=
  CettaWireData.render (InferenceCettaWire.encodePattern (IRCodec.program program))

def program? (wire : String) : Except String Program := do
  let .ok [host] := SpaceSemantics.readSource wire | .error "expected one program payload"
  let some term := CettaWireAtom.decode? host | .error "invalid program carrier"
  let some pattern := InferenceCettaWire.decodePattern term | .error "invalid program pattern"
  let some program := IRCodec.program? pattern | .error "invalid Datalog IR"
  pure program

/-- A selectable compiled image carries the same wire as the public reader.
Both writers check that the independent decoder recovers their program. -/
def checkedProgramWire (program : Program) : Except String String :=
  let wire := programWire program
  match program? wire with
  | .error why => .error why
  | .ok decoded =>
    if decoded = program then .ok wire else .error "Datalog program wire changed the program"

theorem checkedProgramWire_exact {program : Program} {wire : String}
    (checked : checkedProgramWire program = .ok wire) : program? wire = .ok program := by
  unfold checkedProgramWire at checked
  cases read : program? (programWire program) with
  | error why => simp [read] at checked
  | ok decoded =>
    by_cases same : decoded = program
    · have eq : programWire program = wire := by simpa [read, same] using checked
      simpa [eq, same] using read
    · simp [read, same] at checked

theorem checkedProgramWire_identifies {source image : Program} {wire : String}
    (selected : checkedProgramWire source = .ok wire)
    (installed : checkedProgramWire image = .ok wire) : source = image :=
  Except.ok.inj ((checkedProgramWire_exact selected).symm.trans (checkedProgramWire_exact installed))

theorem readProgram_source (source packet : String) (program : Program)
    (accepted : readProgram source packet = .ok program) :
    ∃ tree, SpaceSemantics.readSource packet = .ok [tree] ∧
      SouffleDatalog.Frontend.read source tree = .ok program := by
  unfold readProgram at accepted
  split at accepted
  next tree equation => exact ⟨tree, equation, accepted⟩
  next => cases accepted

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
