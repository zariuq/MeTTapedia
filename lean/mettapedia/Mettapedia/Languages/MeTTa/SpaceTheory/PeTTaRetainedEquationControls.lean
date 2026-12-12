module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationOnTheStep

/-! # An edit in the first equation body before later alternatives -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand.Controls
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.GSLT.IndexedOperational (ExecutionPath)
open SpaceSemantics (Equation)
open ProgramReplay (Snapshot)
open ProgramReplay.LiveRegistry (advance emitTrace nativeAdvance nativeAdvance_decode nativeAdvance_split)

def app (head : String) (args : List Atom) : Atom := .expression (.symbol head :: args)
def b := Atom.symbol "bound"
def changed := Atom.symbol "edited"
def quote_ (a : Atom) := app "quote" [a]
def operand (a : Atom) := app "add-atom" [.symbol "&self", app "record" [a]]
def selected : Equation := ⟨"selected", [.var "x"], app "guard" [operand (.var "x")]⟩
def replacement : Equation := ⟨"selected", [.var "new"], quote_ (app "replacement" [.var "new"])⟩
def guard : Equation := ⟨"guard", [.var "v"], .var "v"⟩
def formal := app ":" [.symbol "guard", app "->" [.symbol "Atom", .symbol "Atom"]]
def editThen (name : String) (a rest : Atom) := app "let" [.var "ignored", app name [.symbol "&self",a],rest]
def editor : Equation := ⟨"selected", [.var "arg"],
  editThen "remove-atom" selected.toAtom <|
  editThen "add-atom" replacement.toAtom <|
  editThen "add-atom" guard.toAtom <|
  editThen "add-atom" formal (quote_ changed)⟩
def source : Entry := ⟨[editor.toAtom, selected.toAtom, selected.toAtom], "selected", [b]⟩
def initialPacket : Snapshot :=
  { core := source.atoms, spaces := [], cells := [], frames := []
    control := .arguments [] (.function "selected") [] [b] 0
    input := [.symbol "not-read"]
    output := [.symbol "earlier"] }
def initial := initialPacket.decode
def afterEditAtoms := [editor.toAtom, replacement.toAtom, guard.toAtom, formal]

def atCut := advance 76 initial
def endRun := advance 110 initial

def stale : Option (List Atom × List Atom) :=
  match Eval.run (SpaceSemantics.index source.atoms) 64 atCut with
  | .complete reached observed _ _ => some (observed, reached.core)
  | _ => none

/-- This actual PeTTa editor removes both old occurrences, installs a
replacement and a new typed helper, and returns before either pending
body starts. It does not construct an artificial pending control. -/
theorem live_edit_preserves_old_suffix :
    (advance 1 initial).control = .sequence (source.word.map PeTTaStoredApplication.activate) [] ∧
    atCut.control = .sequence ((source.word.drop 1).map PeTTaStoredApplication.activate) [changed] ∧
    (source.word.drop 1).map PeTTaStoredApplication.Hit.id = [1,2] ∧
    atCut.state.core = afterEditAtoms ∧ selected.toAtom ∉ atCut.state.core ∧
    atCut.input = initial.input ∧ atCut.output = initial.output := by
  decide +kernel

/-- A new entry sees a different clause at the same old ordinal. The
equal old bodies deliberately cannot authenticate the original slot. -/
theorem fresh_selection_differs_at_same_position :
    let fresh : Entry := ⟨atCut.state.core, "selected", [.symbol "fresh"]⟩
    (source.word[1]?.map fun h => (h.id,h.equation.toAtom,h.bindings)) =
      some (1,selected.toAtom,[("x",b)]) ∧
    (source.word[2]?.map PeTTaStoredApplication.activate) =
      (source.word[1]?.map PeTTaStoredApplication.activate) ∧
    (fresh.word[1]?.map fun h => (h.id,h.equation.toAtom,h.bindings)) =
      some (1,replacement.toAtom,[("new",.symbol "fresh")]) ∧ fresh.word.length=2 := by
  decide +kernel

/-- The selected old bodies get the newly declared raw mode. Both
results preserve the selected binding, and the write-shaped argument
is returned without writing its record. -/
theorem declared_atom_keeps_both_old_bindings_without_effects :
    endRun.control = .returned [changed,operand b,operand b] ∧
    endRun.frames = [] ∧
    endRun.state.core = afterEditAtoms ∧
    (advance 77 initial).control = .evaluate [("x",b)] selected.body ∧
    (advance 78 initial).control =
      .arguments [("x",b)] (.function "guard") [operand (.var "x")] [] 0 ∧
    (advance 79 initial).control = .returned [operand b] := by
  decide +kernel

/-- A pinned initial table would not even recognize the helper as a
call. Its strict data construction performs both writes and returns
different answers; unchanged original bindings do not license it. -/
theorem stale_classification_enables_both_writes :
    stale = some ([changed,app "guard" [Effects.boolean true],app "guard" [Effects.boolean true]],
      afterEditAtoms ++ [app "record" [b], app "record" [b]]) := by
  decide +kernel

/-- A real editing prefix followed by an independently counted suffix
in the existing compiled Transform relation. The unused fuel is not
charged and the middle store is a legal stopping point. -/
theorem actual_split_firings :
    ∃ begin_ middle final,
      EvalOnTheStep.Shows initial begin_ ∧ EvalOnTheStep.Shows atCut middle ∧
      EvalOnTheStep.Shows endRun final ∧
      (∃ head : ExecutionPath (PeTTaLiveOnTheStep.theory Nat) begin_ middle, head.length = 76) ∧
      (∃ tail : ExecutionPath (PeTTaLiveOnTheStep.theory Nat) middle final, tail.length = 27) := by
  let cut := nativeAdvance 76 initialPacket
  obtain ⟨start, shown⟩ := PeTTaLiveOnTheStep.shows_snapshot initialPacket
  obtain ⟨middle, first, saved, lengths⟩ :=
    PeTTaLiveOnTheStep.realizes_snapshot_budget 76 initialPacket shown
  obtain ⟨final, resumed, readback, suffix⟩ :=
    PeTTaLiveOnTheStep.realizes_snapshot_budget 34 cut saved
  have reached : cut.decode = atCut := nativeAdvance_decode ..
  have finalState : (nativeAdvance 34 cut).decode = endRun := by
    change (nativeAdvance 34 (nativeAdvance 76 initialPacket)).decode = _
    rw [nativeAdvance_split, nativeAdvance_decode]
    rfl
  have prefixCount : (emitTrace 76 initialPacket).length = 76 := by decide +kernel
  have suffixCount : (emitTrace 34 cut).length = 27 := by decide +kernel
  exact ⟨start,middle,final,shown,reached ▸ saved,finalState ▸ readback,
    ⟨first,lengths.trans prefixCount⟩,⟨resumed,suffix.trans suffixCount⟩⟩

def twoArgs : Equation := ⟨"demand-boundary", [.var "first", .var "second"], .var "second"⟩
def secondIsRaw := app ":" [.symbol "demand-boundary",
  app "->" [.symbol "%Undefined%", .symbol "Atom", .symbol "%Undefined%"]]

def demandStart (held : Bool) : Snapshot :=
  { core := twoArgs.toAtom :: (if held then [secondIsRaw] else [])
    spaces := [], cells := [], frames := [], input := [], output := []
    control := .arguments [] (.function "demand-boundary")
      [app (if held then "remove-atom" else "add-atom") [.symbol "&self", secondIsRaw], operand b] [] 0 }

def atEntry (packet : Snapshot) : Option (List Atom × List Atom) :=
  match Eval.run (SpaceSemantics.index packet.core) 96 packet.decode with
  | .complete state answers _ _ => some (answers, state.core)
  | _ => none

/-- The first operand performs an actual declaration edit. The live
small-step policy then rereads the second argument's demand. This is
not the policy of a native typed call that has already selected its
operand worklist. On this isolated example the entry-indexed control
has the latter observation; it is not a general typed-call model. -/
theorem rereading_demand_between_operands_changes_effects :
    let granted := advance 96 (demandStart false).decode
    let revoked := advance 96 (demandStart true).decode
    granted.control = .returned [operand b] ∧
      granted.state.core = [twoArgs.toAtom,secondIsRaw] ∧
      revoked.control = .returned [Effects.boolean true] ∧
      revoked.state.core = [twoArgs.toAtom,app "record" [b]] ∧
      atEntry (demandStart false) = some ([Effects.boolean true],
        [twoArgs.toAtom,secondIsRaw,app "record" [b]]) ∧
      atEntry (demandStart true) = some ([operand b],[twoArgs.toAtom]) := by
  decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaRetainedEquationDemand.Controls
