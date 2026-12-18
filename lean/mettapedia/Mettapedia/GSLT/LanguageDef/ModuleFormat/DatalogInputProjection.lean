module

public import Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompilerLaws

import all Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompilerLaws

@[expose] public section

/-! Selecting declared input heads from a retained occurrence view agrees
with the complete input reader, including malformed rows and first errors. -/

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler

open Mettapedia.Languages.Datalog
private abbrev HostAtom := Mettapedia.Languages.MeTTa.OSLFCore.Atom

def rowHead? : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Option String
  | .symbol head => some head
  | .expression (first :: _) => relationName? first
  | _ => none

def inputRelevant (separator : String) (program : Program) (row : Mettapedia.Languages.MeTTa.OSLFCore.Atom) : Bool :=
  match rowHead? row with
  | none => false
  | some head => (inputRelations program).any (fun name => String.intercalate separator name == head)

theorem captureRow_irrelevant (separator : String) (program : Program) (row : Mettapedia.Languages.MeTTa.OSLFCore.Atom)
    (irrelevant : inputRelevant separator program row = false) :
    captureRow separator program row = .ok [] := by
  cases row with
  | grounded _ => rfl
  | var _ => rfl
  | symbol head =>
    change (inputRelations program).any (fun name => String.intercalate separator name == head) = false at irrelevant
    simp [captureRow, irrelevant]
    rfl
  | expression children =>
    cases children with
    | nil => rfl
    | cons first rest =>
      cases decoded : relationName? first with
      | none => simp [captureRow, decoded]; rfl
      | some head =>
        simp only [inputRelevant, rowHead?, decoded] at irrelevant
        have absent : (inputRelations program).find?
            (fun name => String.intercalate separator name == head) = none := by
          apply List.find?_eq_none.mpr
          intro name member
          have noHead := List.any_eq_false.mp irrelevant name member
          simpa using noHead
        simp [captureRow, decoded, absent]
        rfl

theorem capture_declared_heads (separator : String) (program : Program) (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    capture separator program (rows.filter (inputRelevant separator program)) =
      capture separator program rows :=
  Mettapedia.Machines.SelectiveRowCapture.collect_filter (captureRow separator program)
    (inputRelevant separator program) (captureRow_irrelevant separator program) rows

theorem capture_index_candidates (separator : String) (program : Program)
    (possible : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Bool)
    (complete : ∀ row, inputRelevant separator program row = true → possible row = true)
    (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    capture separator program ((rows.filter possible).filter (inputRelevant separator program)) =
      capture separator program rows :=
  Mettapedia.Machines.SelectiveRowCapture.collect_candidates (captureRow separator program)
    possible (inputRelevant separator program) complete (captureRow_irrelevant separator program) rows

/-- A symbol index includes bare names and applications of every arity,
including malformed ones. It does not index a string as a symbol. -/
def hasSymbolHead : Mettapedia.Languages.MeTTa.OSLFCore.Atom → Bool
  | .symbol _ | .expression (.symbol _ :: _) => true
  | _ => false

def needsQuotedHeads (separator : String) (program : Program) : Bool :=
  (inputRelations program).any fun name => quotedRelation (String.intercalate separator name)

/-- A selection confined to symbol heads covers every possible input
exactly when no declared input requires a quoted spelling. -/
theorem symbol_heads_complete_iff (separator : String) (program : Program) :
    (∀ row, inputRelevant separator program row = true → hasSymbolHead row = true) ↔
      needsQuotedHeads separator program = false := by
  constructor
  · intro complete
    apply List.any_eq_false.mpr
    intro name member quoted
    have visible := complete (.expression [.grounded (.string (String.intercalate separator name))])
    have relevant : (inputRelations program).any
        (fun n => String.intercalate separator n == String.intercalate separator name) = true :=
      List.any_eq_true.mpr ⟨name, member, by simp⟩
    simp [inputRelevant, rowHead?, relationName?, quoted, relevant, hasSymbolHead] at visible
  · intro ordinary row relevant
    cases row with
    | symbol => rfl
    | grounded | var => cases relevant
    | expression items =>
      cases items with
      | nil => cases relevant
      | cons first rest =>
        cases first with
        | symbol => rfl
        | var | expression => cases relevant
        | grounded value =>
          cases value with
          | int | bool | custom => cases relevant
          | string text =>
            cases quoted : quotedRelation text with
            | false => simp [inputRelevant, rowHead?, relationName?, quoted] at relevant
            | true =>
              simp only [inputRelevant, rowHead?, relationName?, quoted, ↓reduceIte] at relevant
              obtain ⟨name, member, same⟩ := List.any_eq_true.mp relevant
              have unquoted := List.any_eq_false.mp ordinary name member
              exact (unquoted (by rwa [beq_iff_eq.mp same])).elim

/-- The retained view is scanned when a requested name can be absent
from the symbol index. Capture preserves duplicates and first errors. -/
theorem capture_with_quoted_heads (separator : String) (program : Program)
    (rows : List Mettapedia.Languages.MeTTa.OSLFCore.Atom) :
    let candidates := if needsQuotedHeads separator program then rows else rows.filter hasSymbolHead
    capture separator program (candidates.filter (inputRelevant separator program)) =
      capture separator program rows := by
  cases needed : needsQuotedHeads separator program with
  | true => exact capture_declared_heads separator program rows
  | false =>
    exact capture_index_candidates separator program hasSymbolHead
      ((symbol_heads_complete_iff separator program).mpr needed) rows

private def controlProgram : Program := ⟨[.declaration ⟨["Input"],[⟨"x",.symbol⟩]⟩,.input ["Input"]]⟩

example : inputRelevant ":" controlProgram (.symbol "Input") = true := by decide +kernel
example : inputRelevant ":" controlProgram (.expression [.symbol "Input"]) = true := by decide +kernel
example : inputRelevant ":" controlProgram (.expression [.symbol "Other",.var "open"]) = false := by decide +kernel
example : capture ":" controlProgram [.symbol "Input"] ≠ .ok [] := by decide +kernel
example : capture ":" controlProgram [.expression [.grounded (.string "Input")]] = .ok [] := by
  decide +kernel

private def truthProgram : Program := ⟨[.declaration ⟨["True"],[⟨"x",.symbol⟩]⟩,.input ["True"]]⟩

example : capture ":" truthProgram [.expression [.grounded (.string "True"), .grounded (.string "yes")]] =
    .ok [⟨["True"], [.symbol "yes"]⟩] := by decide +kernel
example : capture ":" truthProgram [.expression [.grounded (.bool true), .grounded (.string "yes")]] =
    .ok [] := by decide +kernel

end Mettapedia.GSLT.LanguageDef.ModuleFormat.DatalogRuntimeCompiler
