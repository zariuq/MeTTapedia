module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports
public import Mettapedia.Tools.KernelReflexivity

import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports
import all Mettapedia.Tools.KernelReflexivity
import all Batteries.Data.List.Basic
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.String.Pattern.Pred
import all Init.Data.String.ToSlice
import all Init.Data.String.Subslice
import all Init.Data.String.FindPos
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic
import all Init.Data.ByteArray.Lex
import all Init.Data.Array.Lex.Basic
import all Init.Data.UInt.Basic
import all Init.Data.String.Compare
import all Init.Data.String.OrderInstances
import all Init.Data.Repr
import all Init.Control.Except
@[expose] public section

/-!
# A prepared call that reads imported code

A distinct edit changes the imported space without changing the compiled
call's reachable heads. Renaming its helper breaks the same check.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.PureCallExtraction (Certified prepare)
open ModuleReferences (Reference)
open PeTTaExecution (programAt)

def call (name : String) : Atom := .expression [.symbol name]
def equation (head : String) (value : Atom) : Atom := .expression [.symbol "=", call head, value]

def localCode : List Atom := [equation "predict" (call "evidence")]
def library : List Atom := [equation "evidence" (.symbol "warm")]
def grown : List Atom := library ++ [equation "unrelated" (.symbol "elsewhere")]

def first : Bool → Option (List Atom)
  | false => some localCode
  | true => some library

def later : Bool → Option (List Atom)
  | false => some localCode
  | true => some grown

def path : List (Reference Bool) := [.named false, .named true]
def changedAlias : List (Reference Bool) :=
  [.named false, (Reference.named true).rename (Equiv.swap "evidence" "other")]
def allow (head : String) : Bool := head == "predict" || head == "evidence" || head == "let"

theorem first_resolves : resolve path first = some [localCode, library] := by
  simp [resolve, path, first, List.mapM_cons]

theorem later_resolves : resolve path later = some [localCode, grown] := by
  simp [resolve, path, later, List.mapM_cons]

theorem relevant_reads_agree (head : String) (reachable : allow head = true) :
    headReads path first head = headReads path later head := by
  have supported : head = "predict" ∨ head = "evidence" ∨ head = "let" := by
    simpa [allow, Bool.or_eq_true, or_assoc] using reachable
  rcases supported with rfl | rfl | rfl <;> decide +kernel

theorem changed_alias_changes_read :
    headReads path first "evidence" ≠ headReads changedAlias later "evidence" := by
  decide +kernel

theorem names_closed : Eval.ProgramClosed allow (programAt [localCode, library].flatten) := by
  constructor
  · rfl
  · intro clause present _
    have known : (programAt [localCode, library].flatten).equations =
        [⟨"predict", [], call "evidence"⟩, ⟨"evidence", [], .symbol "warm"⟩] := by
      kernel_reflexivity
    rw [known] at present
    rcases List.mem_cons.mp present with rfl | second
    · rfl
    · obtain rfl := List.mem_singleton.mp second
      rfl

theorem compiled : (prepare 12 (programAt [localCode, library].flatten) [] (call "predict")).isSome := by
  decide +kernel

def artifact : Certified (programAt [localCode, library].flatten) [] (call "predict") :=
  (prepare 12 (programAt [localCode, library].flatten) [] (call "predict")).get compiled

theorem original_value : artifact.value = .symbol "warm" := by
  decide +kernel

theorem reused_artifact_returns_in_live_program (data : Effects.State) :
    ∃ fuel, Eval.run (programAt [localCode, grown].flatten) fuel
      {state := data, control := .evaluate [] (call "predict")} =
        .complete data [.symbol "warm"] [] [] :=
  (reuse_completed_at_live_imports artifact names_closed rfl first_resolves later_resolves
    relevant_reads_agree data data _ _ _).mpr ⟨rfl, congrArg List.singleton original_value.symm, rfl, rfl⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports.Controls

end
