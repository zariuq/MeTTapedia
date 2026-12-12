module

public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadFootprintLicence
public import Mettapedia.Languages.MeTTa.PeTTa.Bridges.PureCallExtraction

import all Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaHeadFootprintLicence
import all Mettapedia.Languages.MeTTa.PeTTa.Bridges.PureCallExtraction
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
# A real prepared result across resolved PeTTa imports

Pure-call preparation is the existing certified scalar/call compiler.
Reuse keeps its artifact, not a second compilation. Its interpretation
as a *completed* call is preserved if all reachable declaration views
agree after resolving aliases and module instances. The separate
bounded-outcome licence has a different premise: a runner proved exact
at the original fuel, not just an established completed result.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.Languages.MeTTa.PeTTa.Bridges.PureCallExtraction (Certified completed_iff)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst)
open Eval (ProgramClosed codeWithin)
open ModuleReferences (Reference)
open HeadSealing (projection)
open PeTTaExecution (programAt)

variable {Instance : Type*}

/-- This is the ordered contribution *after* obtaining each module body.
It does not turn effectful module initializers into declaration union. -/
def resolve (path : List (Reference Instance)) (contents : Instance → Option (List Atom)) :
    Option (List (List Atom)) :=
  path.mapM (fun ref => ref.read contents)

def headReads (path : List (Reference Instance)) (contents : Instance → Option (List Atom))
    (head : String) : Option (List (List Atom)) :=
  path.mapM (fun ref => (ref.read contents).map (projection head))

theorem headReads_resolved (path : List (Reference Instance)) (contents : Instance → Option (List Atom))
    (head : String) :
    headReads path contents head = (resolve path contents).map (List.map (projection head)) := by
  induction path with
  | nil => rfl
  | cons first later ih =>
    cases r : first.read contents with
    | none => simp [headReads, resolve, List.mapM_cons, r]
    | some atoms =>
      have tail : List.mapM (fun ref : Reference Instance => (ref.read contents).map (projection head)) later =
          (List.mapM (fun ref : Reference Instance => ref.read contents) later).map (List.map (projection head)) := ih
      simp only [headReads, resolve, List.mapM_cons, r, Option.map_some, tail]
      cases List.mapM (fun ref : Reference Instance => ref.read contents) later <;> rfl

theorem flatten_projection (head : String) (blocks : List (List Atom)) :
    projection head blocks.flatten = (blocks.map (projection head)).flatten := by
  induction blocks with
  | nil => rfl
  | cons first later ih =>
    change (first ++ later.flatten).filter (HeadSealing.concerns head) =
      first.filter (HeadSealing.concerns head) ++ (later.map (projection head)).flatten
    rw [List.filter_append, ← ih]
    rfl

theorem agree_of_resolved_reads (allow : String → Bool)
    {first second : List (Reference Instance)}
    {old live : Instance → Option (List Atom)} {entry current : List (List Atom)}
    (firstResult : resolve first old = some entry) (secondResult : resolve second live = some current)
    (agrees : ∀ head, allow head = true → headReads first old head = headReads second live head) :
    Eval.ProgramAgreementOn allow (programAt entry.flatten) (programAt current.flatten) := by
  apply PeTTaHeadFootprintLicence.agreement_of_projections
  intro head used
  have same := agrees head used
  rw [headReads_resolved, headReads_resolved, firstResult, secondResult] at same
  rw [flatten_projection, flatten_projection, Option.some.inj same]

/-- The retained artifact can be served without invoking the compiler.
The source equivalence still quantifies over every starting data state. -/
def reuse {allow : String → Bool}
    {first second : List (Reference Instance)}
    {old live : Instance → Option (List Atom)} {entry current : List (List Atom)}
    {caller : Subst} {source : Atom}
    (compiled : Certified (programAt entry.flatten) caller source)
    (closed : ProgramClosed allow (programAt entry.flatten))
    (within : codeWithin allow source = true)
    (firstResult : resolve first old = some entry) (secondResult : resolve second live = some current)
    (agrees : ∀ head, allow head = true → headReads first old head = headReads second live head) :
    Certified (programAt current.flatten) caller source :=
  compiled.transport closed (agree_of_resolved_reads allow firstResult secondResult agrees) within

theorem reuse_completed_at_live_imports {allow : String → Bool}
    {first second : List (Reference Instance)}
    {old live : Instance → Option (List Atom)} {entry current : List (List Atom)}
    {caller : Subst} {source : Atom}
    (compiled : Certified (programAt entry.flatten) caller source)
    (closed : ProgramClosed allow (programAt entry.flatten))
    (within : codeWithin allow source = true)
    (firstResult : resolve first old = some entry) (secondResult : resolve second live = some current)
    (agrees : ∀ head, allow head = true → headReads first old head = headReads second live head)
    (state after : Effects.State) (answers input output : List Atom) :
    (∃ fuel, Eval.run (programAt current.flatten) fuel {state, control := .evaluate caller source} =
      .complete after answers input output) ↔
      after = state ∧ answers = [compiled.value] ∧ input = [] ∧ output = [] :=
  completed_iff (reuse compiled closed within firstResult secondResult agrees) state after answers input output

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaPreparedImports

end
