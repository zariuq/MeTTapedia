module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameTransfer
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Signatures, typed visits and a permission obstruction

Check the exterior template and both phase templates on the installed
extension. Replay the three actual typed visits at the opened policy.
The source program at the same address would fail with the original
declarations alone.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Editorial

open Ordered
open ModuleGrammar
open AuthoredCompilation (Declaration)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Selector)
open OperatorTemplates.Typing (signature)

def tests (d : Declaration) :=
  [signature d.language d.language Panel.templates,
    signature d.language d.language (Split.images .front),
    signature d.language d.language (Split.images .back),
    Split.recorded Batch.source d Split.original,
    Split.recorded Batch.target d Split.first,
    Split.recorded Batch.target d Split.last]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem tested : tests entry = [true,true,true,true,true,true] := by
  apply Option.some.inj
  rw [← Option.map_some (f := tests),← found]
  kernel_reflexivity

theorem declarations :
    signature entry.language entry.language Panel.templates ∧
    signature entry.language entry.language (Split.images .front) ∧
    signature entry.language entry.language (Split.images .back) ∧
    Split.recorded Batch.source entry Split.original ∧
    Split.recorded Batch.target entry Split.first ∧
    Split.recorded Batch.target entry Split.last := by
  have yes := tested
  simp only [tests,List.cons.injEq,and_true] at yes
  exact yes

theorem requires_argument {A : Stage} {e : Event} {c : String} {xs : List Pattern}
    {i : ℕ} {p : List Selector} (step : Event.program A e)
    (position : e.place = .argument i :: p) (site : e.before = .apply c xs) :
    (A.places.argument () c xs i).isSome := by
  have h := ((Event.check_iff ..).mp step).2.1
  rw [position,site] at h
  generalize e.after = result, e.focus = picked at h
  cases h with
  | argument active _ _ => exact Option.isSome_iff_exists.mpr ⟨_,active⟩

def restricted : Stage :=
  {Split.earlier with places := FrameSet.declared Split.entry.language}

theorem refused : ¬Event.program restricted job.val := by
  intro step
  have wait := requires_argument (c := "Seal") (i := 0)
    (xs := [wrap Editors.source Split.original.start]) (p := [.port 0]) step rfl rfl
  have closed := (List.cons.inj (List.cons.inj original_permissions).2).1
  change (restricted.places.argument () "Seal" [Batch.a] 0).isSome = false at closed
  change (restricted.places.argument () "Seal" [Batch.a] 0).isSome = true at wait
  rw [closed] at wait
  contradiction

end Editorial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
