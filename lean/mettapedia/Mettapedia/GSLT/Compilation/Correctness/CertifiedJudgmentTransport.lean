module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedJudgmentQueries
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferenceRoutes
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentsDecode
import all Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentOwnership
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A nonidentity image between installed query rules

The operation A is replaced by C. The source query valid becomes
accepted, the inference Both becomes Apply, and the receiving rewrite
calls Use at a new position. All eight selected proofs move. Adding
Extra changes the observation of all compatible proofs, retaining the
actual consumer binding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open AuthoredStages.Derived.Ordered
open Phase (framework batch provider stage)

def requestAt (i : Phase) (count : Nat) :=
  Native.Mark.query 0 i.head [i.value] [("x",i.value)] (List.replicate count ⟨[i.value],[]⟩)

def destination : Call := shift.image.plan.send call

def written {α : Type} (inspect : LanguageDef.Source → LanguageDef.Source → LanguageDef.Source → α) := do
  let src ← Phase.start.image
  let dst ← Phase.later.image
  let larger ← Phase.grown.image
  return inspect src.program dst.program larger.program

theorem written_eq {α : Type} (inspect : LanguageDef.Source → LanguageDef.Source → LanguageDef.Source → α) :
    written inspect = some (inspect (stage .start).definition
      (stage .later).definition (stage .grown).definition) := by
  rw [written,Phase.snapshot_eq,Phase.snapshot_eq,Phase.snapshot_eq]
  rfl

def compare (l k d : LanguageDef.Source) :=
  [transport .rows shift (framework .start) l (framework .later) k (batch .start) call,
   transport .rows .identity (framework .later) k (framework .grown) d (batch .later) destination,
   Native.accepts .native shift.image (provider .start) l (provider .grown) d call,
   Native.accepts .rows shift.image (provider .start) l (provider .grown) d call,
   Native.accepts .native {shift.image with relation := id} (provider .start) l (provider .later) k call,
   Native.accepts .native shift.image (provider .start) l .empty k call,
   Native.accepts .native {shift.image with plan.site := id} (provider .start) l (provider .later) k call]

def reads (l k d : LanguageDef.Source) :=
  [Native.read .rows (provider .start) l call,
   Native.read .rows (provider .later) k destination,
   Native.read .rows (provider .grown) d destination]

section
set_option maxHeartbeats 0
set_option maxRecDepth 85000

theorem all_checks :
    compare (stage .start).definition (stage .later).definition (stage .grown).definition =
      [true,true,true,false,false,false,false] := by
  apply Option.some.inj
  rw [← written_eq]
  kernel_reflexivity

theorem readings :
    reads (stage .start).definition (stage .later).definition (stage .grown).definition =
      [some [requestAt .start 8],some [requestAt .later 8],some [requestAt .grown 18]] := by
  apply Option.some.inj
  rw [← written_eq]
  kernel_reflexivity

end

theorem transferred :
    Acts .rows shift (framework .start) (stage .start).definition
      (framework .later) (stage .later).definition (batch .start) call :=
  transport_iff.mp (List.cons.inj all_checks).1

theorem retained :
    Acts .rows .identity (framework .later) (stage .later).definition
      (framework .grown) (stage .grown).definition (batch .later) destination :=
  transport_iff.mp (List.cons.inj (List.cons.inj all_checks).2).1

theorem via_later :
    Acts .rows (shift.comp .identity) (framework .start) (stage .start).definition
      (framework .grown) (stage .grown).definition (batch .start) call := by
  rw [transferred.factor,Phase.carried]
  exact retained

theorem changed_observation :
    Native.Linked .native shift.image (provider .start) (stage .start).definition
      (provider .grown) (stage .grown).definition call ∧
    ¬ Native.Linked .rows shift.image (provider .start) (stage .start).definition
      (provider .grown) (stage .grown).definition call := by
  rw [← Native.accepts_iff,← Native.accepts_iff]
  obtain ⟨valid,rest⟩ := List.cons.inj (List.cons.inj (List.cons.inj all_checks).2).2
  exact ⟨valid,fun yes => Bool.false_ne_true ((List.cons.inj rest).1.symm.trans yes)⟩

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Example
