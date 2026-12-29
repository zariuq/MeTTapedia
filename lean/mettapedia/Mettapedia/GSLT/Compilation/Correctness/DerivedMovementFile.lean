module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementDistinction
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameLicensed
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# A private policy erased by its surrounding template

Use the same file, checked rule and two binders as the copying policy.
The new interpretation hides the entire argument of Seal. It pays for
one source instruction, emits no receiving command, and preserves a
receipt recording exactly where the empty image occurred.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Context

open Frames

/-- Even on a literal self-loop, equality of endpoints under the
identity interpretation gives no permission to erase a selected use. -/
theorem identity (guide : Stage.Guide A) (c : Command) :
    missing guide id c () = none := by
  cases c with
  | convert => rfl
  | fire e =>
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro k hit
    obtain ⟨ss,src,empty,_⟩ := (permission ..).mp hit
    have active := ((Origin.precise ..).mp src).2.1
    rw [Origin.identity active] at empty
    contradiction

end Context

namespace File

open Frames
open Prefixes Independent
open Mettapedia.GSLT.Control

def hide : OperatorTemplates.Action :=
  ⟨"Seal",1,.apply "Done" [],by decide⟩ :: Ordered.Split.images .direct

def term := OperatorTemplates.term hide
theorem natural : SyntaxAction term := .templates _

def options : Menu (A := Editorial.earlier) (B := Editorial.later) term :=
  Declarations.book Editorial.earlier Editorial.later .rows term natural Independent.Split.proposed

def program := Context.extend Editorial.guideA Editorial.guideB (Origin.direct _) options

def input : Ticket ⟨Editorial.earlier⟩ := ⟨.fire Editorial.job.val,Editorial.job.property⟩
def request := Path.single input.val input.property

def port : Frames.Port Editorial.earlier :=
  {Editors.under Editorial.guideA with
    binder := (Editors.under Editorial.guideA).bind Editorial.inputProof.val.start}

def enclosing : Frames.Context Editorial.earlier := [.arg "Seal" [] [],.scope port]

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem typed :
    OperatorTemplates.Typing.signature Editorial.entry.language Editorial.entry.language hide := by
  apply of_decide_eq_true
  kernel_reflexivity

set_option maxHeartbeats 2500000 in
theorem place : Origin.source Editorial.guideA Editorial.job.val = some enclosing := by
  apply (Origin.precise ..).mpr
  refine ⟨?_,?_,?_⟩
  · kernel_reflexivity
  · exact Editorial.allowed
  · kernel_reflexivity

theorem no_copy : Origin.copies term enclosing = [] := by kernel_reflexivity

theorem no_move (key : Origin.Request) :
    Origin.execute Editorial.guideA Editorial.guideB (Origin.direct _) options Editorial.job key = none :=
  Context.no_positive _ _ _ _ _ place no_copy key

def done := Pattern.apply "Done" []

theorem endpoints : term input.val.first = done ∧ term input.val.last = done := by
  constructor <;> kernel_reflexivity

def key : Origin.Request ⊕ Unit := .inr ()

theorem empty : program.replay [input] [key] = some [[]] := by
  have grant := (Context.permission Editorial.guideA term Editorial.job.val .erase).mpr
    ⟨_,place,no_copy,rfl⟩
  have same := endpoints.1.trans endpoints.2.symm
  have hit : ∃ b, program.read input key = some b ∧ b.steps = [] := by
    refine ⟨⟨[],(nil ..).mpr same,fun _ => rfl⟩,?_,rfl⟩
    change (Context.missing Editorial.guideA term (.fire Editorial.job.val) ()).bind _ = _
    rw [grant,Option.bind_some]
    erw [Quiet.image,dite_eq_left same]
    rfl
  obtain ⟨b,issued,wordAt⟩ := hit
  rw [Reader.replay,issued]
  simp [Reader.replay,wordAt]

theorem answer : program.result request [key] = some (Path.stay done) := by
  apply (Reader.returned ..).mpr
  exact ⟨endpoints.1.symm,endpoints.2.symm,[[]],empty,rfl⟩

theorem proper_request : ¬ Silent request.steps := by
  exact List.cons_ne_nil _ _

theorem no_fallback (k : Origin.Request) :
    program.result request [.inl k] = none := by
  apply (Reader.failed program input _).mpr
  change (Origin.execute Editorial.guideA Editorial.guideB (Origin.direct _) options
    Editorial.job k).map _ = _
  rw [no_move];rfl

end File

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
