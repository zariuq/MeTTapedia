module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameFaithful
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameSplit
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Two copies of a policy with an outer editor and a local binder

The source wraps an authored policy in Seal. The interpretation duplicates
its argument into the two fields of Pair. The original two phase programs
are used at each of those two positions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)
open Mettapedia.GSLT.Control

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace Panel

open Ordered.Split (earlier later)
open Prefixes Independent
open Editors (sourceGuide targetGuide displayed)
open Origin (Position Request)

def templates : OperatorTemplates.Action :=
  ⟨"Seal",1,.apply "Pair" [.bvar 0,.bvar 0],by decide⟩ :: Ordered.Split.images .direct

def translate := OperatorTemplates.term templates
theorem natural : SyntaxAction translate := .templates _

def options : Menu (A := earlier) (B := later) translate :=
  Declarations.book earlier later .rows translate natural Split.proposed

def enclosing : Context earlier := .arg "Seal" [] [] :: Editors.source

theorem approved : accepts enclosing Split.input.val :=
  Bool.and_eq_true_iff.mpr ⟨Editors.okay.1,rfl⟩

def job : Firing earlier := ⟨_,checked enclosing _ approved⟩

theorem subject : job.val.start = .apply "Seal" [displayed "Run" Ordered.Batch.b] :=
  congrArg (fun x => Pattern.apply "Seal" [x]) Editors.scope_test.1

def clientPort : Port earlier :=
  {Editors.under sourceGuide with binder := (Editors.under sourceGuide).bind Split.input.val.start}

def selected : Context earlier := [.arg "Seal" [] [],.scope clientPort]

set_option maxHeartbeats 2500000 in
theorem opened : Origin.source sourceGuide job.val = some selected := by
  apply (Origin.precise ..).mpr
  refine ⟨?_,?_,?_⟩
  · kernel_reflexivity
  · exact approved
  · kernel_reflexivity

theorem inside : Origin.inner job = Split.input := by
  apply Subtype.ext
  rfl

def lead : Position := [0,0,0]
def alternate : Position := [1,0,0]

theorem inherited : Origin.copies translate selected = [lead,alternate] := by
  decide +kernel

theorem holes :
    SyntaxAction.Occurrences.From translate (Origin.shape selected) (Origin.address selected) lead ∧
    SyntaxAction.Occurrences.From translate (Origin.shape selected) (Origin.address selected) alternate := by
  have two : lead ∈ Origin.copies translate selected ∧ alternate ∈ Origin.copies translate selected :=
    by rw [inherited];simp
  exact ⟨(Origin.seen natural ..).mp two.1,(Origin.seen natural ..).mp two.2⟩

def pair (x y : String) := Pattern.apply "Pair"
  [displayed x Ordered.Batch.sealedA,displayed y Ordered.Batch.sealedA]

set_option maxHeartbeats 2000000 in
theorem endpoints :
    translate job.val.start = pair "Start" "Start" ∧
    translate job.val.finish = pair "End" "End" := by
  constructor <;> kernel_reflexivity

def plans := Origin.candidates sourceGuide options job
def output := Origin.issue sourceGuide targetGuide (Origin.direct _) options job

def labels (k : Request) := (k.choice,k.order.map fun p => p.headD 9)

end Panel

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
