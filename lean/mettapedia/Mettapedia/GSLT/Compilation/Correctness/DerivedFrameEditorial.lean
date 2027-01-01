module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFramePermissions
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# Checking the actual context permissions of SplitPanels

Both the earlier and later stages use the declarations to license
each step. With only the base file, the Box body is accessible, but
Seal and the two Pair positions are unavailable.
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

open ModuleGrammar
open AuthoredCompilation (Declaration declarations)
open Ordered
open Engine (RelationEnv)

def declared := (Reader.ordinary .nominal trees).bind fun e => (declarations Ordered.Split.offers e).head?

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : declared.isSome := by kernel_reflexivity

def entry := declared.get installed
theorem found : declared = some entry := (Option.some_get _).symm

theorem selected :
    Notation.reader.entry files .nominal parse = some entry.source ∧
    entry.submitted ∈ Ordered.Split.offers entry.source := by
  obtain ⟨e,read,hit⟩ := Option.bind_eq_some_iff.mp found
  obtain ⟨same,submitted⟩ :=
    (AuthoredCompilation.declarations_iff Ordered.Split.offers e entry).mp (List.mem_of_head? hit)
  refine ⟨?_,submitted⟩
  rw [← Reader.interpret_ordinary,Reader.interpret,parsed,Option.bind_some,read]
  exact congrArg some same.symm

def stage (env : RelationEnv) : Stage where
  provider := env
  grammar := Notation.source
  files := files
  pick := .nominal
  parse := parse
  choices := Stage.signaturesOf Ordered.Split.offers
  entry := entry
  valid := by
    obtain ⟨fmt,found,installed⟩ := Notation.selected
    exact ⟨fmt,found,by rw [installed];exact selected.1⟩
  chosen := List.mem_map_of_mem selected.2
  reading := .equational
  select := fun _ => true
  places := FrameSet.declared entry.language

def access (l : LanguageDef.Source) : List Bool :=
  let places := FrameSet.declared l
  let body := Pattern.lambda (some "editor") (.bvar 0)
  [ (places.port () "Box" [body] 0).isSome,
    (places.argument () "Seal" [Batch.a] 0).isSome,
    (places.argument () "Pair" [Batch.a,Batch.a] 0).isSome,
    (places.argument () "Pair" [Batch.a,Batch.a] 1).isSome,
    (places.argument () "Start" [Batch.a,Batch.a,Batch.a] 1).isSome ]

theorem original_permissions : access Ordered.Split.entry.language = [true,false,false,false,false] := by
  have rep (l k : LanguageDef.Source) (same : l.rewrites = k.rewrites) : access l = access k := by
    unfold access
    simp only [FrameSet.declared,same]
  rw [rep _ {LanguageDef.Source.empty "Split" with rewrites := Ordered.Split.OpenJob.book}
    Ordered.Split.OpenJob.rules]
  decide +kernel

set_option maxRecDepth 85000 in
set_option maxHeartbeats 0 in
theorem permissions : access entry.language = [true,true,true,true,false] := by
  apply Option.some.inj
  rw [← Option.map_some (f := fun d : Declaration => access d.language),← found]
  kernel_reflexivity

abbrev earlier := stage Batch.source
abbrev later := stage Batch.target

def guideA := FreeNames.fromProvider earlier (declared_equivariant _) [] Editors.support_first
def guideB := FreeNames.fromProvider later (declared_equivariant _) [] Editors.support_last

end Editorial

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames
