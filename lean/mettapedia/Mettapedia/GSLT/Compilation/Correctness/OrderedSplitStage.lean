module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSplitReplay
public import Mettapedia.GSLT.Compilation.Correctness.OrderedSchedulePrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# The installed SplitRequests stage

The ordinary parser and formation checker share the replayed parse
certificate. The same installed declaration drives the source and
receiving programs. They can consult different providers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open Native (Image Layout Schedule)

open ModuleGrammar
open AuthoredCompilation (Declaration declarations selections)

def offers := selections [.source [⟨"marked",[.base "T"]⟩,⟨"approved",[.base "T"]⟩]]
def declared := (Reader.ordinary .nominal trees).bind fun e => (declarations offers e).head?

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem installed : declared.isSome := by kernel_reflexivity

def entry := declared.get installed
theorem installed_eq : declared = some entry := (Option.some_get _).symm

theorem selected :
    Notation.reader.entry files .nominal parse = some entry.source ∧
    entry.submitted ∈ offers entry.source := by
  obtain ⟨e,read,hit⟩ := Option.bind_eq_some_iff.mp installed_eq
  obtain ⟨same,submitted⟩ :=
    (AuthoredCompilation.declarations_iff offers e entry).mp (List.mem_of_head? hit)
  refine ⟨?_,submitted⟩
  rw [← Reader.interpret_ordinary,Reader.interpret,parsed,Option.bind_some,read]
  exact congrArg some same.symm

def stage (env : RelationEnv) : Stage where
  provider := env
  grammar := Notation.source
  files := files
  pick := .nominal
  parse := parse
  choices := Stage.signaturesOf offers
  entry := entry
  valid := by
    obtain ⟨fmt,found,installed⟩ := Notation.selected
    exact ⟨fmt,found,by rw [installed];exact selected.1⟩
  chosen := List.mem_map_of_mem selected.2
  reading := .equational
  select := fun _ => true
  places := ContextualReduction.compatible entry.language

theorem read (env : RelationEnv) :
    AuthoredCompilation.ReadingOf (stage env).choices env Notation.source files
      .nominal (stage env).result := (stage env).issued

#print axioms installed
#print axioms selected
#print axioms read

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Split
