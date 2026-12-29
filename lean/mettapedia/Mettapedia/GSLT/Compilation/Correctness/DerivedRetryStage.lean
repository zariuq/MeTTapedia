module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedRetryReplay
public import Mettapedia.GSLT.Compilation.Correctness.DerivedBlockGrowth
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop
import all Init.Data.List.Basic
import all Init.Data.Repr

/-!
# The installed RetryProcess stage

The ordinary parser and formation checker share the replayed parse
certificate. The same installed declaration drives the source and
receiving programs. They can consult different providers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Retry

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open ModuleGrammar
open AuthoredCompilation (Declaration declarations selections)

def offers := selections [.source []]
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
  reading := .presentation
  select := fun _ => true
  places := ContextualReduction.compatible entry.language

theorem read (env : RelationEnv) :
    AuthoredCompilation.ReadingOf (stage env).choices env Notation.source files
      .nominal (stage env).result := (stage env).issued

def retry : Pattern := .apply "Retry" []
def chosen := Witness.rule 0 [] []

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem observed :
    checkStep .empty entry.language retry chosen = some retry := by
  kernel_reflexivity

def pulse : Firing (stage .empty) :=
  ⟨root retry chosen retry,root_program ((checkStep_eq_some_iff ..).mp observed)⟩

#print axioms installed
#print axioms selected
#print axioms read

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Retry
