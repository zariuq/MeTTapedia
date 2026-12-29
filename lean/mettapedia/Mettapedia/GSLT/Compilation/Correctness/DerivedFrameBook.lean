module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameProjection
public import Mettapedia.GSLT.Compilation.Correctness.DerivedFrameTyped
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Slice
import all Init.Data.String.TakeDrop

/-!
# Checked agreement between typed and ordinary installations

The two entries are read separately. The comparison tests the selected
name, the owned application value, all installed declarations and the
relation signature. Equality of the rule labels alone would be weaker.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection.Side

open Mettapedia.OSLF.MeTTaIL Syntax
open ModuleGrammar ModuleGrammar.Proofs
open Mettapedia.GSLT.LanguageDef.ModuleSource
open AuthoredCompilation (Declaration declarations selections)
open Ordered.ConvertedJobs (old new picked client_eq server_eq)

def relation : Side → String
  | .client => "known"
  | .server => "recorded"

def entryName : Side → String
  | .client => "Client"
  | .server => "Server"

def provider : Side → Engine.RelationEnv
  | .client => Ordered.Native.Converted.client
  | .server => Ordered.Native.Converted.server

def full : Side → Declaration
  | .client => old.entry
  | .server => new.entry

variable (s : Side)

def offers := selections [.source [⟨s.relation,[.base "T"]⟩]]
def declared := (Reader.ordinary .nominal s.trees).bind fun e => (declarations s.offers e).head?

def agrees (a b : Declaration) : Bool :=
  a.source.name == b.source.name &&
  Owned.same a.source.value b.source.value &&
  decide (a.language = b.language) &&
  a.installation.receiver.relations == b.installation.receiver.relations

def comparison := s.declared.bind fun u => (picked s.entryName).map (agrees u)

set_option maxHeartbeats 0 in
set_option maxRecDepth 85000 in
theorem verified : s.comparison = some true := by
  cases s <;> kernel_reflexivity

theorem present : s.declared.isSome := by
  obtain ⟨_,h,_⟩ := Option.bind_eq_some_iff.mp s.verified
  exact Option.isSome_iff_exists.mpr ⟨_,h⟩

def entry := s.declared.get s.present
theorem found : s.declared = some s.entry := (Option.some_get _).symm

theorem full_entry : picked s.entryName = some s.full := by
  cases s
  · exact client_eq
  · exact server_eq

theorem read :
    Notation.reader.entry s.files .nominal s.parse = some s.entry.source ∧
    s.entry.submitted ∈ s.offers s.entry.source := by
  obtain ⟨e,yes,hit⟩ := Option.bind_eq_some_iff.mp s.found
  obtain ⟨same,submitted⟩ :=
    (AuthoredCompilation.declarations_iff s.offers e s.entry).mp (List.mem_of_head? hit)
  refine ⟨?_,submitted⟩
  rw [← Reader.interpret_ordinary,Reader.interpret,s.parsed,Option.bind_some,yes]
  exact congrArg some same.symm

def stage : Stage where
  provider := s.provider
  grammar := Notation.source
  files := s.files
  pick := .nominal
  parse := s.parse
  choices := Stage.signaturesOf s.offers
  entry := s.entry
  valid := by
    obtain ⟨fmt,parsed,installed⟩ := Notation.selected
    exact ⟨fmt,parsed,by rw [installed];exact s.read.1⟩
  chosen := List.mem_map_of_mem s.read.2
  reading := .equational
  select := fun _ => true
  places := ContextualReduction.compatible s.entry.language

theorem comparison_iff :
    s.stage.entry.source.name = s.full.source.name ∧
    s.stage.entry.source.value = s.full.source.value ∧
    s.stage.definition = s.full.language ∧
    s.stage.entry.installation.receiver.relations = s.full.installation.receiver.relations := by
  have ok := s.verified
  rw [comparison,s.found,s.full_entry,Option.bind_some,Option.map_some,Option.some.injEq] at ok
  simp only [agrees,Bool.and_eq_true,beq_iff_eq,Owned.same_iff,decide_eq_true_eq,and_assoc] at ok
  exact ok

theorem installed : Route.Installed s.stage s.provider s.full.language :=
  ⟨rfl,s.comparison_iff.2.2.1,rfl⟩

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Frames.Projection.Side
