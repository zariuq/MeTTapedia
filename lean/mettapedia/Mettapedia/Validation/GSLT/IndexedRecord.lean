module

public import Mettapedia.Validation.GSLT.IndexedRecordEvidence
public import Mettapedia.GSLT.Compilation.Correctness.IndexedSourceRecursors
import Mettapedia.Data.List.ExceptMapM

/-!
# Comparing selected applications and the indexed declarations they contain

`rows` describes the selected program, including its traversal rules
and equations. `componentRows` projects just the rules of an unaugmented
declaration. It requires the complete direct presentation and a link
to the family, operation and rewrite segments of the selected program.
The selected application supplies the types of the projected rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.IndexedRecord

open Lean (Json toJson)
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.IndexedSource
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open ModuleSource.LbnfDecode (Decode)
open FamilyRecord (array tag)

open ModuleSource (ModuleData)
open IndexedOperations.Corpus (Backend identify identified)

def name : Backend → String
  | .append => "append"
  | .searchTree => "searchTree"
  | .vectorTree => "vectorTree"

def interval {α : Type} {part whole : List α} (s : Segment part whole) : Json :=
  array [toJson s.offset,toJson part.length]

def component {p : Program} {b : Backend} (c : Component p b) : Json :=
  array [.str (name b),.str b.core.moduleName,.str b.core.theoryName,
    interval c.families,interval c.operations,interval c.steps]

def components (p : Program) : List Json :=
  [Backend.append,.searchTree,.vectorTree].filterMap fun b => (link p b).map component

theorem component_iff (p : Program) (j : Json) :
    j ∈ components p ↔ ∃ (b : Backend) (c : Component p b), link p b = some c ∧ component c = j := by
  constructor
  · intro mem
    obtain ⟨b,_,seen⟩ := List.mem_filterMap.mp mem
    exact ⟨b,Option.map_eq_some_iff.mp seen⟩
  · rintro ⟨b,c,seen,rfl⟩
    exact List.mem_filterMap.mpr ⟨b,by cases b <;> simp,by simp [seen]⟩

def header (owner : String) (p : Program) : Decode Json := do
  let profiles ← (List.finRange p.entry.program.profiles.length).mapM (profile p)
  let (sites,checks) := ledger p
  return Json.mkObj [("owner",.str owner),("target",toJson (p.entry.owner.splitOn ".")),
    ("profiles",array profiles),("judgments",array []),("sites",array sites),
    ("checks",array checks),("levels",toJson p.entry.toSource.levels),
    ("applications",toJson p.forms.applications),("abstractions",toJson p.forms.abstractions),
    ("components",array (components p))]

def signature (owner : String) (p : Program) : Decode String :=
  (header owner p).map Json.compress

/-- Selection identifies the complete source, including the module and
theory names, family declarations and the bodies of all rules. -/
structure Attachment (plain : ModuleData) (p : Program) where
  backend : Backend
  bare : IndexedOperations.select plain = some ⟨backend.core,[]⟩
  segment : Component p backend

def attach (plain : ModuleData) (p : Program) : Decode (Attachment plain p) := do
  match read : IndexedOperations.select plain with
  | none => throw "expected a direct indexed declaration"
  | some ⟨core,_ :: _⟩ => throw s!"{core.moduleName} already supplies its operation interface"
  | some ⟨core,[]⟩ =>
    match recognized : identify core with
    | none => throw s!"unrecognized component {core.moduleName}"
    | some b =>
      let some c := link p b | throw s!"{core.moduleName} is absent from {p.entry.owner}"
      return ⟨b,by rw [read,identified recognized],c⟩

def componentRows (owner : String) (plain : ModuleData) (p : Program) : Decode (List String) := do
  let a ← attach plain p
  (List.finRange a.backend.inventory.length).mapM fun j =>
    instruction p .step (a.segment.ordinal j) owner

theorem component_origin {owner : String} {plain : ModuleData} {p : Program} {lines}
    (ok : componentRows owner plain p = .ok lines) :
    ∃ a : Attachment plain p,
      IndexedOperations.select plain = some ⟨a.backend.core,[]⟩ ∧
      IndexedOperations.Corpus.registered a.segment.source = some a.backend ∧
      lines.length = a.backend.core.rules.length ∧
      ∀ i : Fin a.backend.inventory.length,
        (p.rewrites.get (a.segment.ordinal i)).written =
          a.backend.core.rules.get (i.cast (Component.rows a.backend)) ∧
        ∃ line, lines[i.val]? = some line ∧
          instruction p .step (a.segment.ordinal i) owner = .ok line := by
  obtain ⟨a,_,emitted⟩ := Except.bind_eq_ok (step := attach plain p)
    (next := fun a => (List.finRange a.backend.inventory.length).mapM fun j =>
      instruction p .step (a.segment.ordinal j) owner) ok
  have pairs := Mettapedia.Data.List.mapM_success_forall₂ _ _ _ emitted
  obtain ⟨len,read⟩ := List.forall₂_iff_get.mp pairs
  have count : lines.length = a.backend.inventory.length := by simpa using len.symm
  refine ⟨a,a.bare,a.segment.licensed.2,count.trans (Component.rows _),fun i => ?_⟩
  have inside := i.isLt.trans_eq count.symm
  exact ⟨a.segment.written i,_,List.getElem?_eq_getElem inside,by simpa using read _ (by simp) inside⟩

#print axioms component_iff
#print axioms component_origin

end Mettapedia.Validation.GSLT.IndexedRecord
