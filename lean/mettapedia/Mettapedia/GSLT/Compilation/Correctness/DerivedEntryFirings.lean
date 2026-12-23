module

public import Mettapedia.GSLT.Compilation.Correctness.OpenEventDerivations
public import Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.Arrows

/-!
# Images of Observe and Ask in the collection entries

The two nonempty fields of the indicated source match select single
occurrences. Keep the two-level collection representative when B expands.
The origin computation sees its contributions, while the actual rule
sees exactly two groups. Thus matching the parent never has to guess a
partition of the flattened result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open EngineCoded.Schematic.Uniform.Conversion (Claim rules dataOf)
open Mettapedia.GSLT.LanguageDef.ModuleSource (normalizeSyntax)
open AuthoredStages AuthoredStages.Derived
open Control.OperatorTemplates (term)
open CollectionSelections (Pool Split)
open Descent (constant expansion identification OccurrenceMap forward reverse)
open Arrows (entryLanguage bareExpand)

def owner : CollType → String
  | .hashBag => "BagEntry"
  | .hashSet => "SetEntry"
  | .vec => "VectorEntry"

def addressed (k : CollType) :=
  LanguageDef.ModuleSource.ContextualApplications.language
    (normalizeSyntax (CoreReduction.unwrapLanguage (entryLanguage (owner k))))

theorem read (k : CollType) : (addressed k).toOption.isSome := by
  cases k <;> decide +kernel

def written (k : CollType) := (addressed k).toOption.get (read k)

/-- The only additional sort annotations of the direct installation
are the premise variables of Body. Keep the written rules in order. -/
def language (k : CollType) :=
  {written k with «rewrites» := (written k).rewrites.modify 6 fun r =>
    {r with typeContext := [("S",.base "T"),("U",.base "T")]}}

inductive View where
  | original
  | expand
  | identify
  deriving DecidableEq

def View.images (k : CollType) : View → Control.OperatorTemplates.Action
  | .original => []
  | .expand => bareExpand k
  | .identify => Descent.identify

def View.origins (k : CollType) : View → OccurrenceMap
  | .original => ⟨{0,1},id,id⟩
  | .expand => expansion k
  | .identify => identification k

def orders : CollType → List Bool
  | .vec => [false]
  | _ => [false,true]

structure Row (k : CollType) where
  view : View
  swap : Bool
  available : swap ∈ orders k

namespace Row

variable {k : CollType} (r : Row k)

def source : Row k := {r with view := .original}
def change (v : View) : Row k := {r with view := v}
def image := term (r.view.images k)
def a := r.image (constant "A")
def b := r.image (constant "B")
def subject := Pattern.collection k [r.a,r.b] none
def x := if r.swap then r.b else r.a
def y := if r.swap then r.a else r.b
def bindings : Bindings := [("y",r.y),("x",r.x)]
def expose := Pattern.apply "Expose" [r.subject]
def result := Pattern.apply "View" [r.x,r.y]
def observe := Witness.rule 1 r.bindings []
def give := Witness.rule 3 [("x",r.subject)] []
def request := Pattern.apply "Return" [r.subject]
def call := Pattern.apply "Call" [r.subject]
def input : Bindings := [("t",r.subject)]
def final : Bindings := [("x",r.x),("y",r.y),("t",r.subject)]
def premise := Witness.premiseStep r.give r.subject r.bindings r.final
def ask := Witness.rule 4 r.input [r.premise]
def origins : List Pool :=
  ((if r.swap then reverse else forward).map (r.view.origins k).descend).map Split.picked

end Row

def done := constant "Done"

theorem equivariant {k : CollType} (r : Row k) :
    r.image r.source.call = r.call ∧ r.image done = done ∧
    r.image r.source.request = r.request ∧ r.image r.source.subject = r.subject ∧
    r.image r.source.expose = r.expose ∧ r.image r.source.result = r.result := by
  obtain ⟨v,b,h⟩ := r
  cases v <;> cases b <;> cases k <;> exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

/-- All five source choices and their actual images. No premise is
summarized by a Boolean test on the pool of members. -/
theorem accepted {k : CollType} (r : Row k) :
    checkStep .empty (language k) r.expose r.observe = some r.result ∧
    checkStep .empty (language k) r.request r.give = some r.subject ∧
    checkStep .empty (language k) r.call r.ask = some done := by
  obtain ⟨v,b,h⟩ := r
  cases k <;> cases b <;> cases v <;> decide +kernel +revert

theorem programs {k : CollType} (r : Row k) (A : Stage)
    (env : A.provider = .empty) (selected : A.definition = language k) :
    Structural.Event.program A (root r.expose r.observe r.result) ∧
    Structural.Event.program A (root r.request r.give r.subject) ∧
    Structural.Event.program A (root r.call r.ask done) := by
  obtain ⟨see,give,ask⟩ := accepted r
  rw [← env,← selected] at see give ask
  exact ⟨root_program ((checkStep_eq_some_iff _ _ _).mp see),
    root_program ((checkStep_eq_some_iff _ _ _).mp give),
    root_program ((checkStep_eq_some_iff _ _ _).mp ask)⟩

#print axioms accepted
#print axioms programs

end Mettapedia.GSLT.Compilation.Correctness.ReceivingOrigins.EntryFirings
