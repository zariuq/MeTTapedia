module

public import Mettapedia.GSLT.Compilation.Correctness.DependentSeparation

/-!
# Public admission of pure dependent data

A selected group is accepted when every declaration has a checked
formation. A missing proposal leaves the group unclassified. Source
selection and checking a proposed query are separate operations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentFormation

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.GSLT.LanguageDef
open ModuleSource.InductiveSyntax (Term)
open ModuleSource (ApplicationPolicy)
open Standard (Entry defaults qualifies program rules Evidence)

def depth {H : Type} {n : Nat} : Tm H n → Nat
  | .var _ | .head _ | .const _ => 1
  | .pi a b | .sigma a b => 1 + max (depth a) (depth b)
  | .app f x | .pair f x => 1 + max (depth f) (depth x)
  | .lam b => 1 + depth b
  | .fst p | .snd p | .refl p => 1 + depth p
  | .id a x y => 1 + max (depth a) (max (depth x) (depth y))

/-- The initial proposal uses the combined depths of the declaration
types. Search can be repeated at a larger allowance without changing
the judgments or the certificate checker. -/
def allowance (e : Entry) : Nat :=
  let work := (e.registration.profiles.map fun p => depth p.2.type).sum
  1 + 4 * work

structure Data where
  entry : Entry
  pureData : dataOnly entry
  fuel : Nat
  formed : qualifies entry fuel

inductive Review
  | unavailable
  | unresolved (e : Entry)
  | checked (d : Data)

def review (library : Library) (m : ModuleSource.Module) (policy : ApplicationPolicy)
    (budget : Entry → Nat := allowance) : Review :=
  match resolveEntry defaults library m policy with
  | none => .unavailable
  | some e =>
    if pureData : dataOnly e then
      if good : qualifies e (budget e) then .checked ⟨e,pureData,budget e,good⟩
      else .unresolved e
    else .unavailable

theorem reviewed (library : Library) (m : ModuleSource.Module) (policy : ApplicationPolicy)
    (budget : Entry → Nat) (d : Data) :
    review library m policy budget = .checked d ↔
      resolveEntry defaults library m policy = some d.entry ∧ d.fuel = budget d.entry := by
  obtain ⟨e,p,f,h⟩ := d
  unfold review
  dsimp only
  constructor
  · split
    · intro same; contradiction
    · split
      · split
        · intro same
          cases same
          exact ⟨by assumption,rfl⟩
        · intro same; contradiction
      · intro same; contradiction
  · rintro ⟨selected,rfl⟩
    rw [selected]
    simp [p,h]

def Data.ask (d : Data) (subject type : Term) (fuel : Nat := allowance d.entry) : Standard.Verdict :=
  Standard.ask d.entry fuel subject type

def Data.check (d : Data) (subject type : Term) (evidence : Evidence 0) : Bool :=
  Standard.check d.entry subject type evidence

/-- Only a proved result or a contradiction between rigid indices
gives a boolean. Unrecognized syntax and unfinished work stay distinct
in the underlying observation. -/
def Data.answer? (d : Data) (subject type : Term) (fuel : Nat := allowance d.entry) : Option Bool :=
  match d.ask subject type fuel with
  | .proved _ => some true
  | .unequalIndices => some false
  | .unknownSymbol | .unresolved => none

theorem Data.answer_sound (d : Data) (subject type : Term) (fuel : Nat) :
    (d.answer? subject type fuel = some true → Standard.Holds d.entry subject type) ∧
    (d.answer? subject type fuel = some false → ¬ Standard.Holds d.entry subject type) := by
  have law := Standard.ask_correct d.entry fuel subject type
  unfold answer? ask
  cases h : Standard.ask d.entry fuel subject type with
  | proved proof => exact ⟨fun _ => law.1 _ h,fun no => nomatch no⟩
  | unequalIndices => exact ⟨(fun no => nomatch no),fun _ => law.2 h⟩
  | _ => constructor <;> intros <;> contradiction

theorem Data.exact (d : Data) (subject type : Term) :
    (∃ cert, d.check subject type cert) ↔
      ∃ x a, d.entry.read subject = some x ∧ d.entry.read type = some a ∧
        FormationSensitive.Judgment (rules d.entry) .nil x a := by
  rw [show (∃ cert, d.check subject type cert) ↔ Standard.Holds d.entry subject type from
    Standard.check_iff _ _ _]
  unfold Standard.Holds
  exact exists_congr fun _ => exists_congr fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => formation _ _

theorem Data.sites (d : Data) (i : (program d.entry).Index) :
    ∃ u, (rules d.entry).isUniverse u ∧
      FormationSensitive.Typing (rules d.entry) .nil ((program d.entry).profile i).type (.head u) :=
  Standard.formed d.entry d.formed i

end Mettapedia.GSLT.Compilation.Correctness.DependentFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Data.answer_sound
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Data.exact
#print axioms Mettapedia.GSLT.Compilation.Correctness.DependentFormation.Data.sites
