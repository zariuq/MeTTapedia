module

public import Mettapedia.GSLT.Compilation.Correctness.RuleVisits
public import Mettapedia.GSLT.Compilation.Correctness.GradedDiagram
public import Mettapedia.GSLT.Compilation.Correctness.AuthoredEventSpan

/-!
# Observations on the whole proof of an occurrence

The order is the enclosing application followed by the premises in
order, recursively. A guard has no rule position. Quantification
contributes the complete sequence for every member, including repeated
uses of one rule. Typed selections determine precisely this same list.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Engine
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Structural (Event)
open TypedFirings (visits)

variable {V : Type}

def chargesAt (a : Table V) (A : Stage) (w : Witness) : List (Option V) :=
  (positions w).map (a.lookup A)

theorem charges_read {A : Stage} (a : Table V) (p : A.Visit) (seen : p.observed) :
    chargesAt a A p.proof = readings a A p.sites := by
  obtain ⟨tr,_,eq⟩ := seen
  erw [chargesAt,← ordered tr,readings,← eq,List.map_map,List.map_map]
  rfl

variable {A B : Stage} (f : SymbolMap A B) {a b : Table V}
  {T : Setoid Pattern}

abbrev sameCharge (d : Witness) := chargesAt b B (f.proof d) = chargesAt a A d
abbrev sameCharges (ds : List Witness) :=
  (sequence (f.presentation.rules.carryList ds)).map (b.lookup B) = (sequence ds).map (a.lookup A)

mutual
theorem applied (ok : Preserves a b f) {x y} (d : Witness) (yes : StepValid A.provider A.definition x d y (.equational T)) :
    sameCharge (a := a) (b := b) f d := by
  cases yes with
  | @equationalRule _ _ _ i r bs final ds atRule _ children _ =>
    have inside := (List.getElem?_eq_some_iff.mp atRule).choose
    exact congrArg₂ List.cons (ok ⟨i,inside⟩) (premises ok ds children)
termination_by sizeOf d

theorem premise (ok : Preserves a b f) {u bs p out} (d : Witness) (yes : Inputs.PremiseValid .schematic
    A.provider A.definition u bs p d out (.equational T)) : sameCharge (a := a) (b := b) f d := by
  cases yes with
  | equationalFreshness | equationalQuery => rfl
  | equationalStep _ _ _ step _ _ _ =>
    have use := applied ok _ step
    exact use
  | equationalForAll _ children => exact members ok _ children
termination_by sizeOf d

theorem premises (ok : Preserves a b f) {u bs ps out} (ds : List Witness) (yes : Inputs.PremisesValid .schematic
    A.provider A.definition u bs ps ds out (.equational T)) : sameCharges (a := a) (b := b) f ds := by
  cases yes with
  | equationalNil => rfl
  | equationalCons h t =>
    unfold sameCharges
    rw [LanguageDef.SchematicTransport.Rules.carryList,sequence,sequence,List.map_append,List.map_append]
    exact congrArg₂ List.append (premise ok _ h) (premises ok _ t)
termination_by sizeOf ds

theorem members (ok : Preserves a b f) {u bs x p xs} (ds : List Witness) (yes : Inputs.ForAllValid .schematic
    A.provider A.definition u bs x p xs ds (.equational T)) : sameCharges (a := a) (b := b) f ds := by
  cases yes with
  | equationalNil => rfl
  | equationalCons h t =>
    unfold sameCharges
    rw [LanguageDef.SchematicTransport.Rules.carryList,sequence,sequence,List.map_append,List.map_append]
    exact congrArg₂ List.append (premise ok _ h) (members ok _ t)
termination_by sizeOf ds
end

theorem on_event (ok : Preserves a b f) (e : Event) (h : Event.program A e) :
    chargesAt b B (e.act f).focus.proof = chargesAt a A e.focus.proof := by
  have proof := ((Event.check_iff _ _).mp h).2.1.actual
  unfold Event.declared at proof
  have valid : StepValid A.provider A.definition e.focus.first e.focus.proof e.focus.last
      (declaredBoundaryPolicy A.provider A.definition) := by
    cases reading : A.reading <;> rw [reading] at proof
    · exact stepValid_equational_of_presentation _ _ proof
    · exact proof
  exact applied f ok _ valid

#print axioms charges_read
#print axioms on_event

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.RuleObservations
