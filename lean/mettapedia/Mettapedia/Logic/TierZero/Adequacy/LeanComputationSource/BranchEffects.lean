module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchPublication
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicRecordedAnswers

/-!
# All recursor answers of a branching group

Every vertex has a recursor. Every constructor, including each one
with several higher-order children, has a computational equation.
The answers use the submitted declaration and remain available in
the presence of other declarations at distinct addresses.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open ThreeFamilies (Symbol M Base)
open PublicPage (Page)
open PublicAnswers (familyScope equationScope record)
open ConstructorOrder (Slot)
open EquationRendering (Writes)
open UnseenValues (headSays saying primitive convert)
open Ordinary (From params context)
open Files (Issued)
open DeclarationOrder (Library)
open Lean4Lean (VLevel)

namespace MutualBranches

noncomputable section

abbrev Presentation (g : Graph) := Page M (FamilyReading.stage .empty (request g canonical))
  .v438 (request g canonical)

theorem presentation (g : Graph) :
    ∃ page : Presentation g, page.line = statement g ∧ page.flags = options ∧
      ∀ j (old : Library Symbol), (old.map Prod.fst).Nodup → j ∉ old.map Prod.fst →
        PublicExtension.Consequences page j old := by
  obtain ⟨C⟩ := exists_interpretation Base
  obtain ⟨F⟩ := exists_interpretation (movedFrame logic.withSplices Base)
  have chosen := ProgramSelection.uses M C F (source g C .open)
  obtain ⟨page,_,line,flags,_⟩ := FamilyReading.page (j := 0) (spelled g canonical) dictionary rfl
    (by simp [origin,OrdinaryPrefix.book]) chosen Theory.init NameCoverage.initial rfl
    (records g canonical).marked (reference g .standard)
  refine ⟨page,line,flags,?_⟩
  intro j old ordered fresh
  apply PublicExtension.checked page j old C (p := .open) rfl ordered fresh
  rw [line]
  exact DeclarationOrder.reuse C (small := []) (fun _ m => nomatch m) (source g C .open)

theorem answers (g : Graph) :
    ∃ page : Presentation g, page.line = statement g ∧ page.policy = Recursors.declared options ∧
      ∀ j (old : Library Symbol), (old.map Prod.fst).Nodup → j ∉ old.map Prod.fst →
        ∀ m : VLevel, m.WF 1 →
        (∀ i, i < g.size → ∃ ci, (request g canonical).recs[i]? = some ci ∧
          ∃! ty, (familyScope page j m).write
            (ci.type.instL (Revision.MotiveSpecialization.arguments (group g canonical) page.policy m)) = some ty ∧
            From (Issued ((j,statement g)::old)) ⟨params 1,context Symbol 1,
              headSays (record page j m i) (saying ty primitive)⟩) ∧
        ∀ i (s : Slot), (ConstructorOrder.table (group g canonical))[i]? = some s →
          ∃! out, Writes (equationScope page j m)
            (page.policy.equation (group g canonical) i s.family s.ctor) out ∧
            From (Issued ((j,statement g)::old)) ⟨params 1,context Symbol 1,convert out.left out.right out.type⟩ := by
  obtain ⟨page,line,flags,all⟩ := presentation g
  have policy : page.policy = Recursors.declared options := congrArg Recursors.declared flags
  refine ⟨page,line,policy,?_⟩
  intro j old ordered fresh m level
  have given := all j old ordered fresh
  have actual : IssuedRecursor.update page j old = (j,statement g) :: old := by
    rw [← line]; rfl
  constructor
  · intro i inside
    have pos : i < (request g canonical).d.ntypes := inside.trans_eq (count g canonical).symm
    have answer := FamilyReading.at_record given (patterns g canonical) (records g canonical).marked flags
      (m := m) level pos
    rw [actual] at answer
    exact answer
  · intro i s entry
    have enabled : page.policy.computes = true := by rw [policy]; rfl
    have answer := FamilyReading.at_computation given (patterns g canonical) (public_only g canonical)
      (m := m) level entry enabled
    rw [actual] at answer
    exact answer

end
end MutualBranches
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
