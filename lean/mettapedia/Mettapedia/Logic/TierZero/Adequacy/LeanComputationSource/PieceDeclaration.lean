module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentWitnesses
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LevelFacts
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ProgramSelection
public import Mettapedia.Languages.Lean.Spec.Versions.RevisionHistory
import all Init.Data.Repr
import all Lean.Level

/-!
# Declaring a value assembled from independent requests

The search for a type and the search for a proof may use different local programs. Once the value is closed, recover its statement and submit the same terms to the declaration judgment.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace PieceDeclaration

open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open GuardedPremises (Query Facts)
open UnseenValues (convert sortAt sameLevel zeroAt forAll saying proved hidden defined)
open Files (Names Issued)
open Ordinary (From params context Expression)
open DeclarationOrder (Library)
open MixedAnswers (Aligned)
open IndependentWitnesses (Piece)
open SelectedSpine (Host)
open Spec (Expr Revision)
open Lean4Lean (VLevel)

variable {N : Type} {M : Places N} {U : Nat} {old : Library N}
    {env : Scope (Names N) (params U)} {t : Revision.Theory} {A v : Expr} {u : VLevel}

noncomputable section

/-- A safe value request uses the parameters in scope, with no free
term variables. The declaration name is assigned separately. -/
structure Request (M : Places N) (old : Library N) (t : Revision.Theory)
    (env : Scope (Names N) (params U)) (A v : Expr) (u : VLevel) : Prop where
  empty : ∀ i, env.localAt i = none
  statement : A.LevelWF U
  term : v.LevelWF U
  formation : Piece M old t U .safe env (context N U) [] A A (.sort u)
  proof : Piece M old t U .safe env (context N U) [] v v A

abbrev Has (old : Library N) (x T : Expression N U) :=
  From (Issued old) ⟨params U,context N U,convert x x T⟩

/-- Recover both terms in the same spelling. In particular there is
a single copy of the statement shared by formation and typing. -/
theorem Request.recover (h : Request M old t env A v u) :
    (∃ a b, env.write A = some a ∧ env.write v = some b ∧
      Has old a (sortAt noSorts (env.universeAt u)) ∧ Has old b a) ∧
    Revision.Derives t U .safe [] A A (.sort u) ∧ Revision.Derives t U .safe [] v v A := by
  have ctx : Aligned N env (context N U) [] := .start h.empty
  obtain ⟨source,dom⟩ := h.formation.assemble ctx
  obtain ⟨a,a',left,right,formed⟩ := source.at_sort
  obtain rfl := Option.some.inj (left.symm.trans right)
  obtain ⟨⟨b,b',T,x,y,ty,typed⟩,body⟩ := h.proof.assemble ctx
  obtain rfl := Option.some.inj (x.symm.trans y)
  obtain rfl := Option.some.inj (left.symm.trans ty)
  exact ⟨⟨a,b,left,x,formed,typed⟩,dom,body⟩

/-- Both kinds of definitions use the actual value. The later
permission to unfold a transparent definition is a separate matter. -/
theorem Request.definitions (h : Request M old t env A v u) (n : Lean.Name)
    (policy : Spec.AxiomPolicy) :
    (∃ a b, env.write A = some a ∧ env.write v = some b ∧
      ∀ (F : Host N) (p : Articles.Policy),
        Execution.Uses F p old (forAll U (saying a (defined b))) ∧
        Execution.Uses F p old (forAll U (saying a (hidden b)))) ∧
    Revision.Single policy t (.defnInfo n U A v .safe) ∧
    Revision.Single policy t (.opaqueInfo n U A v false) := by
  obtain ⟨⟨a,b,x,y,formed,typed⟩,dom,body⟩ := h.recover
  refine ⟨⟨a,b,x,y,?_⟩,.definition (by decide) (by nofun) h.statement h.term dom body,
    .opaqueValue (by nofun) h.statement h.term dom body⟩
  intro F p
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have f := (Ordinary.from_iff C _).mp formed
  have b := (Ordinary.from_iff C _).mp typed
  exact ⟨ProgramSelection.uses M C F ((Ordinary.definition_body C).mpr ⟨⟨_,f⟩,b⟩),
    ProgramSelection.uses M C F ((Ordinary.opaque_body C).mpr ⟨⟨_,f⟩,b⟩)⟩

/-- The inferred sort may be a complicated expression in the universe
parameters. Equivalence to zero is consumed in both presentations. -/
theorem Request.theoremAt (h : Request M old t env A v u) (n : Lean.Name)
    (policy : Spec.AxiomPolicy) (scale : env.universeAt u = LevelFacts.read M U u)
    (wf : u.WF U) (low : u ≈ .zero) :
    (∃ a b, env.write A = some a ∧ env.write v = some b ∧
      ∀ (F : Host N) (p : Articles.Policy), Execution.Uses F p old (forAll U (saying a (proved b)))) ∧
    Revision.Single policy t (.thmInfo n U A v) := by
  obtain ⟨⟨a,b,x,y,formed,typed⟩,dom,body⟩ := h.recover
  refine ⟨⟨a,b,x,y,?_⟩,.proof h.statement h.term dom low body⟩
  intro F p
  obtain ⟨C⟩ := exists_interpretation (Names N)
  have same := (LevelFacts.levels M C old wf (show VLevel.zero.WF U from trivial)).mpr low
  rw [← scale,LevelFacts.zero] at same
  have asProp := FieldSorting.change_level (pageOf logicText).derivesBy_closed same formed
  exact ProgramSelection.uses M C F ((Ordinary.proof_body C).mpr
    ⟨(Ordinary.from_iff C _).mp asProp,(Ordinary.from_iff C _).mp typed⟩)

end

end PieceDeclaration
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
