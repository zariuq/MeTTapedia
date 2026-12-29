module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalFieldDefinition
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedNames
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ContinuedChoice

/-!
# Publishing and using a projected value

The definition is transparent at every permitted universe vector.
Changing just the stored projection ordinal leaves the line scoped
and rejects it before any subsequent declaration can be admitted.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open _root_.Lean (Name)
open Lean4Lean (VLevel)
open SelectedSpine (Host)
open Files (Names)
open Ordinary (context)
open DeclarationOrder (after)
open NameCoverage (Active)

namespace BranchSchedule

noncomputable section

open MixedFormation (Printed)
open LeanDeclarations.Revised (Admits)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {U : Nat} {f : Key → N}
    {large : Bool} {xs : List Command} {t : Theory} {i : N} {S : Files.Says N} {ci : ConstInfo}

open FieldDefinition (entry typeAt)
open NaturalEntailment (backward)
open NatLitArith (litE)
open PrintedNames (used)
open LibraryRenaming (Scoped)
open OriginalArticle (Steps)

variable {key : Name} {k number : Nat}

theorem invalid_projection (good : ordered [] xs = true) (outside : 2 ≤ k) :
    ¬ Admits .standard (finalTheory large xs) (.constant (entry key U number k)) := by
  intro admitted
  cases (LeanDeclarations.Revised.constant_iff.mp admitted).2.2 with
  | definition _ _ _ _ _ body =>
    exact invalid_field large good (P := Active (finalTheory large xs)) .initial (.inr outside) body

variable (M : Places N) (assigned : Labels D f xs)
    (support : published xs ⊆ fourTopics) (good : ordered [] xs = true)
    (record : Entry.standard .equivalence ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
    (place : Direct (directory f large xs D) i key)
    (fresh : ¬ exportedNames xs key) (allowed : isQuotFamily key = false)
include assigned support good record numbers place fresh allowed

theorem projection_publication (U number : Nat) (outside : 2 ≤ k) :
    let t := finalTheory large xs
    let env := (directory f large xs D).book.scope M U
    let yes := entry key U number 1
    let no := entry key U number k
    ∃ positive negative,
      Printed (Active t) env yes positive ∧ Printed (Active t) env no negative ∧
      used negative = used positive ∧ Scoped .open ((after [] (article f large xs)).map Prod.fst) negative ∧
      (∀ C : GuardedPremises.Interpretation (Names N),
        Presented C .open (article f large xs ++ [.publish i positive]) ∧
        ∀ tail : Steps N .open, ¬ Presented C .open (article f large xs ++ (.publish i negative :: tail))) ∧
      ∀ V (ls : List VLevel), (∀ l ∈ ls, l.WF V) → ls.length = U → ∀ F : Host N,
        Comparison F ((i,positive)::after [] (article f large xs)) (t.append [yes]) V
          ((directory f large xs D).book.scope M V) (context N V) (.const key ls)
          ((backward (litE number)).instL ls) ((typeAt number).instL ls) := by
  have given := installed large good numbers
  have valid := (library large good).2.1.valid
  obtain ⟨dom,law⟩ := FieldDefinition.projection given valid.revision
    (iff_installed large good record) (grants large good record).1 U number
  obtain ⟨_,_,_,body,_,type,_⟩ := canonical_words M D assigned good large
    (P := Active (finalTheory large xs)) (.start (fun _ => rfl)) .initial law
  obtain ⟨positive,negative,yes,no,same⟩ := FieldDefinition.submission type body key k
  have step : Revision.Single .standard (finalTheory large xs) (entry key U number 1) :=
    .definition (by nofun) (by nofun) type.levels body.levels dom (law.trans law.symm)
  have vacant := (unused_name large good).mp fresh
  have admitted : Admits .standard (finalTheory large xs) (.constant (entry key U number 1)) :=
    LeanDeclarations.Revised.constant_iff.mpr ⟨vacant,allowed,step⟩
  have before := Published.start (M := M) (large := large) assigned good
  have ready := before.four_conditions support U
  have reached := before.add (i := i) (S := positive) (ci := entry key U number 1) ⟨place,U,yes⟩ admitted
  refine ⟨positive,negative,yes,no,same,?_,?_,?_⟩
  · have inside := (before.state.supported U).single before.state.generation yes step
    exact PrintedNames.in_scope (by rw [same]; exact fun _ h => inside h) _
  · intro C
    obtain ⟨F⟩ := JudgmentsWithProofs.exists_interpretation (JudgmentsWithProofs.movedFrame logic.withSplices (Names N))
    constructor
    · apply (presented_iff M C _ _ F).mpr
      rw [split_checks M,criterion M assigned.distinct]
      exact ⟨good,(before.publication yes (FieldDefinition.policy allowed _ _ _) ready place F).mpr
        ⟨admitted,.empty⟩⟩
    · intro tail wrong
      have issue := ((split_checks M _ _).mp ((presented_iff M C _ _ F).mp wrong)).2
      exact invalid_projection good outside
        ((before.publication no (FieldDefinition.policy allowed _ _ _) ready place F).mp issue).1
  · intro V ls wf size F
    exact (reached.comparison (reached.four_conditions support V) (.start (fun _ => rfl))
      (P := Active (finalTheory large xs)) .initial F).mpr
      (FieldDefinition.computes valid before.state.stable step law vacant wf size)

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
