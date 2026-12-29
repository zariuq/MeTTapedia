module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalProjectionProof

/-!
# Detecting an invalid field in a proposed proof

The two submissions have the same statement and the same public
dependencies, in the same order. Their proofs differ at one field
ordinal inside a dependent lambda. A correct proposal leaves the
rest of the article unchanged. An ordinal past the two actual
fields rejects every continuation, including an empty one.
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
open _root_.Lean (Name)
open SelectedSpine (Host)
open Execution (Checks)
open OriginalArticle (Steps)
open DeclarationOrder (after)

namespace BranchSchedule

noncomputable section

open NaturalEntailment (function answer result claim)
open NatLitArith (litE)
open NameCoverage (Active)
open MixedFormation (Printed PolicyFor)
open PrintedNames (used)
open LibraryRenaming (Scoped)

variable {xs : List Command} {large : Bool} {N : Type} [DecidableEq N] {M : Places N}
    {D : Index N} {f : Key → N} {ss : Steps N .open} {attempts : List Trial} {U n i : Nat}
    {key : Name}

theorem projection_pair (M : Places N) (assigned : Labels D f xs)
    (large : Bool) (good : ordered [] xs = true)
    (record : Entry.standard .equivalence ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
    (key : Name) (U n i : Nat) :
    let env := (directory f large xs D).book.scope M U
    ∃ positive negative,
      Printed (exportedNames xs) env (claim key U n 1) positive ∧
      Printed (exportedNames xs) env (claim key U n i) negative ∧ used negative = used positive ∧
      used positive ⊆ (after [] (article f large xs)).map Prod.fst ∧
      Revision.Single .standard (finalTheory large xs) (claim key U n 1) := by
  have given := installed large good numbers
  have d : Revision.Derives (finalTheory large xs) U .safe [] (.app (function 1) (litE n))
      (.app answer (natLitToConstructor n)) (result (litE n)) :=
    NaturalEntailment.compare given (library large good).2.1.valid.revision
      (iff_installed large good record) (grants large good record).1 (given.basis.constructor n)
  obtain ⟨_,_,_,body,_,type,_⟩ := canonical_words M D assigned good large
    (P := Active (finalTheory large xs)) (.start (fun _ => rfl)) .initial d
  obtain ⟨positive,negative,yes,no,same⟩ := NaturalEntailment.submission type body key i
  have step : Revision.Single .standard (finalTheory large xs) (claim key U n 1) :=
    .proof type.levels body.levels (NaturalEntailment.formed_result given n) rfl (d.trans d.symm)
  rw [exported_names large good]
  exact ⟨positive,negative,yes,no,same,(supported M D assigned.distinct good large U).single
    (generation large good) yes step,step⟩

theorem invalid_ordinal (good : ordered [] xs = true) (outside : 2 ≤ i) :
    ¬ Revision.Single .standard (finalTheory large xs) (claim key U n i) := by
  intro step
  cases step with
  | proof _ _ _ _ body =>
    exact bad_under_binder good (P := Active (finalTheory large xs)) .initial outside body

variable (input : Trials M D f large xs ss attempts) (assigned : Labels D f xs)
    (support : published xs ⊆ fourTopics)
include input assigned support

theorem Trials.ordinary_test {S : Files.Says N} {ci : ConstInfo}
    (raw : Printed (exportedNames xs) ((directory f large xs D).book.scope M U) ci S)
    (authority : PolicyFor .standard .open ci) (F : Host N) (tail : Steps N .open) :
    Checks F .open [] (ss ++ (.require S :: tail)) ↔
      Checks F .open [] (ss ++ tail) ∧ Revision.Single .standard (finalTheory large xs) ci := by
  have ready := input.four_ready support
  have between := (Proposal.ordinary raw authority).between (F := F) assigned
    (fun good => four_conditions support good large U) tail
  rw [input.suffix assigned ready,input.suffix assigned ready F tail,between,PublicArticle.at_ordinary]
  constructor
  · rintro ⟨⟨whole,tests⟩,earlier⟩
    have head := ((split_checks M _ _).mp whole).1
    have good := (criterion M assigned.distinct large F).mp head
    exact ⟨⟨whole,earlier⟩,(RawArticle.printed_terms (prior large good).valid raw authority).mpr tests⟩
  · rintro ⟨⟨whole,earlier⟩,step⟩
    have head := ((split_checks M _ _).mp whole).1
    have good := (criterion M assigned.distinct large F).mp head
    exact ⟨⟨whole,(RawArticle.printed_terms (prior large good).valid raw authority).mp step⟩,earlier⟩

theorem Trials.ordinal_test (good : ordered [] xs = true)
    (record : Entry.standard .equivalence ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
    (key : Name) (allowed : isQuotFamily key = false) (U n : Nat) (outside : 2 ≤ i) :
    let env := (directory f large xs D).book.scope M U
    ∃ positive negative,
      Printed (exportedNames xs) env (claim key U n 1) positive ∧
      Printed (exportedNames xs) env (claim key U n i) negative ∧ used negative = used positive ∧
      Scoped .open ((after [] ss).map Prod.fst) negative ∧
      ∀ (F : Host N) (tail : Steps N .open),
        (Checks F .open [] (ss ++ (.require positive :: tail)) ↔ Checks F .open [] (ss ++ tail)) ∧
        ¬ Checks F .open [] (ss ++ (.require negative :: tail)) := by
  obtain ⟨p,q,yes,no,same,names,step⟩ := projection_pair M assigned large good record numbers key U n i
  refine ⟨p,q,yes,no,same,?_,?_⟩
  · rw [input.outputs]
    exact PrintedNames.in_scope (by rw [same]; exact fun _ m => names m) _
  · intro F tail
    have policy (k : Nat) : PolicyFor .standard .open (claim key U n k) :=
      ⟨allowed,by nofun⟩
    exact ⟨(input.ordinary_test assigned support yes (policy 1) F tail).trans (and_iff_left step),
      fun wrong => invalid_ordinal good outside
        ((input.ordinary_test assigned support no (policy i) F tail).mp wrong).2⟩

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
