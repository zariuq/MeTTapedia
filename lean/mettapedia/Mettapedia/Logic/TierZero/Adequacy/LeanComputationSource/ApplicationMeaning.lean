module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ApplicationReading
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The domain premise of an application

The result of a comparison can hide its argument type. The meaning
of the application judgment in the authored text retains the whole
typing premise even in this case.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource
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

namespace ApplicationMeaning

open Mettapedia.GSLT.LanguageDef
open SignatureIndexedABT (Term Fields)
open SignatureIndexedABT.Scheme (supplied fill fillFields children)
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table supplied
open CodedDerivations
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open LocalSyntax (sort sortOp piOp pi app appOp)
open LocalJudgments (known)
open ConstantSchemes (statement)


set_option smartUnfolding true

open ApplicationReading (applies appliesAt)
open ParametricSource (objects)
open LocalJudgments (equation)

variable {B : Frame (objects text Empty)} {M : Places B.Names}
    {L : ClosedJudgment (JudgmentsWithProofs.table TextJudgments (nothing K)) B → Prop}
    (lines : DeclaresOnce M L)
    {w : (leanWorlds M L).World} {f a S A B' : Tree}

def definition : InferenceCode := evaluated% (codeOf "DefApplies")

theorem sole {c : InferenceCode} (member : c ∈ reasoning.layers.inferences)
    (tag : judgmentOf c.conclusion = some appliesAt) : c = definition := by
  have found :
      (meanings.filter fun r => judgmentOf r.conclusion == some appliesAt) = [definition] := by
    kernel_reflexivity
  exact List.mem_singleton.mp (found ▸ List.mem_filter.mpr ⟨member,by rw [tag]; exact beq_self_eq_true ..⟩)

def obligation : SchemeTree :=
  .node (.inl LocalJudgments.eqHead)
    (.cons 0 (unknownAt 1) (.cons 0 (unknownAt 1) (.cons 0 (unknownAt 3) .nil)))

theorem required : plainPremise obligation ∈ definition.premises :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

theorem shape (ρ : Nat → Tree) :
    fill id ρ 0 definition.conclusion =
      applies (ρ 0) (ρ 1) (ρ 2) (ρ 3) (ρ 4) := by
  simp only [definition,fill,fillFields,children,Nat.reduceAdd,here,LocalSteps.same,id_eq]
  rfl

theorem judgment (ρ : Nat → Tree) :
    fill id ρ 0 obligation = equation (ρ 1) (ρ 1) (ρ 3) := by
  simp only [obligation,unknownAt,fill,fillFields,children,Nat.reduceAdd,here,id_eq]
  rfl

theorem injective {g b T C E : Tree}
    (same : applies f a S A B' = applies g b T C E) : a = b ∧ A = C := by
  cases same
  exact ⟨rfl,rfl⟩

/-- Take the third premise of the actual definition of application.
A world of universe valuations alone does not justify this step. -/
theorem argument (list : ¬ w.given.isRight = true)
    (yes : MeaningApart lines w (applies f a S A B')) :
    w.Holds (equation a a A) := by
  have states : statedBy (applies f a S A B') = some appliesAt := rfl
  have real := (excepting_iff (T := Meaning lines) states (by decide +kernel : aboutClaims appliesAt = false) w).mp
    ((excepting_iff (T := Excepting aboutClaims (Meaning lines)) states
      (by decide +kernel : aboutArticles appliesAt = false) w).mp yes)
  obtain ⟨c,hit,tag,ρ,_,out,asks⟩ :=
    (ground_holds M lines.admits).only_by_inference reasoning_right.fits reasoning_right.apart list
      states (by decide +kernel : rankAt appliesAt ≠ 0) real
  obtain rfl := sole hit tag
  rw [shape] at out
  have asked := (CodedWorlds.stands_plain (A := arityIn table judgmentArities)
    (meaning_kept lines) (t := obligation) (us := definition.unknowns) (by kernel_reflexivity)).mp
    (asks _ required)
  obtain ⟨eqArg,eqDomain⟩ := injective out
  rw [judgment,eqArg,eqDomain] at asked
  exact (Layers.holds_already (t := equation a a A) (i := 0) rfl
    (by kernel_reflexivity : rankAt 0 = 0)).mp asked


open ApplicationReading (typeAt synthesizes)

def typeDefinition : InferenceCode := evaluated% (codeOf "DefType")

theorem sole_type {c : InferenceCode} (member : c ∈ reasoning.layers.inferences)
    (tag : judgmentOf c.conclusion = some typeAt) : c = typeDefinition := by
  have found :
      (meanings.filter fun r => judgmentOf r.conclusion == some typeAt) = [typeDefinition] := by
    kernel_reflexivity
  exact List.mem_singleton.mp (found ▸ List.mem_filter.mpr ⟨member,by rw [tag]; exact beq_self_eq_true ..⟩)

def typeObligation : SchemeTree :=
  .node (.inl LocalJudgments.eqHead)
    (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 0) (.cons 0 (unknownAt 1) .nil)))

theorem type_shape (ρ : Nat → Tree) :
    fill id ρ 0 typeDefinition.conclusion = synthesizes (ρ 0) (ρ 1) ∧
    fill id ρ 0 typeObligation = equation (ρ 0) (ρ 0) (ρ 1) := by
  simp only [typeDefinition,typeObligation,unknownAt,fill,fillFields,children,Nat.reduceAdd,here,id_eq]
  exact ⟨rfl,rfl⟩

theorem typed (list : ¬ w.given.isRight = true)
    (yes : MeaningApart lines w (synthesizes a A)) : w.Holds (equation a a A) := by
  have states : statedBy (synthesizes a A) = some typeAt := rfl
  have real := (excepting_iff (T := Meaning lines) states (by decide +kernel : aboutClaims typeAt = false) w).mp
    ((excepting_iff (T := Excepting aboutClaims (Meaning lines)) states
      (by decide +kernel : aboutArticles typeAt = false) w).mp yes)
  obtain ⟨c,hit,tag,ρ,_,out,asks⟩ :=
    (ground_holds M lines.admits).only_by_inference reasoning_right.fits reasoning_right.apart list
      states (by decide +kernel : rankAt typeAt ≠ 0) real
  obtain rfl := sole_type hit tag
  have asked := (CodedWorlds.stands_plain (A := arityIn table judgmentArities)
    (meaning_kept lines) (t := typeObligation) (us := typeDefinition.unknowns) (by kernel_reflexivity)).mp
    (asks _ List.mem_cons_self)
  rw [(type_shape ρ).1] at out
  rw [(type_shape ρ).2] at asked
  cases out
  exact (Layers.holds_already (t := equation _ _ _) (i := 0) rfl
    (by kernel_reflexivity : rankAt 0 = 0)).mp asked

end ApplicationMeaning
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
