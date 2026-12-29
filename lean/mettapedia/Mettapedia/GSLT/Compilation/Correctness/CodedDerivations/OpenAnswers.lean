module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.ObservedPrograms
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.InductionInNumbers

/-!
# Open questions answered under the hypotheses of the logic

A positive answer to a local question can be brought back to the
source sequent. The context must be a permitted list of hypotheses
and each hypothesis must have its logical meaning there. In
particular, local variables need no closed global witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OpenAnswers

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding supplied
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts)
open ParametricDecode (Declarations)
open ParametricSource (objects)
open SuppliedJudgments

section Local
variable {H : Sorts} {cs : Schemes H Constructor} {own : Schemes H Relation}
    {N : Numbers H cs own (nothing H)} {V : Type} {X : Places V}
    {B : Frame (Constructor.signature (CollectionSplices.extend cs) V)} {M : Places B.Names}
    {m : Semantics} {kinds wide : LogicKinds} {D : Query (table own (nothing H)) B → Prop}
    {A : HeadCode → Option (List Arity × SortCode)} {known : Nat → Bool}
    {T : LogicWorld N X M m kinds D → Tree → Prop} {K : Page cs own (nothing H)}
    {A' : ClosedJudgment (table own (nothing H)) B → Prop}
    (answering : Answering N X M m kinds wide D A known T K A')

include answering in
theorem local_meaning {q : Query (table own (nothing H)) B}
    (ctx : Given N X M m kinds D q.hypotheses)
    (assume : ∀ h ∈ q.hypotheses, T ⟨q.context, .inl ⟨q.hypotheses,ctx⟩⟩ (codeJudgment N X M h))
    (ok : HoldsInWorlds (Widely answering.wider known T) q) :
    T ⟨q.context, .inl ⟨q.hypotheses,ctx⟩⟩ (codeJudgment N X M q.conclusion) := by
  let w : LogicWorld N X M m kinds D := ⟨q.context,.inl ⟨q.hypotheses,ctx⟩⟩
  have yes := ok (w.widened answering.wider) (fun _ x => .var x) (fun h mem => by
    erw [moved_variables h]
    exact (widely_widened answering.wider answering.kept answering.same
      (statedBy_code N X M h) w).mpr (assume h mem))
  erw [moved_variables q.conclusion] at yes
  exact (widely_widened answering.wider answering.kept answering.same
    (statedBy_code N X M q.conclusion) w).mp yes

end Local

section Logic
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K}
    {E : Embedding h d k} {V : Type} {B : Frame (objects d V)}
    [DecidableEq V] [IsEmpty V]
    {lines : ClosedJudgment (table (declared d.judgments) (claims H)) B → Prop}
    {F : FormerPlaces K} {X : Places V} {M : Places (movedFrame E.withSplices B).Names}
    {m : Semantics} {kinds wide : LogicKinds} {A : HeadCode → Option (List Arity × SortCode)}
    {known : Nat → Bool}
    {T : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
      ((E.recorded k).DerivesBy (Lines (recordedLines E lines))) → Tree → Prop}
    {rules : List (Scheme K ParametricDecode.Rule)}
    (answering : Answering (provedNumbers F k.constructors k.judgments) X M m kinds wide
      ((E.recorded k).DerivesBy (Lines (recordedLines E lines))) A known T
      (pageOf (withRules k rules)).proving (recordedLines E lines))

include answering
set_option smartUnfolding false in
theorem reports_valid
    (claimed : ∀ c, known ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) = false ∧
      ∀ w t, statedBy t = some ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) → T w t)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B)}
    {q : Query (table (declared k.judgments) (claims K)) (movedFrame E.withSplices B)}
    (answered : Answers (withRules k rules) C
      ((closedSequents fun i => ∃ j, lines j ∧ onKernel E j = i) ⊔ Report (withRules k rules)) q) :
    HoldsInWorlds (Widely answering.wider known T) (allProved q) := by
  refine mem_of_answered (k := withRules k rules) answering.closed (fun hs c => ?_) ?_ answered
  · exact answering.mem_of_everywhere (claimed _).1 (claimed _).2
  · rintro _ _ @⟨q, premise, Δ, δ, hs⟩ -
    rcases premise with ordinary | observed
    · obtain ⟨_, ⟨i,line,rfl⟩,rfl⟩ := ordinary
      have same : plain (tests := nothing K) (moved δ (onKernel E i)) =
          everywhere Δ (plain (onKernel E i)) := moved_closed δ (plain (tests := nothing K) (onKernel E i))
      exact cast (congrArg (fun j => HoldsInWorlds _ ⟨Δ,hs.map plain,j⟩) same.symm)
        (answering.line_mem ⟨i,line,rfl⟩ (hs.map plain))
    · cases observed with
      | claim _ j => exact answering.mem_of_everywhere (claimed j.head.index).1 (claimed j.head.index).2


set_option smartUnfolding false in
/-- An answer in the kernel language returns to a derivation in
the original language without closing the query or its hypotheses.
Only the supplied lines need to be closed. -/
theorem derive
    (claimed : ∀ c, known ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) = false ∧
      ∀ w t, statedBy t = some ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) → T w t)
    (fit : fits d = true) (r : Retraction h V) (given : Replacements E.withSplices r B)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B)}
    (C₀ : GuardedPremises.Interpretation B)
    {q : Query (table (declared d.judgments) (claims H)) B}
    (ctx : Given (provedNumbers F k.constructors k.judgments) X M m kinds
      ((E.recorded k).DerivesBy (Lines (recordedLines E lines)))
      (allProved (kernelSequent E q)).hypotheses)
    (assume : ∀ j ∈ (allProved (kernelSequent E q)).hypotheses,
      T ⟨_, .inl ⟨_,ctx⟩⟩ (codeJudgment (provedNumbers F k.constructors k.judgments) X M j))
    (old : m.old ((provedNumbers F k.constructors k.judgments).place
      (allProved (kernelSequent E q)).conclusion.head.index) = true)
    (means : ∀ (w : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
        ((E.recorded k).DerivesBy (Lines (recordedLines E lines)))),
      T w (codeJudgment (provedNumbers F k.constructors k.judgments) X M
        (allProved (kernelSequent E q)).conclusion) →
      w.Holds (codeJudgment (provedNumbers F k.constructors k.judgments) X M
        (allProved (kernelSequent E q)).conclusion))
    (answered : Answers (withRules k rules) C
      ((closedSequents fun i => ∃ j, lines j ∧ onKernel E j = i) ⊔ Report (withRules k rules))
      (kernelSequent E q)) :
    DerivesWith (reconstructed d) B C₀ (EqualityLaw ⊔ Lines lines) q := by
  refine derived_of_recorded F fit r given C₀ ?_
  have valid := reports_valid answering claimed answered
  have meaning := local_meaning answering (q := allProved (kernelSequent E q)) ctx assume valid
  exact derived_of_holds (hs := ⟨_,ctx⟩) old (means _ meaning)

end Logic

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.OpenAnswers
