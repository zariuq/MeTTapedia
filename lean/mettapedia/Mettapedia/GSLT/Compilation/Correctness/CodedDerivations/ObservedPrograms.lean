module

public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.KernelsInWorlds
public import Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.SelectedPrograms

/-!
# Selection in the presence of fallible observations

A side test may enable an inference, but cannot supply an object judgment.
This distinction can be made without specifying how a runtime compares two
terms. The prerequisite is semantic. Every test must hold in the worlds
used to prove the inferences sound. Under that prerequisite even mutually
inconsistent reports about syntax carry no authority over the object logic.

Reports can be under binders and local hypotheses. They may be moved and
used more than once. A second program is free to make different tests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CodedDerivations

open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding supplied
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation (DerivesWith EqualityLaw Instances reconstructed readings)
open FamilyImports (Embedding)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open ParametricDecode (Declarations)
open ParametricSource (objects)
open SortInstantiation (arities)
open SuppliedJudgments

section
variable {K : Sorts} {k : Declarations K} {V : Type} {B : Frame (objects k V)}

/-- Only the summand of side tests may be supplied by an observation. -/
inductive Report (k : Declarations K) {B : Frame (objects k V)} : Query (table (declared k.judgments) (claims K)) B → Prop
  | claim {Γ : List (Ty K V)} (hs : Facts (table (declared k.judgments) (claims K)) B Γ)
      (j : JudgmentAt (arities (CollectionSplices.extend (.ofList k.constructors)) (claims K) V) B Γ) :
      Report k ⟨Γ, hs, tested j⟩

theorem Report.no_object {q : Query (table (declared k.judgments) (claims K)) B} (h : Report k q) :
    q.conclusion.head.index.isLeft = false := by cases h; rfl

variable [DecidableEq V] {C : GuardedPremises.Interpretation B}

set_option smartUnfolding false in
/-- Selection can discard unused lines and tests independently.
No uniform oracle, test order, or assumption of decidable equality of
the represented mathematical objects is needed. -/
theorem Selection.with_reports {places : List Nat}
    (read : (readings k).isOk = true) (inside : ∀ i ∈ places, i < k.rules.length)
    {given library observations : Query (table (declared k.judgments) (claims K)) B → Prop}
    (used : ∀ q, given q → library q) (tests : ∀ q, observations q → Report k q)
    {q : Query (table (declared k.judgments) (claims K)) B}
    (ran : Selection.Runs k C places (EqualityLaw ⊔ Told (given ⊔ observations : Query (table (declared k.judgments) (claims K)) B → Prop)) q) :
    Answers k C (library ⊔ Report k) q := by
  refine Selection.sound read inside ?_ ran
  rintro ps j (law | use)
  · exact .inl law
  · cases use with
    | use premise δ hs =>
      rcases premise with line | test
      · exact .inr (.use (.inl (used _ line)) δ hs)
      · exact .inr (.use (.inr (tests _ test)) δ hs)

end

section Kernel
variable {H K : Sorts} {h : Extends H K} {d : Declarations H} {k : Declarations K} {E : Embedding h d k} {V : Type}
  {B₀ : Frame (objects d V)}

variable [DecidableEq V] {A₀ : ClosedJudgment (table (declared d.judgments) (claims H)) B₀ → Prop}
variable [IsEmpty V] {F : FormerPlaces K} {X : Places V} {M : Places (movedFrame E.withSplices B₀).Names}
  {m : Semantics} {kinds wide : LogicKinds} {A : HeadCode → Option (List Arity × SortCode)} {known : Nat → Bool}
  {T : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
    ((E.recorded k).DerivesBy (Lines (recordedLines E A₀))) → Tree → Prop}
  {rules : List (Scheme K ParametricDecode.Rule)}

set_option smartUnfolding false in
/-- A positive answer is sound even when all possible side claims
are available. An object-level equality, typing or admission is still
required to follow from the object theory and its declared lines. -/
theorem Answering.with_reports
    (answering : Answering (provedNumbers F k.constructors k.judgments) X M m kinds wide
      ((E.recorded k).DerivesBy (Lines (recordedLines E A₀))) A known T (pageOf (withRules k rules)).proving
      (recordedLines E A₀))
    (claimed : ∀ c, known ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) = false ∧
      ∀ w t, statedBy t = some ((provedNumbers F k.constructors k.judgments).judgment (.inr c)) → T w t)
    (fit : fits d = true) (r : Retraction h V) (given : Replacements E.withSplices r B₀)
    {C : GuardedPremises.Interpretation (movedFrame E.withSplices B₀)} (C₀ : GuardedPremises.Interpretation B₀)
    {j : ClosedJudgment (table (declared d.judgments) (claims H)) B₀}
    (old : m.old (numberOf F (onKernel E j)) = true)
    (means : T .nothingGiven (codeJudgment (provedNumbers F k.constructors k.judgments) X M (plain (onKernel E j))) →
      (LogicWorld.nothingGiven : LogicWorld (provedNumbers F k.constructors k.judgments) X M m kinds
        ((E.recorded k).DerivesBy (Lines (recordedLines E A₀)))).Holds
          (codeJudgment (provedNumbers F k.constructors k.judgments) X M (plain (onKernel E j))))
    (answered : Answers (withRules k rules) C ((closedSequents fun i => ∃ j, A₀ j ∧ onKernel E j = i) ⊔ Report (withRules k rules))
      ⟨[], [], onKernel E j⟩) :
    DerivesWith (reconstructed d) B₀ C₀ (EqualityLaw ⊔ Lines A₀) ⟨[], [], j⟩ := by
  refine derived_of_recorded F fit r given C₀ (q := ⟨[], [], j⟩) ?_
  refine derived_of_holds old (means (answering.holds_of_mem ?_))
  refine mem_of_answered (k := withRules k rules) (q := ⟨[], [], onKernel E j⟩) answering.closed (fun hs c => ?_) ?_
    answered
  · exact answering.mem_of_everywhere (claimed _).1 (claimed _).2
  · rintro _ _ @⟨q, premise, Δ, δ, hs⟩ -
    rcases premise with ordinary | observed
    · obtain ⟨_, ⟨i, line, rfl⟩, rfl⟩ := ordinary
      have same : plain (tests := nothing K) (moved δ (onKernel E i)) = everywhere Δ (plain (onKernel E i)) :=
        moved_closed δ (plain (tests := nothing K) (onKernel E i))
      exact cast (congrArg (fun j => HoldsInWorlds _ ⟨Δ, hs.map plain, j⟩) same.symm)
        (answering.line_mem ⟨i, line, rfl⟩ (hs.map plain))
    · cases observed with
      | claim _ j => exact answering.mem_of_everywhere (claimed j.head.index).1 (claimed j.head.index).2
end Kernel

end Mettapedia.GSLT.Compilation.Correctness.CodedDerivations
