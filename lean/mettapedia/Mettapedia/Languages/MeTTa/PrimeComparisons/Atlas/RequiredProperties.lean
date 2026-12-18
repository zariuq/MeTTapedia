module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.CommonObservation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure
public import Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StagedSelfModification
public import Mettapedia.PLN.WorldModel.VersionVectorLedgers
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.ExactErasure

/-!
# Required properties for seven unfilled obligations, with examples and counterexamples

Seven Atlas obligations have no component in the declaration-based candidate's
language definition (`Atlas.JointObligations.unfilled`).  For each, this module
states the property a component must have, an example that has it, and a
counterexample that does not.  An example is not membership: it shows that the
property is satisfiable and not vacuous, and specifies what a language
definition must provide.

* **Occurrences counted (12).**  An observation of results counts repeated
  answers (`CountsOccurrences`).  Multisets do (`bag_counts`); sets do not
  (`set_does_not_count`).
* **Unordered results (16).**  The observation of a program's results ignores
  their order (`IgnoresOrder`).  Multisets do (`bag_ignores_order`); lists do
  not (`list_sees_order`).
* **Revisable worlds (14).**  The abstraction of a merge is computed from the
  abstractions of the parts, i.e. the kernel of the abstraction is a
  congruence for merge (`MergesExactly`).  The version vectors of
  source-ordered ledgers merge exactly (`versionVector_merges`); totals do not
  (`totals_do_not_merge`).
* **Call-time choice (18).**  A shared selection agrees across its uses in
  every outcome (`agreeing`).  The call-by-need machine's shared selection does
  and its re-executed selection does not
  (`CommonObservation.prime_at_observer`).
* **Erasable types (19).**  A typed program and its elaboration agree
  (`ElaborationErases`).  `select-second` elaborated for every number and
  symbol does (`selectSecond_erases`); deleting its declarations does not
  (`DemandErasure.returns_do_not_factor`).  On the MeTTa surface of the
  constraint-multiset-rewriting development the property holds for certified
  programs of the by-value fragment (`surface_erases`).
* **Hyperintensional code (11).**  Two codes can behave alike yet differ as
  code (`HyperintensionalCode`): `(+ 1 1)` and `2`
  (`operands_hyperintensional`); an observation of behaviour alone cannot tell
  them apart (`behaviour_alone_identifies`).
* **Stratified reflection (21).**  Modifying the declarations that govern a
  call takes effect at a later stage (`StagedMeaning`).  Staged
  self-modification has exactly one meaning (`staged_has_meaning`); unstaged
  has none (`StagedSelfModification.unstaged_has_no_meaning`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RequiredProperties

/-! ## Occurrences counted (12) and unordered results (16) -/

section Observers

variable {α O : Type}

/-- **An observation counts occurrences** when repeating an answer is visible. -/
def CountsOccurrences (observe : List α → O) : Prop := ∀ a : α, observe [a] ≠ observe [a, a]

/-- **An observation ignores order** when permuting the results is invisible. -/
def IgnoresOrder (observe : List α → O) : Prop := ∀ first second : List α, first.Perm second → observe first = observe second

theorem bag_counts : CountsOccurrences (fun results : List α => (results : Multiset α)) := by
  intro a same
  have cards := congrArg Multiset.card same
  simp at cards

theorem bag_ignores_order : IgnoresOrder (fun results : List α => (results : Multiset α)) :=
  fun _ _ perm => Multiset.coe_eq_coe.mpr perm

theorem set_does_not_count [DecidableEq α] [Inhabited α] :
    ¬ CountsOccurrences (fun results : List α => results.toFinset) := by
  intro counts
  exact counts default (by simp)

theorem list_sees_order : ¬ IgnoresOrder (fun results : List Bool => results) := by
  intro ignores
  exact absurd (ignores [true, false] [false, true] (List.Perm.swap false true [])) (by decide)

end Observers

/-! ## Revisable worlds (14) -/

section Revision

open Mettapedia.PLN.WorldModel.VersionVectorLedgers

variable {W V : Type}

/-- **Merging is exact in an abstraction** when the abstraction of a merge is computed
from the abstractions of the parts. -/
def MergesExactly (merge : W → W → W) (memory : W → V) : Prop :=
  ∃ combine : V → V → V, ∀ first second, memory (merge first second) = combine (memory first) (memory second)

/-- Source-ordered ledgers, merged by union, kept by their version vectors. -/
theorem versionVector_merges {S : Type} [Fintype S] [DecidableEq S] :
    MergesExactly (W := S → ℕ) (fun first second => first ⊔ second) prefixLedger :=
  ⟨fun first second => first ∪ second, fun first second => (prefixLedger_sup first second).symm⟩

/-- Totals of source-ordered ledgers do not merge exactly. -/
theorem totals_do_not_merge :
    ¬ MergesExactly (W := Bool → ℕ) (fun first second => first ⊔ second)
      (fun counts => (prefixLedger counts).card) := by
  rintro ⟨combine, exact⟩
  apply Controls.totals_do_not_merge
  refine ⟨combine, fun first second => ?_⟩
  have merged := exact first second
  simp only at merged
  rw [prefixLedger_sup, merged, card_prefixLedger, card_prefixLedger]

end Revision

/-! ## Erasable types (19) -/

section Erasure

open Mettapedia.GSLT.Dynamics.EffectfulDemandAgreement
open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration (Mode)

variable {Program Result : Type}

/-- **Elaboration erases types** when the typed run of every program equals the
run of its elaboration, which no longer consults the declarations. -/
def ElaborationErases (typed : Program → Result) (elaborated : Program → Result) : Prop :=
  ∀ program, typed program = elaborated program

theorem selectSecond_erases {D E : Type} (fallback : Mode) (second : Operand D E) :
    ElaborationErases (fun first : Comp E Input => checkedRun fallback first second)
      (fun first => elaboratedRun' first second) :=
  fun first => elaborated_agrees fallback first second

section Surface

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SourceLanguage.Elaboration
  (Typing Params SProgram SComp MClosed mkeys ValueTypesByValue elaborate elabQuery SProgram.imprecise)

/-- The surface programs of one query whose declared value types are passed by value and whose
reached checks all admit. -/
def CertifiedSurface (τ : Typing) (π : Params) (supply : ℕ → MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ())) (q : SComp) : Type :=
  {P : SProgram // ValueTypesByValue π P.decls ∧
    CheckErasure.Certified (D := τ.discipline) (elaborate π P) supply (Config.initial spaces (elabQuery π P q))}

/-- **On a real surface the property holds**: on the MeTTa surface of the constraint-multiset-rewriting
development, for certified programs of the by-value fragment, the outcomes of the declared program
equal those of the program with its value types made unknown
(`SourceLanguage.Elaboration.exact_erasure`). -/
theorem surface_erases (τ : Typing) (π : Params) (supply : ℕ → MClosed)
    (spaces : MClosed → Multiset (Row mkeys [] ())) (q : SComp) :
    ElaborationErases
      (fun P : CertifiedSurface τ π supply spaces q =>
        SharedWorld.Outcomes τ.discipline (elaborate π P.1) supply (Config.initial spaces (elabQuery π P.1 q)))
      (fun P => SharedWorld.Outcomes τ.discipline (elaborate π P.1.imprecise) supply
        (Config.initial spaces (elabQuery π P.1.imprecise q))) :=
  fun P => (Elaboration.exact_erasure τ P.1 P.2.1 supply spaces q P.2.2).symm

end Surface

end Erasure

/-! ## Stratified reflection (21) -/

section Staging

open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.StagedSelfModification

/-- **A self-modification has a staged meaning** when its stage equation has
exactly one solution. -/
def StagedMeaning (equation : (ℕ → Bool) → ℕ → Bool) : Prop := ∃! present, equation present = present

theorem staged_has_meaning : StagedMeaning staged :=
  ⟨Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.TruthStageVersusDelay.alternating,
    (staged_meaning_unique _).mpr rfl, fun _ fixed => (staged_meaning_unique _).mp fixed⟩

theorem unstaged_has_no_meaning : ¬ StagedMeaning unstaged :=
  fun ⟨present, fixed, _⟩ => StagedSelfModification.unstaged_has_no_meaning present fixed

end Staging

/-! ## Hyper-intensional code, extensional behaviour (11) -/

section Intension

open Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.DemandErasure

variable {C D B : Type}

/-- **Code is hyper-intensional while behaviour is extensional** when two codes
behave alike yet are told apart as code. -/
def HyperintensionalCode (code : C → D) (behaviour : C → B) : Prop :=
  ∃ first second, behaviour first = behaviour second ∧ code first ≠ code second

/-- `(+ 1 1)` and `2` behave alike and differ as code. -/
theorem operands_hyperintensional :
    HyperintensionalCode (fun operand : Operand Datum Unit => operand.source)
      (fun operand => operand.compute) :=
  ⟨sum, literal, rfl, by decide⟩

/-- An observer that sees only behaviour cannot tell them apart. -/
theorem behaviour_alone_identifies :
    ¬ HyperintensionalCode (fun operand : Operand Datum Unit => operand.compute)
      (fun operand => operand.compute) :=
  fun ⟨_, _, same, different⟩ => different same

end Intension

end Mettapedia.Languages.MeTTa.PrimeComparisons.Atlas.RequiredProperties
