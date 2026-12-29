module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleRecords
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleDigits
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleClasses

/-!
# Interpreting raw comparisons after arbitrary ordered schedules

Only the arithmetic, quotient and record primitives require extra
information about reference typing. Each condition below is indexed
by the corresponding publication. The remaining signatures and all
recursor equations are recovered by looking up the written clauses.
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
open Revision
open _root_.Lean (Name)

namespace BranchSchedule

noncomputable section

open Mettapedia.GSLT.LanguageDef.Parametric
open GuardedPremises (Facts)
open Articles (Judged)
open DeclarationOrder (after)
open Files (Names Issued)
open Ordinary (From)
open FieldIndices (Scope)
open NameCoverage (Active)
open Lean4Lean (VLevel)
open FamilyFormation.WrittenOut (T)
open UnseenValues (head)
open ValueWords (reading)

variable {N : Type} {xs : List Command} {large : Bool} {f : Key → N} {M : Places N}
    {D : Index N} {U other : Nat} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {env : Scope (Names N) Ω} {Γ : List LocalDecl} {h : T (Names N) Ω head}

open OpenContributions (Extension)
open ReadbackTerms (Entered Pair)
open ValueWords (Word)
open TypedSpine (DeclaredDomains)
open NumeralHeader (named)
open SelectedSpine (TermAt Host)
open UnseenValues (convert)
open ContextualAnswer (Selected)
open CodedDerivations

variable {P : Name → Prop} {x y A : Expr} {l r w : TermAt N Ω} {F : Host N}

structure SpineConditions (large : Bool) (xs : List Command) (U : Nat)
    (t : Theory := finalTheory large xs) : Prop where
  arithmetic : Entry.standard .natural ∈ published xs →
    CommonCalls.Agreement t U .safe (Active t)
  quotient : Entry.standard .quotient ∈ published xs →
    ∀ ⦃Γ u v⦄, Entered .introduced U (Active t) t .safe Γ →
      VLevel.WF U u → VLevel.WF U v →
      DeclaredDomains t U .safe Γ (.const quotLiftName [u,v])
        (canonicalQuotLiftType.instL [u,v])
  records : Entry.standard .equivalence ∈ published xs →
    ∀ ⦃Γ⦄, Entered .introduced U (Active t) t .safe Γ →
      DeclaredDomains t U .safe Γ (.const iffName []) canonicalIffType ∧
      DeclaredDomains t U .safe Γ (.const iffIntroName []) canonicalIffIntroType

theorem encoding (M : Places N) (D : Index N) (U : Nat) :
    ValueWords.Encoding (D.book.scope M U) :=
  .known (h := named D.route.numbers) (k := named D.route.texts) rfl

variable [DecidableEq N]

theorem Published.correspondence {old : DeclarationOrder.Library N} {t : Theory}
    (run : Published M D f large xs old t)
    (coherent : SpineConditions large xs U t) (other : Nat) :
    let R := snapshot M (directory f large xs D) old t U
    MixedReadback.Correspondence R (reading R other) := by
  have prior := run.state
  have table := directory_table prior U other coherent.quotient
  have received := prior.entries U
  refine ⟨prior.unique,fun _ => rfl,prior.separate U,received,
    .inr ⟨rfl,rfl,run.library_data U⟩,
    ValueWords.Route.start (encoding M _ U) (fun _ => rfl),?_⟩
  exact FixedTarget.access (D := (directory f large xs D).book) table rfl prior.unique
    prior.history.valid.hidden (NameCoverage.safe prior.history rfl) received
    (.inl (record_directory prior U other coherent.records))
    (digits prior U other coherent.arithmetic) prior.no_text

theorem Continued.telescope {old : DeclarationOrder.Library N} {t : Theory}
    (prior : Continued M D f large xs old t)
    (path : Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (entered : Entered .introduced U P t .safe Γ) (other : Nat) :
    let R := snapshot M (directory f large xs D) old t U
    (reading R other).path R.root env hs Γ ∧ R.Context env hs Γ (reading R other) := by
  have scope := ReadbackContexts.levels (fun _ => prior.history.valid.hidden) entered
  have names := NameCoverage.context prior.history (.of_history rfl prior.history) entered
  have route := ValueWords.route_of_extension M other (encoding M _ U) path scope names
  exact ⟨route,route.state rfl (prior.separate U),NameCoverage.retarget entered,.plain path⟩

variable (M : Places N) (D : Index N) (labels : Labels D f xs)
    (good : ordered [] xs = true) (large : Bool)
    (path : Extension ((directory f large xs D).book.scope M U) env hs Γ)
    (entered : Entered .introduced U P (finalTheory large xs) .safe Γ)
include labels good path entered

theorem telescope (other : Nat) :
    let R := account M D f large xs U
    (reading R other).path R.root env hs Γ ∧ R.Context env hs Γ (reading R other) :=
  (Continued.initial M labels good large).telescope path entered other

variable (coherent : SpineConditions large xs U)
include coherent

omit path entered in
theorem correspondence (other : Nat) :
    let R := account M D f large xs U
    MixedReadback.Correspondence R (reading R other) :=
  (Published.start (M := M) (large := large) labels good).correspondence coherent other

theorem recover (other : Nat)
    (seen : From (Issued (after [] (article f large xs))) ⟨Ω,hs,convert l r w⟩) :
    let R := account M D f large xs U
    Pair U R.names R.theory .safe env Γ l r w (reading R other) := by
  obtain ⟨layers,ctx⟩ := telescope M D labels good large path entered other
  exact (correspondence M D labels good large coherent other).access.sound layers ctx seen

theorem decode (other : Nat)
    (seen : Selected F (Issued (after [] (article f large xs))) ⟨Ω,hs,convert l r w⟩) :
    ∃ x y A, Word M other U (Active (finalTheory large xs)) env l x ∧
      Word M other U (Active (finalTheory large xs)) env r y ∧
      Word M other U (Active (finalTheory large xs)) env w A ∧
      Revision.Derives (finalTheory large xs) U .safe Γ x y A := by
  have scope := (OpenContributions.aligned path).locals
  have raw := (ContextualAssumptions.comparison M _ _ _
    (Files.declaresOnce M (ordered_lines large labels.distinct good)) scope F).mp seen
  exact recover M D labels good large path entered coherent other raw

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
