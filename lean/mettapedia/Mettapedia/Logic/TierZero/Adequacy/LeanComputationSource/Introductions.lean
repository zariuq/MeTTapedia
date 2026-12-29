module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Focus
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recovering the premises of an authored judgment

For a judgment with no extra source of evidence, closure under the
selected introductions gives both directions of its reading. Strengthen
the induction predicate by one inversion property. A local assumption
or a library entry with the very same judgment would invalidate the
argument and must be excluded explicitly.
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
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualFamily (OpenAssignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts unit empty)
open CodedDerivations FamilyFormation
open ParametricSource (objects)
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values
open Ordinary (From)

namespace Introductions

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ : List (Ty H V)} {j : Fin LogicRange.judgmentCount}
  {sites : List Nat}

abbrev Predicate (B : Frame (Constructor.signature Terms V)) := Query Judged B → Prop

def Clear (j : Fin LogicRange.judgmentCount) (a : J B Γ) : Prop := a.head.index ≠ .inl j

def Generates (P : Predicate B → Predicate B) (D : Predicate B) :=
  ∀ ⦃q⦄, P D q → D q

def Restricted (j : Fin LogicRange.judgmentCount) (R : Predicate B) (q : Query Judged B) : Prop :=
  (∀ a ∈ q.hypotheses, Clear j a) → q.conclusion.head.index = .inl j → R q

abbrev Inverts (j : Fin LogicRange.judgmentCount) (P : Predicate B → Predicate B)
    (D : Predicate B) := Restricted j (P D)

structure ReadingOf [DecidableEq V] (j : Fin LogicRange.judgmentCount) (sites : List Nat)
    (P : Predicate B → Predicate B) : Prop where
  cover : Focus.Covers j sites [] (fun _ => false)
  weaken : ∀ {D E : Predicate B}, (∀ q, D q → E q) → ∀ ⦃q⦄, P D q → P E q
  exactRead : ∀ (C : GuardedPremises.Interpretation B) (D : Predicate B),
    (∀ a ∈ part (found logicText) sites, a.Holds B C D) ↔ Generates P D

namespace ReadingOf

variable [DecidableEq V] {P : Predicate B → Predicate B} {D : Predicate B}

theorem generate (r : ReadingOf j sites P) (d : (pageOf logicText).Closed B D) :
    Generates P D := by
  obtain ⟨C⟩ := exists_interpretation B
  have known := ((closed_iff_readings (readings_found logic_coded.1) B C D).mp
    ((closedOf_split _ C (ofClaims_of_fits fits_logic) D).mp
      (((pageOf logicText).closed_logic B C D).mpr d))).2
  exact (r.exactRead C D).mp fun a h => known a (mem_of_part h)

/-- A property localized to one judgment may be proved by induction over
exactly its authored introductions. Each premise brings its original
derivation and, where applicable, the induction hypothesis. -/
theorem strengthenBy (r : ReadingOf j sites P) (d : (pageOf logicText).Closed B D)
    {R : Predicate B} (step : ∀ q, P (fun u => D u ∧ Restricted j R u) q → Restricted j R q) :
    (pageOf logicText).Closed B (fun q => D q ∧ Restricted j R q) := by
  obtain ⟨C⟩ := exists_interpretation B
  refine r.cover.closed C d (fun h localFacts eq => (localFacts _ h eq).elim)
    (fun _ away _ eq => (away eq).elim) (by simp) ((r.exactRead C _).mpr ?_)
  intro q given
  exact ⟨r.generate d (r.weaken (fun _ h => h.1) given), step q given⟩

theorem strengthened (r : ReadingOf j sites P) (d : (pageOf logicText).Closed B D) :
    (pageOf logicText).Closed B (fun q => D q ∧ Inverts j P D q) :=
  r.strengthenBy d fun _ given _ _ => r.weaken (fun _ h => h.1) given

theorem induct (r : ReadingOf j sites P) {A : ClosedJudgment Judged B → Prop}
    (clean : ∀ a, A a → Clear j a) (R : Predicate B)
    (step : ∀ q, P (fun u => From A u ∧ Restricted j R u) q → Restricted j R q)
    {q : Query Judged B} (proof : From A q) : Restricted j R q := by
  refine (proof _ (r.strengthenBy (D := From A) (pageOf logicText).derivesBy_closed step) ?_).2
  intro ps u rule all
  refine ⟨(pageOf logicText).derivesBy_holds _ _ rule (fun a mem => (all a mem).1),?_⟩
  intro _ same
  rcases rule with law | line
  · cases law; cases same
  · cases line with
    | line _ hit => exact (clean _ hit same).elim

theorem recover (r : ReadingOf j sites P) {A : ClosedJudgment Judged B → Prop}
    (clean : ∀ a, A a → Clear j a) {q : Query Judged B}
    (localFacts : ∀ a ∈ q.hypotheses, Clear j a) (target : q.conclusion.head.index = .inl j) :
    From A q ↔ P (From A) q :=
  ⟨fun h => r.induct clean (P (From A))
      (fun _ given _ _ => r.weaken (fun _ u => u.1) given) h localFacts target,
   fun evidence => r.generate (D := From A) (pageOf logicText).derivesBy_closed evidence⟩

end ReadingOf

/-- An exhaustively identified sublist can be read once and reused
for both closure and inversion. -/
theorem selected {atSites : List Nat}
    {rs : List (Reading (withRules logicText (part logicText.rules atSites)))}
    (read : readings (withRules logicText (part logicText.rules atSites)) = .ok rs)
    (bound : atSites.all (Nat.blt · logicText.rules.length) = true)
    [DecidableEq V] (C : GuardedPremises.Interpretation B) (D : Predicate B) :
    (∀ a ∈ part (found logicText) atSites, a.Holds B C D) ↔ ∀ a ∈ rs, a.Holds B C D := by
  have inside : ∀ i ∈ atSites, i < logicText.rules.length :=
    fun i mem => Nat.blt_eq.mp (List.all_eq_true.mp bound i mem)
  have present : rs = (part (found logicText) atSites).map (·.within (part logicText.rules atSites)) :=
    Except.ok.inj (read.symm.trans (readings_part logic_coded.1 inside))
  rw [present,List.forall_mem_map]
  rfl

end Introductions
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
