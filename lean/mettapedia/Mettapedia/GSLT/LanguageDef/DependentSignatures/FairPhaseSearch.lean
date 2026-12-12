module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseSearch
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.FairNativeProfiles

/-! # Finite answers and fair enumeration for installed dependent schemas

At each budget the two checked supplies have finite size. The fixed phase
program can therefore be searched to closure even when its equation rules
cycle. Every finite source path eventually appears for a profile with the
stated codecs. Hints only add candidates to the fair stream.
-/


@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.FairPhaseSearch

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.Binding.WireCodec
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open StructuralModuloPrograms (equations Pool)
open StructuralPhaseSearch (stepSet reached)
open FairReceiptSearch (stages ticket)

private theorem finite_stage {C : Type} (c : Codec C) (hints : Nat → List C) (needed : List C) :
    ∃ k, needed ⊆ stages c hints k := by
  induction needed with
  | nil => exact ⟨0,List.nil_subset _⟩
  | cons h t ih =>
    obtain ⟨k,available⟩ := ih
    let n := ticket (Binary.encodeWith c h)
    refine ⟨max n k, List.cons_subset.mpr ⟨?_,?_⟩⟩
    · exact FairReceiptSearch.grows c hints _ _ (Nat.le_max_left n k) (FairReceiptSearch.published c hints h)
    · exact fun _ h => FairReceiptSearch.grows c hints _ _ (Nat.le_max_right n k) (available h)

variable {H : Type} {n : Nat} {R : Rules H} (D : StructuralConversionCode.RootDecoder R.computation)
variable (atoms : ReceiptCodecs.Symbols H D.Code) (E P : List (Schema H)) (Γ : Ctx H n) (A : Tm H n)
variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

structure Hints where
  equation : Nat → Pool D Γ (equations E)
  rewrite : Nat → Pool D Γ P

def noHints : Hints D E P Γ := ⟨fun _ => [],fun _ => []⟩

abbrev offers (rows : List (Schema H)) (hint : Nat → Pool D Γ rows) :=
  stages (ReceiptCodecs.instanceCodec D atoms rows Γ) hint

def moves (hints : Hints D E P Γ) (budget : Nat) (s : Tm H n) :=
  stepSet D E P Γ A (offers D atoms Γ (equations E) hints.equation budget)
    (offers D atoms Γ P hints.rewrite budget) s

def reachable (hints : Hints D E P Γ) (budget : Nat) (s : Tm H n) :=
  reached D E P Γ A (offers D atoms Γ (equations E) hints.equation budget)
    (offers D atoms Γ P hints.rewrite budget) s

/-- Exactly the raw exit rows of the installed phase program at this budget.
The program itself is independent of that budget. -/
theorem installed (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)
    (hints : Hints D E P Γ) (k : Nat) (s : Tm H n) (out : Expr) :
    StructuralPhaseModulo.Crosses codec scalars D E P Γ
      (offers D atoms Γ (equations E) hints.equation k) (offers D atoms Γ P hints.rewrite k)
      ((StructuralConvertedPrograms.wire codec scalars).store (A,s)) out ↔
      ∃ t ∈ moves D atoms E P Γ A hints k s, (StructuralConvertedPrograms.wire codec scalars).store (A,t) = out :=
  StructuralPhaseSearch.crossing ..

omit [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
  [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq] in
private theorem bridge (hints : Hints D E P Γ) {Q : Pool D Γ (equations E) → Pool D Γ P → Prop}
    (mono : ∀ {a b c d}, a ⊆ b → c ⊆ d → Q a c → Q b d) :
    (∃ ep rp, Q ep rp) ↔
      ∃ k, ∀ j, k ≤ j → Q (offers D atoms Γ (equations E) hints.equation j)
        (offers D atoms Γ P hints.rewrite j) := by
  constructor
  · rintro ⟨ep,rp,yes⟩
    obtain ⟨i,ee⟩ := finite_stage (ReceiptCodecs.instanceCodec D atoms (equations E) Γ) hints.equation ep
    obtain ⟨l,rr⟩ := finite_stage (ReceiptCodecs.instanceCodec D atoms P Γ) hints.rewrite rp
    refine ⟨max i l,fun j late => mono ?_ ?_ yes⟩
    · exact fun _ mem => FairReceiptSearch.grows _ _ _ _ ((Nat.le_max_left i l).trans late) (ee mem)
    · exact fun _ mem => FairReceiptSearch.grows _ _ _ _ ((Nat.le_max_right i l).trans late) (rr mem)
  · rintro ⟨k,after⟩; exact ⟨_,_,after k le_rfl⟩

theorem eventually_moves (formed : FormationSensitive.ContextFormation R Γ) (good : ∀ e ∈ E, e.Qualified R)
    (hints : Hints D E P Γ) (s t : Tm H n) :
    (modulo R {e | e ∈ E} {r | r ∈ P} Γ A).Step s t ↔
      ∃ k, ∀ j, k ≤ j → t ∈ moves D atoms E P Γ A hints j s :=
  (StructuralPhaseSearch.source_step_iff D E P Γ A formed good s t).trans
    (bridge D atoms E P Γ hints (Q := fun ep rp => t ∈ stepSet D E P Γ A ep rp s)
      (fun eqs rules h => StructuralPhaseSearch.stepSet_mono D E P Γ A eqs rules s h))

theorem eventually_reachable (formed : Formed R Γ A)
    (eg : ∀ e ∈ E, e.Qualified R) (pg : ∀ r ∈ P, r.Qualified R) (hints : Hints D E P Γ)
    (s t : (fiber R {e | e ∈ E} {r | r ∈ P} Γ A).Term) :
    (fiber R {e | e ∈ E} {r | r ∈ P} Γ A).MultiStep s t ↔
      ∃ k, ∀ j, k ≤ j → t.val ∈ reachable D atoms E P Γ A hints j s.val :=
  (StructuralPhaseSearch.fiber_iff D E P Γ A formed eg pg s t).trans
    (bridge D atoms E P Γ hints (Q := fun ep rp => t.val ∈ reached D E P Γ A ep rp s.val)
      (fun eqs rules h => StructuralPhaseSearch.reached_mono D E P Γ A eqs rules s.val h))

namespace Controls
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open StructuralModuloPrograms.Example
open StructuralTreeFolds (heads scalars)
open StructuralConvertedPrograms (wire)

attribute [local instance] StructuralModuloPrograms.Example.instDecidableRelHeadHeadTypingRules
  StructuralModuloPrograms.Example.instDecidablePredHeadIsUniverseRules
  StructuralModuloPrograms.Example.instDecidableJoinHeadRules
  StructuralModuloPrograms.Example.instDecidableRelHeadCumulativeRules
  StructuralModuloPrograms.Example.instDecidableRelHeadHeadEqRules

def firstRound : Hints Programs.decoder eqs rules ctx :=
  ⟨fun _ => StructuralPhaseModulo.NatVec.allEquations,fun _ => schedule.rewrite⟩

def firstMoves := moves (R := Programs.rules) Programs.decoder FairNativeProfiles.natVec eqs rules ctx
  natTm firstRound 0 start

/-- The entire equation closure is available at budget zero with hints.
Equations before and after the single directed rewrite contribute to it. -/
theorem found_at_zero : finish ∈ firstMoves := by
  have cross := StructuralPhaseModulo.NatVec.installed_path
  obtain ⟨t,found,equal⟩ := (StructuralPhaseSearch.crossing (R := Programs.rules) heads scalars Programs.decoder
    eqs rules ctx natTm StructuralPhaseModulo.NatVec.allEquations schedule.rewrite start _).mp cross
  obtain rfl : t = finish := congrArg Prod.snd ((wire heads scalars).injective equal)
  apply StructuralPhaseSearch.stepSet_mono (R := Programs.rules) Programs.decoder eqs rules ctx natTm _ _ start found
  all_goals
    intro c has
    exact List.mem_flatMap.mpr ⟨0,by decide,List.mem_append_left _ has⟩

theorem equations_alone (s : Tower.Tm 0) :
    stepSet (R := Programs.rules) Programs.decoder eqs rules ctx natTm StructuralPhaseModulo.NatVec.allEquations [] s = ∅ := by
  ext t
  simp [stepSet,StructuralPhaseSearch.successors, StructuralPhaseSearch.edges, GroundReachability.checked]

end Controls
end Mettapedia.GSLT.LanguageDef.DependentSignatures.FairPhaseSearch
