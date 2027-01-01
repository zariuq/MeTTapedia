module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Triangle
public import Mettapedia.Languages.MeTTa.Relay.BranchFactoring
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeJoins
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.CumulativeRegularity
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.TowerConservativity

/-!
# An extracted proof in the cumulative tower

Compare a local method used by substitution with an abstracted,
transparent lemma applied in the receiver. Both have the original
dependent result type. The middle reading retains the entire scoped
term and its typing. The set observation here consists of the terminal
outcomes of reduction. It forgets the cost of reaching a variable.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.ExtractedMethod

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.Languages.MeTTa.Relay.BranchFactoring
open Mettapedia.Computability.ComputationalTrinity
open FormationSensitive FormationCheckedTelescopePrograms ConversionCoherence

variable {m : Nat} {Δ : Tower.Ctx m}

structure Use (Δ : Tower.Ctx m) where
  width : Nat
  context : Tower.Ctx width
  method : Tower.Tm width
  domain : Tower.Tm width
  source : Judgment Tower.rules context method domain
  assignment : Sub Tower.Head width m
  target : ContextFormation Tower.rules Δ
  supplied : FormationSensitive.CtxMor Tower.rules context Δ assignment
  body : Tower.Tm (m+1)
  result : Tower.Tm (m+1)
  fits : Typing Tower.rules (.snoc Δ (subst assignment domain)) body result

structure Checked (Δ : Tower.Ctx m) where
  term : Tower.Tm m
  claim : Tower.Tm m
  proven : Judgment Tower.rules Δ term claim

namespace Use

variable (q : Use Δ)

def inlineTerm := inst0 (subst q.assignment q.method) q.body
def claim := inst0 (subst q.assignment q.method) q.result

def extract : Checked Δ :=
  ⟨inst0 (call q.context q.assignment q.method) q.body, q.claim,
    at_original towerUniverseRegularity tower_joins q.source q.target q.supplied q.fits⟩

theorem contracts :
    Steps (uses q.body * q.width) q.extract.term q.inlineTerm :=
  under (discharge q.context q.assignment q.method) q.body

private theorem formed (h : ContextFormation Tower.rules Δ) :
    TypedEquality.Normalization.CtxFormed Tower.rules Δ := by
  induction h with
  | nil => exact .nil
  | snoc _ domain level ih =>
    exact .snoc ih ⟨_, level, TypedEquality.Normalization.Tower.formationSensitive_toTyped domain ih⟩

/-- Conversion at the original dependent type in the typed equality
calculus follows from the actual contractions and both derivations. -/
theorem equal :
    TypedEquality.Equal Tower.rules Δ q.extract.term q.inlineTerm q.claim := by
  have ctx := formed q.target
  have before := q.fits.instantiate (q.source.typing.substitute q.supplied)
  apply TypedEquality.Normalization.Tower.conv_toEqual ctx
    (stepStar_implies_conv (included Tower.rules q.contracts))
  · exact TypedEquality.Normalization.Tower.formationSensitive_toTyped q.extract.proven.typing ctx
  · exact TypedEquality.Normalization.Tower.formationSensitive_toTyped before ctx

def direct := outcomes Tower.rules q.inlineTerm

end Use

def observe (p : Checked Δ) := outcomes Tower.rules p.term

theorem agrees (q : Use Δ) : observe q.extract = q.direct :=
  outcomes_eq TypedEquality.Normalization.LevelTower.churchRosser (included Tower.rules q.contracts)

def comparison (Δ : Tower.Ctx m) : Comparison.{0,0,0} Closed :=
  triangleOfThree (Use.extract (Δ := Δ)) observe Use.direct agrees

section Variable

/-- A variable can be returned from the surrounding context or from
the new method slot. Only the latter invokes the abstracted projection. -/
def projection (h : ContextFormation Tower.rules Δ) (x : Fin m) (via : Bool) : Use Δ where
  width := m
  context := Δ
  method := .var x
  domain := Δ.lookup x
  source := ⟨h, .var x⟩
  assignment := ids
  target := h
  supplied := fun i => by rw [subst_ids]; exact .var i
  body := if via then .var 0 else .var x.succ
  result := rename wk (Δ.lookup x)
  fits := by
    rw [subst_ids]
    split
    · simpa only [Ctx.lookup_snoc_zero] using
        Typing.var (R := Tower.rules) (Γ := .snoc Δ (Δ.lookup x)) 0
    · simpa only [Ctx.lookup_snoc_succ] using
        Typing.var (R := Tower.rules) (Γ := .snoc Δ (Δ.lookup x)) x.succ

theorem sameAnswer (h : ContextFormation Tower.rules Δ) (x : Fin m) :
    (projection h x true).direct = (projection h x false).direct := by
  change outcomes Tower.rules (subst ids (.var x)) = outcomes Tower.rules (.var x)
  rw [subst_ids]

theorem differentProof {Δ : Tower.Ctx (m+1)} (h : ContextFormation Tower.rules Δ)
    (x : Fin (m+1)) :
    (projection h x true).extract.term ≠ (projection h x false).extract.term := by
  cases Δ with
  | snoc prior domain =>
    intro e
    change Tm.app _ _ = Tm.var x at e
    contradiction

theorem loss {Δ : Tower.Ctx (m+1)} (h : ContextFormation Tower.rules Δ) :
    (comparison Δ).LosesProgramInformation := by
  refine triangleOfThree_loses _ _ _ _ ?_ (sameAnswer h 0)
  exact fun e => differentProof h 0 (congrArg (fun q => q.extract.term) e)

theorem example_loss :
    (comparison (.snoc .nil (.head .legacyGround))).LosesProgramInformation :=
  loss (.snoc .nil (.headType .legacyGround) (.sort _))

end Variable

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.ExtractedMethod
