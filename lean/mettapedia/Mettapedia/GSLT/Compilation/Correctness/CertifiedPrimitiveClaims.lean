module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedInferencePaths
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.ConversionCodes

/-!
# Primitive checks in an authored inference

The caller selects presentation steps, steps with internal conversions,
or steps modulo declared equations. Each policy has its own certificate
type. Conversion lines are checked against the actual installed data.
Apartness uses one renaming that identifies all ambient indices and
keeps the indices bound by the claim.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Engine (RelationEnv)
open EngineCoded.Schematic.Uniform
open Mettapedia.GSLT.LanguageDef.ModuleSource Judgments Meaning
open Mettapedia.Computability (certifies)
open FormationLaws.Patterns (Guards model ren ren_comp closed)

abbrev Lines := List (Conversion.Claim × Conversion.Label)

inductive Mode where
  | presentation
  | declared
  | modulo
  deriving DecidableEq, Repr

def Mode.Proof : Mode → Type
  | .presentation => Witness
  | .declared => Witness × Lines
  | .modulo => Lines

def certified (env : RelationEnv) (l : LanguageDef.Source) (lines : Lines)
    (claim : Conversion.Claim) :=
  certifies (Conversion.rules env (Conversion.dataOf l)) lines claim

theorem certified_iff (env : RelationEnv) (l : LanguageDef.Source) (c : Conversion.Claim) :
    (∃ lines, certified env l lines c) ↔ c.Holds env l :=
  Mettapedia.Computability.derivable_iff.symm.trans (Conversion.derivable_iff env l c)

namespace Mode

variable (m : Mode) (env : RelationEnv) (l : LanguageDef.Source)

def action (x y : Pattern) : Prop :=
  match m with
  | .presentation => Step env l x y
  | .declared => StepWith (declaredBoundaryPolicy env l) env l x y
  | .modulo => StepModulo env l x y

def guards : Guards where
  holds r A B x y := x.isWellScopedAt 0 ∧ y.isWellScopedAt 0 ∧
    match r with
    | .step => m.action env l x y
    | .equation => A = B ∧ Equivalent env l x y
  stable := by
    intro r A B x y f h
    rw [closed h.1,closed h.2.1]
    exact h

theorem presentation_eq (ws : List Witness) :
    guards .presentation env l = (native env l ws).guards := rfl

def verify : (kind : Mode) → Pattern → kind.Proof → Pattern → Bool
  | .presentation,x,p,y => decide (checkStep env l x p = some y)
  | .declared,x,p,y => certified env l p.2 (.step x p.1 y)
  | .modulo,x,p,y => certified env l p (.modulo x y)

theorem verify_iff (x y : Pattern) :
    (∃ p, verify env l m x p y) ↔ m.action env l x y := by
  cases m with
  | presentation =>
    exact exists_congr fun w =>
      (show decide (checkStep env l x w = some y) ↔ StepValid env l x w y from
        decide_eq_true_iff.trans (checkStep_eq_some_iff _ _ _))
  | declared =>
    constructor
    · rintro ⟨⟨w,lines⟩,ok⟩
      exact ⟨w,(certified_iff env l (.step x w y)).mp ⟨lines,ok⟩⟩
    · rintro ⟨w,ok⟩
      obtain ⟨lines,read⟩ := (certified_iff env l (.step x w y)).mpr ok
      exact ⟨(w,lines),read⟩
  | modulo => exact certified_iff env l (.modulo x y)

def step : Check m.Proof := fun x p y =>
  x.2.isWellScopedAt 0 && y.2.isWellScopedAt 0 && verify env l m x.2 p y.2

theorem exact_steps : Exact (m.step env l) (m.guards env l) := by
  intro x y
  simp only [step,Bool.and_eq_true,exists_and_left,verify_iff,guards,and_assoc]

theorem exact_paths (A B : TypeExpr) (x y : Pattern) :
    (∃ p, replay (m.step env l) (A,x) p (B,y)) ↔
      (model (m.guards env l)).claim .path A B x y :=
  path_iff (m.exact_steps env l) A B x y

end Mode

def equation (env : RelationEnv) (l : LanguageDef.Source) : Check Lines :=
  fun x lines y => x.2.isWellScopedAt 0 && y.2.isWellScopedAt 0 && decide (x.1 = y.1) &&
    certified env l lines (.conv x.2 y.2)

theorem equation_iff (m : Mode) (env : RelationEnv) (l : LanguageDef.Source) (x y : State) :
    (∃ lines, equation env l x lines y) ↔
      (m.guards env l).holds .equation x.1 y.1 x.2 y.2 := by
  simp only [equation,Bool.and_eq_true,exists_and_left,decide_eq_true_eq,
    certified_iff,Conversion.Claim.Holds,Mode.guards,and_assoc]

def collapse (depth : Nat) := liftK depth (fun _ => 0)

def apart (depth : Nat) (x y : State) :=
  decide (x.1 = y.1 ∧ ren (collapse depth) x.2 ≠ ren (collapse depth) y.2)

theorem absorbs (depth : Nat) (f : Nat → Nat) (x : Pattern) :
    ren (collapse depth) (ren (liftK depth f) x) = ren (collapse depth) x := by
  rw [← ren_comp]
  unfold collapse
  rw [← liftK_comp]

theorem apart_iff (g : Guards) (depth : Nat) (x y : State) :
    apart depth x y ↔ (model g).claim .apart x.1 y.1 x.2 y.2 depth := by
  rw [apart,decide_eq_true_eq]
  erw [Model.claim]
  refine and_congr_right (fun _ => ⟨?_,fun h => h (fun _ => 0)⟩)
  intro ne f h
  have same := congrArg (ren (collapse depth)) h
  exact ne ((absorbs depth f x.2).symm.trans (same.trans (absorbs depth f y.2)))

/-- The small witness-only test previously used for step search
covers precisely the closed, zero-link paths. -/
theorem witness_only_path (env : RelationEnv) (l : LanguageDef.Source) (ws : List Witness)
    (x y : State) (depth : Nat) :
    (native env l ws).check .path x.1 y.1 x.2 y.2 depth ↔
      x.2.isWellScopedAt 0 ∧ replay (Mode.step .presentation env l) x [] y := by
  obtain ⟨A,x⟩ := x
  obtain ⟨B,y⟩ := y
  simp [native,empty,and_assoc]
  grind

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
