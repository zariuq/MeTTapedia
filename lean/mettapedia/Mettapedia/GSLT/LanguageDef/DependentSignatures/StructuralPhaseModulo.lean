module

public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseRules
public import Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralModuloPrograms

/-! # One installed dependent Transform program for one reaction modulo equations

A before-to-after path enforces the equation/rewrite protocol within
the Transform state. Equations in either orientation preserve the phase.
The rewrite crosses it, and an after row cannot fire another rewrite.
A whole path uses one finite pool per inventory.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseModulo

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions
open StructuralConvertedPrograms (wire)
open StructuralModuloPrograms (equations Pool Round fire reaction follow)
open StructuralPhaseRules (frame Guarded)
open Relation (ReflTransGen)

section Replay
variable {Cert : Type} (F : List Cert → Expr → List Expr)

/-- A path using one pool is also an executable sequence of offers of
that same pool. -/
private theorem record {pool : List Cert} {x y : Expr}
    (run : ReflTransGen (fun a b => b ∈ F pool a) x y) : ∃ schedule, y ∈ follow F schedule x := by
  induction run using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨[],.head _⟩
  | head step _ ih =>
    obtain ⟨rest,reached⟩ := ih
    exact ⟨pool::rest,List.mem_flatMap.mpr ⟨_,step,reached⟩⟩

/-- Collecting finitely many offers in a common pool can replay every
accepted firing in the schedule when the admitted relation is monotone. -/
private theorem collect (mono : ∀ {p q : List Cert}, p ⊆ q → ∀ {x y}, y ∈ F p x → y ∈ F q x)
    (pool : List Cert) (schedule : List (List Cert)) (inside : ∀ p ∈ schedule, p ⊆ pool)
    (x y : Expr) (run : y ∈ follow F schedule x) : ReflTransGen (fun a b => b ∈ F pool a) x y := by
  induction schedule generalizing x with
  | nil => obtain rfl := List.mem_singleton.mp run; exact .refl
  | cons p ps ih =>
    obtain ⟨a,first,rest⟩ := List.mem_flatMap.mp run
    exact (ih (fun q h => inside q (.tail _ h)) a rest).head (mono (inside p (.head _)) first)

end Replay

section General
variable {H : Type} {n : Nat} {R : Rules H}
variable (codec : KernelAuthority.Checker.PartialCodec H Pattern) (scalars : PatternCodec.ScalarCodecs)
variable (D : StructuralConversionCode.RootDecoder R.computation) (E P : List (Schema H)) (Γ : Ctx H n)

private theorem guarded (rows : List (Schema H)) : Guarded (StructuralConvertedPrograms.emitted codec scalars rows) := by
  intro r mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact ⟨i,_,_,rfl⟩

def program := StructuralPhaseRules.program (StructuralConvertedPrograms.emitted codec scalars (equations E))
  (StructuralConvertedPrograms.emitted codec scalars P)

/-- Each equation orientation is installed once in each phase and each
directed rewrite is installed once across the boundary. -/
theorem rule_count : (program codec scalars E P).length = 4 * E.length + P.length := by
  simp [program,StructuralPhaseRules.program,StructuralConvertedPrograms.emitted,equations]
  omega

variable [DecidableEq H] [DecidableRel R.headTyping] [DecidablePred R.isUniverse]
variable [∀ u v w, Decidable (R.join u v w)] [DecidableRel R.cumulative] [DecidableRel R.headEq]

def provider (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) := StructuralPhaseRules.dispatch
  (StructuralConvertedPrograms.hooks codec scalars D (equations E) Γ (fun _ _ => eqPool))
  (StructuralConvertedPrograms.hooks codec scalars D P Γ (fun _ _ => rulePool))

def Crosses (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (x y : Expr) : Prop :=
  ReflTransGen (fun a b => b ∈ Executable.successors (provider codec scalars D E P Γ eqPool rulePool)
    (program codec scalars E P) a) (frame false x) (frame true y)

theorem crossing_iff (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (x y : Expr) :
    Crosses codec scalars D E P Γ eqPool rulePool x y ↔
      ∃ a b, ReflTransGen (fun u v => v ∈ fire codec scalars D Γ (equations E) eqPool u) x a ∧
        b ∈ fire codec scalars D Γ P rulePool a ∧
        ReflTransGen (fun u v => v ∈ fire codec scalars D Γ (equations E) eqPool u) b y :=
  StructuralPhaseRules.crossing _ _ _ _ (guarded codec scalars _) (guarded codec scalars _) x y

theorem firing_path (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (x y : Expr) :
    Crosses codec scalars D E P Γ eqPool rulePool x y ↔ ReflTransGen (fun a b =>
      ∃ r ∈ program codec scalars E P, RelationStep (provider codec scalars D E P Γ eqPool rulePool).relates r.rule {a} {b})
      (frame false x) (frame true y) := by
  have each (a b : Expr) :
      b ∈ Executable.successors (provider codec scalars D E P Γ eqPool rulePool) (program codec scalars E P) a ↔ _ :=
    StructuralPhaseRules.real_firing _ _ _ _ (guarded codec scalars _) (guarded codec scalars _) a b
  exact ⟨ReflTransGen.mono (fun a b => (each a b).mp) _ _,
    ReflTransGen.mono (fun a b => (each a b).mpr) _ _⟩

/-- The union of the finite offers from the two equation passes covers
the whole computation under one unchanged provider. -/
theorem replay_round (r : Round D E P Γ) (x y : Expr) (run : y ∈ reaction codec scalars D E P Γ r x) :
    Crosses codec scalars D E P Γ (r.before.flatten ++ r.after.flatten) r.rewrite x y := by
  obtain ⟨a,pre,later⟩ := List.mem_flatMap.mp run
  obtain ⟨b,cross,post⟩ := List.mem_flatMap.mp later
  apply (crossing_iff codec scalars D E P Γ _ _ x y).mpr
  refine ⟨a,b,collect (fire codec scalars D Γ (equations E)) (fun {_ _} h {u _} hv => StructuralModuloPrograms.fire_mono codec scalars D Γ (equations E) h u hv) _ r.before ?_ x a pre,cross,
    collect (fire codec scalars D Γ (equations E)) (fun {_ _} h {u _} hv => StructuralModuloPrograms.fire_mono codec scalars D Γ (equations E) h u hv) _ r.after ?_ b y post⟩
  · intro p hp c hc
    exact List.mem_append_left _ (List.mem_flatten.mpr ⟨p,hp,hc⟩)
  · intro p hp c hc
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨p,hp,hc⟩)

/-- Read a successful crossing back as a reaction of the previous
finite-plan interface. -/
theorem read_round (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (x y : Expr)
    (path : Crosses codec scalars D E P Γ eqPool rulePool x y) : ∃ r, y ∈ reaction codec scalars D E P Γ r x := by
  obtain ⟨a,b,pre,rw_,post⟩ := (crossing_iff codec scalars D E P Γ eqPool rulePool x y).mp path
  obtain ⟨first,h₁⟩ := record _ pre
  obtain ⟨last,h₂⟩ := record _ post
  exact ⟨⟨first,rulePool,last⟩,List.mem_flatMap.mpr ⟨a,h₁,List.mem_flatMap.mpr ⟨b,rw_,h₂⟩⟩⟩

/-- A source reaction modulo the authored root equations is exactly a before
to after path of one installed Transform program for some fixed finite pools. -/
theorem step_iff (formed : FormationSensitive.ContextFormation R Γ) (good : ∀ e ∈ E, e.Qualified R)
    (a x y : Tm H n) :
    (modulo R {e | e ∈ E} {r | r ∈ P} Γ a).Step x y ↔
      ∃ eqPool rulePool, Crosses codec scalars D E P Γ eqPool rulePool
        ((wire codec scalars).store (a,x)) ((wire codec scalars).store (a,y)) := by
  have prior := StructuralModuloPrograms.reaction_iff codec scalars D E P Γ formed good a x ((wire codec scalars).store (a,y))
  constructor
  · intro step
    obtain ⟨r,run⟩ := prior.mpr ⟨y,step,rfl⟩
    exact ⟨_,_,replay_round codec scalars D E P Γ r _ _ run⟩
  · rintro ⟨eqPool,rulePool,path⟩
    obtain ⟨v,step,same⟩ := prior.mp (read_round codec scalars D E P Γ eqPool rulePool _ _ path)
    obtain rfl : v = y := congrArg Prod.snd ((wire codec scalars).injective same)
    exact step

/-- The source reaction corresponds to a path of actual singleton
Transform firings, all under the same finite pools. -/
theorem transform_step_iff (formed : FormationSensitive.ContextFormation R Γ) (good : ∀ e ∈ E, e.Qualified R)
    (a x y : Tm H n) :
    (modulo R {e | e ∈ E} {r | r ∈ P} Γ a).Step x y ↔
      ∃ eqPool rulePool, ReflTransGen (fun u v => ∃ r ∈ program codec scalars E P,
        RelationStep (provider codec scalars D E P Γ eqPool rulePool).relates r.rule {u} {v})
        (frame false ((wire codec scalars).store (a,x))) (frame true ((wire codec scalars).store (a,y))) :=
  (step_iff codec scalars D E P Γ formed good a x y).trans (exists_congr fun eqPool =>
    exists_congr fun rulePool => firing_path codec scalars D E P Γ eqPool rulePool _ _)

/-- Even an unlimited number of valid equation firings cannot cross
the boundary if the rewrite checker has no receipt to validate. -/
theorem no_rewrite_evidence (eqPool : Pool D Γ (equations E)) (x y : Expr) :
    ¬ Crosses codec scalars D E P Γ eqPool [] x y := by
  intro h
  obtain ⟨u,v,_,hit,_⟩ := (crossing_iff codec scalars D E P Γ eqPool [] x y).mp h
  obtain ⟨a,s,rfl⟩ := StructuralConvertedPrograms.canonical_input codec scalars D P Γ (fun _ _ => []) u v hit
  obtain ⟨_,_,impossible,_⟩ :=
    (StructuralConvertedPrograms.program_exact codec scalars D P Γ (fun _ _ => []) a s v).mp hit
  cases impossible

theorem before_firing (eqPool : Pool D Γ (equations E)) (rulePool : Pool D Γ P) (x y : Expr)
    (hit : y ∈ fire codec scalars D Γ (equations E) eqPool x) :
    frame false y ∈ Executable.successors (provider codec scalars D E P Γ eqPool rulePool)
      (program codec scalars E P) (frame false x) :=
  (StructuralPhaseRules.before_step _ _ _ _ (guarded codec scalars (equations E)) (guarded codec scalars P) x _).mpr
    (.inl ⟨y,hit,rfl⟩)

end General

namespace NatVec
open Mettapedia.TypeTheory.Calculi.CumulativePiSigmaId NativeNaturalVectorFamilies
open StructuralTreeFolds (heads scalars)
open StructuralModuloPrograms.Example (eqs rules ctx start redex finish natRow schedule)

attribute [local instance] StructuralModuloPrograms.Example.instDecidableRelHeadHeadTypingRules
  StructuralModuloPrograms.Example.instDecidablePredHeadIsUniverseRules
  StructuralModuloPrograms.Example.instDecidableJoinHeadRules
  StructuralModuloPrograms.Example.instDecidableRelHeadCumulativeRules
  StructuralModuloPrograms.Example.instDecidableRelHeadHeadEqRules

def allEquations : Pool (R := Programs.rules) Programs.decoder ctx (equations eqs) := schedule.before.flatten ++ schedule.after.flatten

/-- Forward AddZero, AddSucc, reverse AddZero, now replayable without
an external phase schedule or a change of provider. -/
theorem installed_path : Crosses (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx allEquations schedule.rewrite
    (natRow start) (natRow finish) := by
  unfold allEquations
  exact replay_round (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx schedule
    (natRow start) (natRow finish) StructuralModuloPrograms.Example.one_reaction

def firstOffer := StructuralModuloPrograms.Example.offer (equations eqs) ⟨0,by decide⟩ (fun _ => redex)

theorem active_equation_without_crossing :
    let b := provider (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx firstOffer []
    let p := program heads scalars eqs rules
    frame false (natRow redex) ∈ Executable.successors b p (frame false (natRow start)) ∧
      ¬ Crosses (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx firstOffer [] (natRow start) (natRow finish) := by
  dsimp only
  refine ⟨?_,no_rewrite_evidence (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx _ _ _⟩
  apply before_firing (R := Programs.rules) heads scalars Programs.decoder eqs rules ctx firstOffer []
    (natRow start) (natRow redex)
  unfold firstOffer
  exact StructuralModuloPrograms.Example.forward_equation

end NatVec

end Mettapedia.GSLT.LanguageDef.DependentSignatures.StructuralPhaseModulo
