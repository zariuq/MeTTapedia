module

public import Mettapedia.GSLT.Core.DefinitionalExtension
public import Mettapedia.Languages.ProcessCalculi.PolyadicPi.Bridges.RhoUnaryAuthoredExecution
public import Mettapedia.Languages.ProcessCalculi.PolyadicPi.Bridges.RhoUnaryNormalizationAgreement

/-!
# Guarded unary pi in a definitional extension of typed rho

The existing compiler emits typed core code with a live allocator. The new
syntax also gives that compiled program a name. Native rules allocate a
private binder, install a persistent input, or receive and rearm an
installed input. Their endpoints are the endpoints of the existing code
compiler and authored communication blocks.

All old equations and finite reachability are conservative. Public
may-input, may-output and existence of an infinite run agree with the
source. The observation uses source channels and the existing nominal
world, as in the core hosting theorem.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.PolyadicPi.Bridges.RhoUnaryDefinitionalExtension

open Mettapedia.OSLF.Binding
open Mettapedia.GSLT
open Mettapedia.GSLT.IndexedOperational
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.Languages.ProcessCalculi.PolyadicPi
open Mettapedia.Languages.ProcessCalculi.RhoCalculus (StructuralCongruence)
open Mettapedia.Languages.ProcessCalculi.RhoCalculus.HeaderInversion (Header)
open Mettapedia.Languages.ProcessCalculi.PiCalculus.Bridges.RhoEncodingTyping (rhoAtomicNameContext)
open RhoUnaryCode (Code)
open RhoUnaryCompiler (GuardedUnary World evalName liftWorld)
open RhoUnaryWorld (SeedWorld)
open RhoUnaryReadback (Target TargetProcess runtimeProcess Related)
open RhoUnaryExecution (allocatedWorld)
open RhoUnaryAuthoredExecution (installedRuntimeProcess persistentInvocation persistentReturn)

/-- A compiled definition keeps the code and the live allocator position. -/
inductive Term where
  | core (process : TargetProcess)
  | compiled (code : Code 0) (cursor : Nat)

def expand : Term → TargetProcess
  | .core process => process
  | .compiled code cursor => runtimeProcess code cursor

/-- The native rules specify complete blocks. In particular a restriction
advances the live seed and opens the source body at that very seed. -/
inductive PrimitiveStep : Term → Term → Prop where
  | allocate {Γ : Ctx sig} (world : World Γ 0) (body : Proc (.nm :: Γ))
      (guarded : GuardedUnary body) (seed : Nat) (before after : Code 0)
      (compiledBefore : RhoUnaryCompiler.compile world (nu body) = some before)
      (compiledAfter : RhoUnaryCompiler.compile (allocatedWorld world seed) body = some after) :
      PrimitiveStep (.compiled before seed) (.compiled after (seed + 1))
  | install {Γ : Ctx sig} (world : World Γ 0) (channel : Name Γ) (body : Proc (.nm :: Γ))
      (guarded : GuardedUnary body) (seed : Nat) (before : Code 0) (handler : Code 1)
      (compiledBefore : RhoUnaryCompiler.compile world (rep (inp1 channel body)) = some before)
      (compiledHandler : RhoUnaryCompiler.compile (liftWorld world) body = some handler) :
      PrimitiveStep (.compiled before seed)
        (.core (installedRuntimeProcess (evalName world channel) seed handler (seed + 1)))
  | receive (channel self : Nat) (body : Code 1) (datum : Nat) (frame : List Header)
      (typed : ∀ head ∈ frame, head.Typed rhoAtomicNameContext)
      (safe : ∀ head ∈ frame, head.Safe) (before after : TargetProcess)
      (sourceEquation : StructuralCongruence before.1 (persistentInvocation channel self body datum frame))
      (targetEquation : StructuralCongruence (persistentReturn channel self body datum frame) after.1) :
      PrimitiveStep (.core before) (.core after)

private theorem transGen_of_path {source target : TargetProcess}
    (path : ExecutionPath Target source target) (positive : 0 < path.length) :
    Relation.TransGen Target.Step source target := by
  induction path with
  | refl => exact False.elim (Nat.lt_irrefl 0 positive)
  | cons first rest ih =>
      cases rest with
      | refl => exact .single first.down
      | cons _ _ => exact Relation.TransGen.head first.down (ih (Nat.succ_pos _))

theorem primitive_realized {source target : Term} (step : PrimitiveStep source target) :
    Relation.TransGen Target.Step (expand source) (expand target) := by
  cases step with
  | allocate world body guarded seed before after compiledBefore compiledAfter =>
      obtain ⟨before', after', first, second, path, length⟩ :=
        RhoUnaryAuthoredExecution.private_scope_path guarded world seed
      have equalBefore : before' = before := Option.some.inj (first.symm.trans compiledBefore)
      have equalAfter : after' = after := Option.some.inj (second.symm.trans compiledAfter)
      subst before'; subst after'
      have positive : 0 < path.length := length.symm ▸ (by decide : 0 < 4)
      exact transGen_of_path path positive
  | install world channel body guarded seed before handler compiledBefore compiledHandler =>
      obtain ⟨before', handler', first, second, path, length⟩ :=
        RhoUnaryAuthoredExecution.persistent_install_path channel guarded world seed
      have equalBefore : before' = before := Option.some.inj (first.symm.trans compiledBefore)
      have equalHandler : handler' = handler := Option.some.inj (second.symm.trans compiledHandler)
      subst before'; subst handler'
      have positive : 0 < path.length := length.symm ▸ (by decide : 0 < 4)
      exact transGen_of_path path positive
  | receive channel self body datum frame typed safe before after sourceEquation targetEquation =>
      obtain ⟨path, length⟩ := RhoUnaryAuthoredExecution.persistent_path channel self body datum
        frame typed safe before after sourceEquation targetEquation
      have positive : 0 < path.length := length.symm ▸ (by decide : 0 < 2)
      exact transGen_of_path path positive

def theory : GSLT := DefinitionalExtension.withDefinitions Target expand PrimitiveStep

noncomputable def extension : DefinitionalExtension Target theory :=
  DefinitionalExtension.ofRules (base := Target) Term.core expand (fun _ => rfl)
    PrimitiveStep (fun step => primitive_realized step)

def compile {Γ : Ctx sig} (world : SeedWorld Γ) (process : Proc Γ) : Option Term :=
  (RhoUnaryCompiler.compile world.world process).map (fun code => .compiled code world.available)

/-- Every guarded-unary term has a compiled definition whose expansion is
related to the source by the existing proof for the authored runtime. -/
theorem compile_guarded {Γ : Ctx sig} (world : SeedWorld Γ)
    {process : Proc Γ} (guarded : GuardedUnary process) :
    ∃ term, compile world process = some term ∧ Related world process (expand term) := by
  obtain ⟨code, supplied⟩ := RhoUnaryCompiler.compile_guarded guarded world.world
  exact ⟨.compiled code world.available, by simp [compile, supplied],
    RhoUnaryReadback.initial_related guarded world code supplied⟩

/-- All runs of the extended target, including native block steps, reflect
to source runs with the same interpreted endpoint. -/
theorem reflect_run {Γ : Ctx sig} (world : SeedWorld Γ)
    {origin : Proc Γ} {initial final : Term} (related : Related world origin (expand initial))
    (path : theory.MultiStep initial final) :
    ∃ after, (NativeTypes.operationalTheory Γ).MultiStep origin after ∧ Related world after (expand final) :=
  (RhoUnaryOperationalNative.correspondence world).toOperationalReadback.reflectMultiStep
    related (extension.expansion.mapMultiStep path)

/-- Every finite source run is implementable from its current related
definition, retaining the real target endpoint after expansion. -/
theorem realize_run {Γ : Ctx sig} (world : SeedWorld Γ)
    {origin after : Proc Γ} {initial : Term} (related : Related world origin (expand initial))
    (path : (NativeTypes.operationalTheory Γ).MultiStep origin after) :
    ∃ final, theory.MultiStep initial final ∧ Related world after (expand final) := by
  obtain ⟨endpoint, implemented, follows⟩ :=
    (RhoUnaryOperationalNative.correspondence world).liftMultiStep related path
  obtain ⟨final, folded, expanded⟩ := extension.lift_expansion_path implemented
  refine ⟨final, folded, ?_⟩
  change Related world after (extension.expansion.mapTerm final)
  rw [expanded]
  exact follows

private theorem may_of_expansion (predicate : EquationPredicate Target.closure) (term : Term) :
    (semanticDiamond Target.closure predicate).1 (expand term) ↔
      semanticReach theory (extension.expansion.equationMap.pullback predicate) term :=
  (closure_nativeDiamond_iff Target predicate (expand term)).trans
    (extension.expansion_reachable_iff predicate term).symm

theorem may_output_iff {Γ : Ctx sig} (world : SeedWorld Γ) (channel : Var Γ .nm)
    {origin : Proc Γ} {term : Term} (related : Related world origin (expand term)) :
    (semanticDiamond (NativeTypes.operationalTheory Γ).closure
      (PublicOutputObservation.closurePredicate channel)).1 origin ↔
    semanticReach theory (extension.expansion.equationMap.pullback
      (RhoUnaryPublicObservation.targetPredicate world channel)) term :=
  (RhoUnaryOperationalNative.native_may_output_iff world channel related).trans
    (may_of_expansion (RhoUnaryPublicObservation.targetPredicate world channel) term)

theorem may_input_iff {Γ : Ctx sig} (world : SeedWorld Γ) (channel : Var Γ .nm)
    {origin : Proc Γ} {term : Term} (related : Related world origin (expand term)) :
    (semanticDiamond (NativeTypes.operationalTheory Γ).closure
      (ActiveObservation.predicate .input1 channel)).1 origin ↔
    semanticReach theory (extension.expansion.equationMap.pullback
      (RhoUnaryInputObservation.targetPredicate world channel)) term :=
  (RhoUnaryOperationalNative.native_may_input_iff world channel related).trans
    (may_of_expansion (RhoUnaryInputObservation.targetPredicate world channel) term)

theorem accessibility_iff {Γ : Ctx sig} (world : SeedWorld Γ)
    {origin : Proc Γ} {term : Term} (related : Related world origin (expand term)) :
    Acc (fun after state => (NativeTypes.operationalTheory Γ).Step state after) origin ↔
      Acc (fun after state => theory.Step state after) term := by
  obtain ⟨witness⟩ := related
  exact (RhoUnaryNormalizationAgreement.accessibility_iff witness).trans
    (DefinitionalExtension.accessibility_iff_ofRules (base := Target) Term.core expand
      (fun _ => rfl) PrimitiveStep (fun step => primitive_realized step) term).symm

/-- Fusion and definition unfolding leave the existence of an infinite
execution unchanged for compiled guarded-unary processes. -/
theorem infinite_execution_iff {Γ : Ctx sig} (world : SeedWorld Γ)
    {origin : Proc Γ} {term : Term} (related : Related world origin (expand term)) :
    (∃ execution : Nat → Proc Γ, execution 0 = origin ∧
      ∀ index, (NativeTypes.operationalTheory Γ).Step (execution index) (execution (index + 1))) ↔
    (∃ runtime : Nat → Term, runtime 0 = term ∧
      ∀ index, theory.Step (runtime index) (runtime (index + 1))) :=
  not_acc_iff_exists_descending_chain.symm.trans
    ((not_congr (accessibility_iff world related)).trans not_acc_iff_exists_descending_chain)

end Mettapedia.Languages.ProcessCalculi.PolyadicPi.Bridges.RhoUnaryDefinitionalExtension
