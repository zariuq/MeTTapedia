module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotivePass
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Recursor questions from the outermost parameter

Each parameter enters the open recursor and the family's shared
spine. The motives follow in family order. The constructors then
supply the hypotheses needed to read the requested result.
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
open UnseenValues (expr level sameLevel sameLevelAt zeroAt)
open scoped UnseenValues
open Ordinary (From from_iff)
open EquationPermission (elimination large small unbounded withK inferred)
open ConstructorLookup (seqTy eta)
open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec

namespace RecursorParameters

open Elimination (under block paramAt)
open UnseenValues (head)
open ContainerInstance (shift)
open RecursionSteps (parameter question)
open ConstructorLookup (first)
open MethodTargets (code)
open MethodRows (Permits)
open EquationRendering (Writes)
open MotiveTable (ArgsIn later)
open ScopedConstructors (Width)
open RecursorNames (parameters)
open Introductions (Clear)
open Mettapedia.Languages.Lean
open Spec.RecursorQuestions (Request)
open Spec.RecursorPrefix (fromParameter)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}

/-- Entry into the motives is possible only when the declaration
has no remaining parameters. The arities at a parameter use the
same newly bound name in both views. -/
inductive Aligned (decl : InductDecl) :
    {Γ : List (Ty H V)} → Facts Judged B Γ → MethodSteps.State B Γ →
      FieldIndices.Scope B Γ → ArgsIn B Γ → Nat →
        T B (head :: Γ) block → T B Γ block → Prop
  | motives {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {ctx : MethodSteps.State B Γ}
      {env : FieldIndices.Scope B Γ} {params : ArgsIn B Γ}
      {b : T B (head :: Γ) block} {d : T B Γ block} :
      MotivePass.Aligned decl hs ctx env env params 0 b d →
      Aligned decl hs ctx env params decl.nparams b d
  | param {Γ : List (Ty H V)} {hs : Facts Judged B Γ} {ctx : MethodSteps.State B Γ}
      {env : FieldIndices.Scope B Γ} {params : ArgsIn B Γ} {i : Nat}
      {x : Spec.Expr} {t : T B Γ expr} {b : T B (head :: expr :: Γ) block}
      {d : T B (expr :: Γ) block} :
      decl.params[i]? = some x → env.write (decl.toRec x) = some t →
      Aligned decl (FamilyFormation.below expr hs) (parameter ctx) env.push
        (later params ++ [.var .zero]) (i+1) b d →
      Aligned decl hs ctx env params i (paramAt noSorts (shift head t) (swapFirst b))
        (paramAt noSorts t d)

structure Prefix {Γ : List (Ty H V)} (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ)
    (env : FieldIndices.Scope B Γ) (params : ArgsIn B Γ) (decl : InductDecl)
    (i : Nat) (m : T B Γ level) : Prop where
  valid : decl.Scoped
  locals : MethodContext.Local hs
  separate : ∀ a ∈ hs, Clear (judgment% "motive") a ∧ Clear (judgment% "method") a
  width : Width env i
  args : ctx.params = parameters params
  universeAt : env.universeAt (RecursorProducts.destination decl) = m
  operators : MethodTargets.Applied env ctx.owner ctx.recursors decl i

variable {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {env : FieldIndices.Scope B Γ}
    {params : ArgsIn B Γ} {decl : InductDecl} {i : Nat} {m : T B Γ level}
    {b : T B (head :: Γ) block} {d : T B Γ block} {r : Request}

theorem Prefix.finish (pre : Prefix hs ctx env params decl decl.nparams m) :
    MotivePrefix.Prefix hs ctx env env params [] decl 0 m := by
  have roles : RecursorFacts.Scoped hs :=
    ⟨fun _ => none,fun j h => .other (pre.separate j h).1 (pre.separate j h).2⟩
  exact ⟨pre.valid,pre.locals,fun j h => (pre.separate j h).2,
    MotiveTable.Table.empty roles (fun j h => (pre.separate j h).1),rfl,
    MotiveTable.Positions.start,pre.width,pre.width,MethodTransport.initial _,pre.args,
    pre.universeAt,pre.operators,fun _ lt => (Nat.not_lt_zero _ lt).elim⟩

theorem Prefix.enter (pre : Prefix hs ctx env params decl i m) :
    Prefix (FamilyFormation.below expr hs) (parameter ctx) env.push
      (later params ++ [.var .zero]) decl (i+1) (under m) := by
  refine ⟨pre.valid,pre.locals.weaken,?_,pre.width.push,?_,?_,pre.operators.enter⟩
  · intro j h
    obtain ⟨prior,found,rfl⟩ := List.mem_map.mp h
    exact pre.separate _ found
  · change MethodInstances.supplied ctx.params = _
    rw [pre.args,RecursorNames.append]
  · change under (env.universeAt _) = _
    rw [pre.universeAt]

theorem permits_parameter (ctx : MethodSteps.State B Γ) (decl : InductDecl) :
    Permits ctx (ConstructorOrder.table decl) ↔
      Permits (parameter ctx) (ConstructorOrder.table decl) :=
  MethodRows.permits_enter ctx _

variable [DecidableEq V] (lib : MethodContext.Library A)
include lib

theorem agrees (valid : r.valid decl)
    (pre : Prefix hs ctx env params decl i m)
    (rows : Aligned decl hs ctx env params i b d)
    (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m first b d (code ctx r) out⟩ ↔
      Permits ctx (ConstructorOrder.table decl) ∧ Writes env (fromParameter decl i r) out := by
  have clean := fun j h => (lib.separate j h).recursion
  induction rows with
  | motives endRows =>
    rw [RecursorPrefix.begin_motives]
    exact MotivePass.agrees lib valid pre.finish endRows out
  | @param _ _ state _ _ _ _ _ _ _ hit written _ ih =>
    rw [RecursionSteps.at_parameter clean (fun j h => (pre.locals.separate j h).recursion),
      RecursionSteps.code_parameter,RecursorPrefix.bind_parameter hit,
      EquationRendering.abstract_iff written,permits_parameter]
    simp only [ih pre.enter]
    constructor
    · rintro ⟨inner,same,permits,answer⟩
      exact ⟨permits,inner,same,answer⟩
    · rintro ⟨permits,inner,same,answer⟩
      exact ⟨inner,same,permits,answer⟩

theorem whole (valid : r.valid decl) (pre : Prefix hs ctx env [] decl 0 m)
    (rows : Aligned decl hs ctx env [] 0 b d) (out : EquationSteps.Equation B Γ) :
    From A ⟨Γ,hs,question ctx m first b d (code ctx r) out⟩ ↔
      Permits ctx (ConstructorOrder.table decl) ∧ Writes env (RecursorQuestions.answered decl r) out := by
  rw [agrees lib valid pre rows,RecursorPrefix.complete]

/-- At a valid member or constructor the entire telescope has
a unique output if and only if the feature flag licenses every
recursive field. -/
theorem determined (valid : r.valid decl) (pre : Prefix hs ctx env [] decl 0 m)
    (rows : Aligned decl hs ctx env [] 0 b d) :
    (∃! out, From A ⟨Γ,hs,question ctx m first b d (code ctx r) out⟩) ↔
      Permits ctx (ConstructorOrder.table decl) := by
  obtain ⟨out,ready,unique⟩ := MethodPass.writable (RecursorQuestions.closed pre.valid valid) pre.width
  constructor
  · rintro ⟨other,hit,_⟩
    exact ((whole lib valid pre rows other).mp hit).1
  · intro authorized
    exact ⟨out,(whole lib valid pre rows out).mpr ⟨authorized,ready⟩,
      fun other proof => unique other ((whole lib valid pre rows other).mp proof).2⟩

theorem changed (valid : r.valid decl) (pre : Prefix hs ctx env [] decl 0 m)
    (rows : Aligned decl hs ctx env [] 0 b d)
    {out other : EquationSteps.Equation B Γ}
    (hit : From A ⟨Γ,hs,question ctx m first b d (code ctx r) out⟩)
    (different : other ≠ out) :
    ¬ From A ⟨Γ,hs,question ctx m first b d (code ctx r) other⟩ := by
  intro altered
  have both := whole lib valid pre rows
  exact different ((((both _).mp hit).2.iff other).mp ((both _).mp altered).2)

end RecursorParameters
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
