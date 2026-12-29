module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RecursorNames
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# The two scopes at a recursor motive

The parameter scope omits all earlier motives. The equation scope
contains them in the same order used to apply the recursor. Each
actual motive premise links these views.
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

namespace MotivePrefix

open Elimination (under block paramAt formerAt whereAt)
open UnseenValues (head sortAt)
open InductiveAdmission (goal)
open ContainerInstance (shift substitute)
open RecursionInstances (withMotive withFamily real symbolic supply)
open RecursionSteps (question Introduces)
open EquationSteps (wrap)
open FieldIndices.Scope (position)
open FamilyIndices (outside)
open ScopedConstructors (Width write_iff)
open MethodContext (Layout)
open MethodTargets (code HasMotive)
open MotiveTable (Table ArgsIn member later Positions)
open Introductions (Clear)
open RecursorFacts (fresh motive)
open RecursorNames (parameters)
open Mettapedia.Languages.Lean
open Spec.RecursorQuestions (Request)
open Spec.RecursorProducts (indices destination)
open Spec.Expr (forallTel)
open Spec.RecursorPrefix (afterParameters)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {A : ClosedJudgment Judged B → Prop} {hs : Facts Judged B Γ}
    {ctx : MethodSteps.State B Γ} {base live : FieldIndices.Scope B Γ}
    {params values : ArgsIn B Γ} {decl : InductDecl}
    {t w : T B Γ expr} {k : Nat} {m : T B Γ level}

/-- The arity and the type applied to the parameters, before any
motive is supplied. The universe of the arity is independent of
the universe into which elimination is requested. -/
structure Member (base : FieldIndices.Scope B Γ) (decl : InductDecl)
    (k : Nat) (t w : T B Γ expr) : Prop where
  present : k < decl.ntypes
  arity : ∃ u : VLevel, base.write (forallTel (indices decl k) (.sort u)) = some t
  subject : base.write (RecursorProducts.base decl k) = some w

/-- After k motive binders the original parameter scope still
describes every arity. The extended scope remembers the new
variables, and the recursor has been applied to all of them. -/
structure Prefix (hs : Facts Judged B Γ) (ctx : MethodSteps.State B Γ)
    (base live : FieldIndices.Scope B Γ) (params values : ArgsIn B Γ)
    (decl : InductDecl) (k : Nat) (m : T B Γ level) : Prop where
  valid : decl.Scoped
  locals : MethodContext.Local hs
  noMethods : ∀ a ∈ hs, Clear (judgment% "method") a
  table : Table hs ctx.owner params values
  length : values.length = k
  slots : Positions live 0 values
  width : Width base decl.nparams
  current : Width live (decl.nparams+k)
  gap : ScopeShift.Gap base live k 0
  args : ctx.params = parameters params
  universeAt : base.universeAt (destination decl) = m
  operators : MethodTargets.Applied live ctx.owner ctx.recursors decl (decl.nparams+k)
  types : ∀ j, j < k → HasMotive hs live ctx.owner decl k j

theorem Prefix.finish (pre : Prefix hs ctx base live params values decl decl.ntypes m) :
    MethodPass.Prefix hs ctx live live params values decl [] (ConstructorOrder.table decl) :=
  ⟨rfl,Layout.start pre.valid pre.locals pre.table pre.length pre.slots pre.current,
    MethodSlots.Table.empty pre.noMethods,pre.operators,pre.types⟩

theorem Prefix.enter (pre : Prefix hs ctx base live params values decl k m)
    (entry : Member base decl k t w) :
    Prefix (withMotive hs ctx.owner (position k) ctx.params t w) ctx.enter
      (outside base) live.push (later params) (later values ++ [.var .zero]) decl (k+1) (under m) := by
  refine ⟨pre.valid,RecursorNames.locally pre.locals pre.args t w k,
    RecursorNames.invisible pre.noMethods _ _ _ _ _,?_,?_,pre.slots.add,
    pre.width.outside,pre.current.push,MethodTransport.enter pre.gap,?_,?_,pre.operators.enter,?_⟩
  · have all := RecursorNames.table pre.table pre.args t w
    rw [pre.length] at all
    exact all
  · simp only [later,List.length_append,List.length_map,List.length_singleton,pre.length]
  · change reopenUnder expr ctx.params = _
    rw [pre.args,RecursorNames.reopen]
  · change under (base.universeAt _) = _
    rw [pre.universeAt]
  · intro j known
    by_cases earlier : j < k
    · exact (pre.types j earlier).enter _
    have eq : j = k := by omega
    subst j
    obtain ⟨u,tel⟩ := entry.arity
    refine ⟨u,under t,reopenUnder expr (symbolic ctx.params (position k)),under w,.var .zero,
      ?_,MethodTargets.shifted ((pre.gap.write _).trans tel),
      MethodTargets.shifted ((pre.gap.write _).trans entry.subject)⟩
    change motive (member (under ctx.owner) k) _ _ _ _ ∈ _
    rw [← MotiveTable.after_member]
    exact List.mem_cons_self

theorem Prefix.named (pre : Prefix hs ctx base live params values decl k m) (d : T B Γ head) :
    Prefix (fresh d :: hs) ctx base live params values decl k m := by
  refine ⟨pre.valid,RecursorNames.named pre.locals _,?_,pre.table.named _,pre.length,
    pre.slots,pre.width,pre.current,pre.gap,pre.args,pre.universeAt,pre.operators,?_⟩
  · intro _ occurs
    rcases List.mem_cons.mp occurs with rfl | old
    · nofun
    · exact pre.noMethods _ old
  · intro j before
    obtain ⟨u,x,f,s,q,known,tel,arg⟩ := pre.types j before
    exact ⟨u,x,f,s,q,List.mem_cons_of_mem _ known,tel,arg⟩

theorem Prefix.enter_named (pre : Prefix hs ctx base live params values decl k m)
    (entry : Member base decl k t (real ctx.owner (position k) ctx.params)) :
    Prefix (withFamily hs ctx.owner (position k) ctx.params t) ctx.enter
      (outside base) live.push (later params) (later values ++ [.var .zero]) decl (k+1) (under m) :=
  (pre.enter entry).named _


variable [DecidableEq V] (lib : MethodContext.Library A)
    (pre : Prefix hs ctx base live params values decl k m)
include lib pre

theorem motive_at (entry : Member base decl k t w) (a : T B Γ expr) :
    From A ⟨Γ,hs,MotiveTelescope.ask t w w (sortAt noSorts (under m)) a⟩ ↔
      live.write ((decl.motiveType k).liftN k) = some a := by
  obtain ⟨u,tel⟩ := entry.arity
  have computed := EveryProduct.agrees (fun j h => (lib.separate j h).every)
    (fun j h => (pre.locals.separate j h).every) (indices decl k)
    (.universeOf (destination decl)) tel entry.subject entry.subject a
  rw [EveryProduct.answer,pre.universeAt,RecursorProducts.motive] at computed
  rw [pre.gap.write]
  exact computed

/-- An unrelated method in the context cannot stand in for the
next motive. Freshness of the type former is a separate premise
at a public member. -/
theorem introduce (entry : Member base decl k t w)
    (b : T B (head :: expr :: Γ) block) (d : T B (expr :: Γ) block)
    (localFacts : Facts Judged B (expr :: Γ)) (r : Request)
    (out : EquationSteps.Equation B Γ)
    (more : ∀ inner, From A ⟨expr :: Γ,localFacts,
      question ctx.enter (under m) (position (k+1)) (supply b ctx.params (position k))
        (under (substitute d w)) (code ctx.enter r) inner⟩ ↔
      MethodRows.Permits ctx.enter (ConstructorOrder.table decl) ∧
        EquationRendering.Writes live.push (afterParameters decl (k+1) r) inner) :
    Introduces A hs ctx m (position k) t w b d (code ctx r) localFacts out ↔
      MethodRows.Permits ctx (ConstructorOrder.table decl) ∧
        EquationRendering.Writes live (afterParameters decl k r) out := by
  obtain ⟨n,domain⟩ := Option.isSome_iff_exists.mp
    ((write_iff pre.width _).mpr (pre.valid.motiveType k))
  have written : live.write ((decl.motiveType k).liftN k) = some n := (pre.gap.write _).trans domain
  rw [RecursorPrefix.bind_motive entry.present,EquationRendering.abstract_iff written,MethodRows.permits_enter]
  unfold Introduces
  rw [MethodTargets.code_enter,MethodContext.under_position]
  constructor
  · rintro ⟨a,inner,hit,mot,answer⟩
    cases Option.some.inj (written.symm.trans ((motive_at lib pre entry a).mp mot))
    obtain ⟨allowed,known⟩ := (more _).mp answer
    exact ⟨allowed,inner,hit,known⟩
  · rintro ⟨allowed,inner,hit,answer⟩
    exact ⟨n,inner,hit,(motive_at lib pre entry n).mpr written,(more _).mpr ⟨allowed,answer⟩⟩

end MotivePrefix
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
