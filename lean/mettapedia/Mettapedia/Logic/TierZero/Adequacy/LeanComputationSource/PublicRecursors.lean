module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FieldViews
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Public names in a mutual declaration

Ordinary type and constructor names are supplied from the two
positions in the declaration, applied to all its parameters.
The constructor is then moved across precisely the motive binders.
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

namespace PublicRecursors

open Elimination (under)
open ContainerInstance (shift applyArgs substitute)
open UnseenValues (head const)
open FamilyIndices (outside)
open FieldIndices (Scope)
open FieldIndices.Scope (position)
open MotiveTable (member later ArgsIn Positions)
open RecursorNames (parameters)
open ScopedConstructors (arguments)
open RecursionInstances (real)
open CopiedConstructors (nameAt)
open Mettapedia.Languages.Lean
open Spec.Expr (appN bvarsFrom instL_appN map_instL_bvarsFrom)
open Spec.RecursorProducts (base)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
    {Γ : List (Ty H V)} {env live : Scope B Γ} {d : InductDecl}
    {ctx : MethodSteps.State B Γ} {ps : ArgsIn B Γ}
    {j i : Nat} {c : Spec.Constructor}

def levels (d : InductDecl) := (VLevel.params d.uvars).map (VLevel.inst d.blockLevels)

/-- Internal references under the recursor level parameters. For
a nested subject the name belongs to an earlier container, and
must not be reconstructed from the current block. -/
structure Named (env : Scope B Γ) (d : InductDecl) (owner : T B Γ head) : Prop where
  type : ∀ j, j < d.ntypes → d.containerOf j = none →
    env.constantAt (d.typeName j) (levels d) = member owner j
  ctor : ∀ j i c, ⟨j,i,c⟩ ∈ ConstructorOrder.table d → d.containerOf j = none →
    env.constantAt c.name (levels d) = nameAt noSorts owner (position j) (position i)

theorem Named.shifted {owner : T B Γ head} (known : Named env d owner)
    (env' : Scope B (expr :: Γ))
    (same : ∀ n us, env'.constantAt n us = under (env.constantAt n us)) :
    Named env' d (under owner) where
  type := by
    intro k found ordinary
    rw [same,known.type _ found ordinary,MotiveTable.after_member]
  ctor := by
    intro k m c found ordinary
    rw [same,known.ctor _ _ _ found ordinary]
    change nameAt noSorts (under owner) (under (position k)) (under (position m)) = _
    rw [MethodContext.under_position,MethodContext.under_position]

theorem Named.push {owner : T B Γ head} (known : Named env d owner) :
    Named env.push d (under owner) :=
  known.shifted _ (fun _ _ => rfl)

theorem Named.outside {owner : T B Γ head} (known : Named env d owner) :
    Named (outside env) d (under owner) :=
  known.shifted _ (fun _ _ => rfl)

/-- Reading the telescope in increasing position reads variables
in decreasing order. The empty family of parameters is allowed. -/
theorem supplied {n : Nat} (slots : Positions env n ps) :
    arguments env (bvarsFrom n ps.length) = some ps := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have first := slots (i := 0) (p := p) (by rfl)
    rw [List.length_cons,Nat.add_sub_cancel,Nat.sub_zero] at first
    have remain : Positions env n ps := by
      intro i v h
      have older := slots (i := i+1) (p := v) (by simpa using h)
      rw [List.length_cons,Nat.add_sub_cancel] at older
      rw [show ps.length - 1 - i = ps.length - (i+1) by omega]
      exact older
    rw [List.length_cons,Spec.Expr.bvarsFrom_succ,arguments,first,ih remain]
    rfl

theorem type_at (known : Named env d ctx.owner) (ordinary : d.containerOf j = none)
    (hit : j < d.ntypes) (size : ps.length = d.nparams)
    (slots : Positions env 0 ps) (args : ctx.params = parameters ps) :
    env.write (base d j) = some (real ctx.owner (position j) ctx.params) := by
  have passed := supplied slots
  rw [size] at passed
  rw [args,RecursorNames.real_member,base,InductDecl.typeApp,ordinary]
  simp only [List.append_nil,InductDecl.toRec,instL_appN,map_instL_bvarsFrom]
  exact FamilyViews.write_spine
    (congrArg (fun h => some (const h)) (known.type j hit ordinary)) passed

theorem constructor_at (known : Named env d ctx.owner) (ordinary : d.containerOf j = none)
    (hit : ⟨j,i,c⟩ ∈ ConstructorOrder.table d) (size : ps.length = d.nparams)
    (slots : Positions env 0 ps) (args : ctx.params = parameters ps)
    (gap : ScopeShift.Gap env live d.ntypes 0) :
    live.write (FieldPrefix.constructor d j c d.ntypes 0) =
      some (ctx.original (position j) (position i)) := by
  have move := MethodTransport.constructor_gap (j := j) (decl := d) (block := 0) (c := c) gap
  rw [Nat.zero_add] at move
  have passed := supplied slots
  rw [size] at passed
  rw [move,MethodSteps.State.original,args,RecursorNames.apply_head,FieldPrefix.constructor,
    InductDecl.ctorApp,ordinary]
  simp only [Nat.zero_add,Spec.Expr.bvarsFrom_zero,List.append_nil,InductDecl.toRec,
    instL_appN,map_instL_bvarsFrom]
  exact FamilyViews.write_spine
    (congrArg (fun h => some (const h)) (known.ctor j i c hit ordinary)) passed

end PublicRecursors
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
