module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.MotiveTable
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Moving a field into the scope of its constructor argument

The higher-order family under a fresh argument is the rendering of
the field with one gap in every domain and in its indices. The two
newest names have different roles and must be exchanged explicitly.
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

namespace TelescopeMove

open Elimination (under)
open ContainerInstance (shift)
open UnseenValues (head)
open AppliedFamily (field appAt)
open ParametricSource (ParameterTerms)
open AtMotive (along)
open Determined (Telescope)
open RecursiveArguments (family)
open ScopedConstructors (arguments product)
open ScopeShift (Gap)
open FamilyIndices (R move outside)
open FieldIndices (Scope)
open Mettapedia.Languages.Lean
open Spec.Expr (liftTel)

variable {V : Type} {B : Frame (Constructor.signature Terms V)}
  {Γ Δ : List (Ty H V)} {env before after : Scope B Γ}

noncomputable def act : {Ω Ξ : List (Ty H V)} →
    R B Ω Ξ → Telescope B Ω → Telescope B Ξ
  | _,_,ρ,.result xs => .result (xs.map (rename ρ))
  | _,_,ρ,.add w rest => .add (rename ρ w) (act (liftRen ρ [expr]) rest)

theorem args (ρ : R B Γ Δ) (xs : List Spec.Expr) :
    arguments (move ρ env) xs = (arguments env xs).map (fun ts => ts.map (rename ρ)) := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    rw [arguments,arguments,FamilyIndices.natural,ih]
    cases env.write a <;> cases arguments env xs <;> rfl

theorem natural (ρ : R B Γ Δ) (ws is : List Spec.Expr) :
    product is (move ρ env) ws = (product is env ws).map (act ρ) := by
  induction ws generalizing Γ Δ with
  | nil => rw [product,product,args]; cases arguments env is <;> rfl
  | cons w ws ih =>
    rw [product,product,FamilyIndices.natural,← FamilyIndices.push,ih]
    cases env.write w <;> cases product is env.push ws <;> rfl

theorem slot_args {m k : Nat} (gap : Gap before after m k) (is : List Spec.Expr) :
    arguments after (is.map fun z => z.liftN m k) = arguments before is := by
  induction is with
  | nil => rfl
  | cons z zs ih =>
    rw [List.map_cons,arguments,arguments,gap.write,ih]

theorem slot {m k : Nat} (gap : Gap before after m k) (ws is : List Spec.Expr) :
    product (is.map fun z => z.liftN m (k+ws.length)) after (liftTel m k ws) =
      product is before ws := by
  induction ws generalizing Γ k with
  | nil => rw [liftTel,product,product,List.length_nil,Nat.add_zero,slot_args gap]
  | cons w ws ih =>
    rw [liftTel,product,product,gap.write,List.length_cons,
      show k+(ws.length+1) = k+1+ws.length by omega,ih gap.push]

noncomputable def raise (ts : Telescope B Γ) := act (Ξ := expr :: Γ) (fun _ x => .succ x) ts

/-- Move a field under its own binder. No type in its description
may come to refer to that field. -/
theorem push (env : Scope B Γ) (ws is : List Spec.Expr) :
    product (is.map fun z => z.liftN 1 ws.length) env.push (liftTel 1 0 ws) =
      (product is env ws).map raise := by
  have inserted := slot (ScopeShift.one env) ws is
  rw [Nat.zero_add] at inserted
  exact inserted.trans (natural _ _ _)

section Binding

variable {S : Signature} {Ω Ξ : Ctx S} {k a s : S.Srt}

theorem exchanged (ρ : Ren S Ω Ξ) (t : Term S (a :: k :: Ω) s) :
    rename (liftRen (liftRen ρ [a]) [k]) (swapFirst t) =
      swapFirst (rename (liftRen (liftRen ρ [k]) [a]) t) := by
  simp only [swapFirst,rename_comp]
  refine congrArg (fun r => rename r t) ?_
  funext u v
  match v with
  | .zero | .succ .zero | .succ (.succ _) => rfl

end Binding

theorem reopened {a k : Ty H V} (ρ : R B Γ Δ) (f : T B (a :: Γ) expr) :
    rename (liftRen (liftRen ρ [k]) [a]) (reopenUnder k f) =
      reopenUnder k (rename (liftRen ρ [a]) f) := by
  simp only [reopenUnder,rename_comp]
  refine congrArg (fun r => rename r f) ?_
  funext u v
  cases v <;> rfl

theorem spine (ρ : R B Γ Δ) (f : T B (head :: Γ) expr) (args : List (T B Γ expr)) :
    rename (liftRen ρ [head]) (along f args) =
      along (rename (liftRen ρ [head]) f) (args.map (rename ρ)) := by
  induction args using List.reverseRecOn with
  | nil => rfl
  | append_singleton ys a ih =>
    rw [AtMotive.last,List.map_append,List.map_singleton,AtMotive.last]
    change appAt noSorts (rename (liftRen ρ [head]) (along f ys))
      (rename (liftRen ρ [head]) (shift head a)) = _
    rw [ih]
    simp only [shift,weaken,rename_comp]
    rfl

theorem move_family (ρ : R B Γ Δ) (ts : Telescope B Γ) (f : T B (head :: Γ) expr) :
    rename (liftRen ρ [head]) (family ts f) =
      family (act ρ ts) (rename (liftRen ρ [head]) f) := by
  induction ts generalizing Δ with
  | result args => exact spine _ _ _
  | add w rest ih =>
    change field (rename (liftRen ρ [head]) (shift head w))
      (rename (liftRen (liftRen ρ [head]) [expr]) (swapFirst (family rest (reopenUnder expr f)))) = _
    rw [exchanged,ih,reopened,act,family]
    simp only [shift,weaken,rename_comp]
    rfl

theorem raise_family (ts : Telescope B Γ) (f : T B (head :: Γ) expr) :
    reopenUnder expr (family ts f) = family (raise ts) (reopenUnder expr f) :=
  move_family _ ts f

end TelescopeMove
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
