module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScopeShift
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Applications and lifted arguments of open expressions

A solution below a fresh variable can represent an old expression only when its spelling weakens from the old scope. Application exposes both constituent spellings.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.ModuleSource hiding Expr Theory
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open FamilyFormation
open FamilyFormation.WrittenOut hiding J Terms image
open Articles (Terms Judged J image)
open UnseenValues (expr level)
open FieldIndices (Scope)
open Elimination (under)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

namespace ArithmeticContext

open AppliedFamily (appAt)
open Spec (Expr)

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}
  {f x : Expr} {a b : T B Ω expr} {env : Scope B Ω}

noncomputable section

theorem app (fwrite : env.write f = some a) (xwrite : env.write x = some b) :
    env.write (.app f x) = some (appAt noSorts a b) := by
  rw [Scope.write,fwrite,xwrite]
  rfl

theorem recover (found : env.write (.app f x) = some a) :
    ∃ r s, env.write f = some r ∧ env.write x = some s ∧ a = appAt noSorts r s := by
  rw [Scope.write] at found
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at found
  obtain ⟨_,wf,_,wx,result⟩ := found
  exact ⟨_,_,wf,wx,(Option.some.inj result).symm⟩

theorem lift (mapped : env.write f = some a) :
    env.push.write f.lift = some (under a) := by
  rw [ScopeShift.push_write,mapped]
  rfl

theorem written_before {u : T B (expr :: Ω) expr} (found : env.push.write x.lift = some u) :
    ∃ a, env.write x = some a ∧ u = under a := by
  rw [ScopeShift.push_write] at found
  cases h : env.write x with
  | none => rw [h] at found; cases found
  | some a =>
    rw [h] at found
    exact ⟨_,rfl,(Option.some.inj found).symm⟩

theorem lifted_iff {u : T B (expr :: Ω) expr} :
    env.push.write x.lift = some u ↔ ∃ a, env.write x = some a ∧ u = under a := by
  refine ⟨written_before,?_⟩
  rintro ⟨_,mapped,rfl⟩
  exact lift mapped

end

end ArithmeticContext
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
