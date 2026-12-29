module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Determined
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# Returned variables through field telescopes

Translate indices with their original binder structure. A field
that is returned directly can be recovered after any number of
intervening binders, with the position prescribed by the specification.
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

namespace FieldIndices

open Elimination (inside under)
open AppliedFamily (field appAt)
open ConstructorLookup (pos first following)
open Mettapedia.Languages.Lean

variable {V : Type} {B : Frame (Constructor.signature Terms V)} {Ω : List (Ty H V)}

/-- The terminal expression list is the encoding of the actual
indices under all fields. This relation only concerns indices and
binder count. It makes no claim that any domain has a type. -/
inductive Indexed (is : List Spec.Expr) :
    {Γ : List (Ty H V)} → Scope B Γ → List Spec.Field → Determined.Telescope B Γ → Prop
  | result {Γ} {env : Scope B Γ} {js} :
      List.Forall₂ (fun e t => env.write e = some t) is js → Indexed is env [] (.result js)
  | add {Γ} {env : Scope B Γ} {a f fs ts} :
      Indexed is env.push fs ts → Indexed is env (f :: fs) (.add a ts)

theorem index_iff {is : List Spec.Expr} {env : Scope B Ω} {fs : List Spec.Field}
    {ts : Determined.Telescope B Ω} (encoded : Indexed is env fs ts)
    {x : Var Ω expr} {n : Nat} (name : env.Names x n) :
    ts.returns x ↔ Spec.Expr.bvar (n + fs.length) ∈ is := by
  induction encoded generalizing n with
  | result js => exact Scope.member_iff name js
  | add step ih =>
    rw [Determined.Telescope.returns,ih (Scope.later name), List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- At the binder of a field the later fields are exactly the
number of positions it will have to cross. -/
theorem first_iff {is : List Spec.Expr} {env : Scope B Ω} {fs : List Spec.Field}
    {ts : Determined.Telescope B (expr :: Ω)} (encoded : Indexed is env.push fs ts) :
    ts.returns .zero ↔ Spec.Expr.bvar fs.length ∈ is := by
  simpa only [Nat.zero_add] using index_iff encoded env.newest

/-- An arithmetic presentation of the test as a traversal under
successive binders. A proof can be dropped, every other field
occupies its own location among the result indices. -/
def Visible (is : List Spec.Expr) : List Spec.Field → Prop
  | [] => True
  | f :: fs => (f.level ≈ .zero ∨ Spec.Expr.bvar fs.length ∈ is) ∧ Visible is fs

theorem positions (is : List Spec.Expr) (fs : List Spec.Field) (start total : Nat)
    (len : total = start + fs.length) :
    ((fs.zipIdx start).all fun (f,i) =>
      decide (f.level ≈ .zero) || is.contains (.bvar (total - 1 - i))) = true ↔ Visible is fs := by
  induction fs generalizing start with
  | nil => simp [Visible]
  | cons f fs ih =>
    rw [List.zipIdx_cons,List.all_cons,Bool.and_eq_true,ih (start+1) (by simp at len; omega)]
    have slot : total - 1 - start = fs.length := by simp at len; omega
    rw [Visible,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem,slot]

theorem fields_iff (c : Spec.Constructor) :
    InductDecl.fieldsInRet c = true ↔ Visible c.ret c.fields :=
  by
    have result := positions c.ret c.fields 0 c.fields.length (Nat.zero_add _).symm
    rw [← result,InductDecl.fieldsInRet]
    simp only [List.all_eq_true,Prod.forall,Bool.or_eq_true,decide_eq_true_eq,List.contains_iff_mem]

/-- If the written indices already account for every data field,
a constructor with any number of proof fields passes that part of
the test. A term containing the field need not determine it. -/
theorem examples :
    let data : Spec.Field := ⟨.sort .zero,.sort .zero,.succ .zero,.nonrecursive⟩
    let proof : Spec.Field := ⟨.bvar 0,.bvar 0,.zero,.nonrecursive⟩
    Visible [.bvar 1] [data,proof] ∧
    ¬ Visible [.bvar 0] [data,proof] ∧
    ¬ Visible [.app (.const `succ []) (.bvar 1)] [data,proof] ∧
    Visible [.bvar 0,.bvar 1] [data,data] ∧
    ¬ Visible [.bvar 0,.bvar 0] [data,data] := by
  dsimp only [Visible]
  decide +kernel

end FieldIndices
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
