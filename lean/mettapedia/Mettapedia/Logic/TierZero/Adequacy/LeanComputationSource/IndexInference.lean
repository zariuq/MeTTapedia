module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RevisedInference
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.PublicReconstruction

/-!
# A sufficient syntax test for dependent indices

Application to each argument instantiates the remainder of the
telescope. A recursive field is inspected under the fields before
it and its own function arguments. The last occurrence is inspected
under every field. The test only compares inferred types, so it
does not require a principle of uniqueness of typing.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean
open Spec
open Revision (Theory familyJ)
open ConstructorFormation (Arguments FieldArgs Indices)
open FamilyAssignment (headers)
open FamilyReading (HasIndices)

namespace IndexInference

def arguments (t : Theory) (U fuel : Nat) (Γ : List Expr) : List Expr → List Expr → Bool
  | [],[] => true
  | x :: xs,A :: ds =>
    RevisedInference.available t.revision x &&
    decide (infer true t.visible U .safe fuel (Γ.map LocalDecl.cdecl) x = some A) &&
    arguments t U fuel Γ xs (Expr.instTel x 0 ds)
  | _,_ => false

def localField (t : Theory) (d : InductDecl) (fuel k : Nat) (Γ : List Expr) (f : Spec.Field) :=
  match f.kind with
  | .nonrecursive => true
  | .recursive xs i is => arguments t d.uvars fuel (xs.reverse ++ Γ) is
      (Expr.liftTel (k + xs.length) 0 (d.indicesOf i))

def fields (t : Theory) (d : InductDecl) (fuel : Nat) : Nat → List Expr → List Spec.Field → Bool
  | _,_,[] => true
  | k,Γ,f::fs => localField t d fuel k Γ f && fields t d fuel (k+1) (f.type :: Γ) fs

def row (t : Theory) (d : InductDecl) (fuel : Nat) (j : Nat) (c : Constructor) :=
  fields t d fuel 0 d.params.reverse c.fields &&
  arguments t d.uvars fuel ((c.fields.map Spec.Field.type).reverse ++ d.params.reverse) c.ret
    (Expr.liftTel c.fields.length 0 (d.indicesOf j))

def whole (t : Theory) (d : InductDecl) (fuel : Nat) :=
  d.ctors.all fun p => row (headers t d) d fuel p.1 p.2

variable {t : Theory} {U fuel k j : Nat} {Γ xs ds : List Expr} {d : InductDecl}
    {f : Spec.Field} {fs : List Spec.Field} {c : Constructor}

theorem applied (ok : arguments t U fuel Γ xs ds = true) :
    (familyJ t .safe).ArgsWF U Γ xs ds := by
  induction xs generalizing ds with
  | nil => cases ds with
    | nil => trivial
    | cons => cases ok
  | cons x xs ih =>
    cases ds with
    | nil => cases ok
    | cons A ds =>
      simp only [arguments,Bool.and_eq_true,decide_eq_true_eq] at ok
      exact ⟨RevisedInference.sound ok.1.1 ok.1.2,ih ok.2⟩

theorem recursive (ok : localField t d fuel k Γ f = true) : FieldArgs t d k Γ f := by
  unfold localField at ok
  unfold FieldArgs
  cases shape : f.kind with
  | nonrecursive => trivial
  | recursive =>
    rw [shape] at ok
    exact applied ok

theorem internal (ok : fields t d fuel k Γ fs = true) : Arguments t d k Γ fs := by
  induction fs generalizing k Γ with
  | nil => trivial
  | cons _ _ ih =>
    have pair := Bool.and_eq_true_iff.mp ok
    exact ⟨recursive pair.1,ih pair.2⟩

theorem verified (ok : row t d fuel j c = true) : Indices t d j c := by
  obtain ⟨inside,last⟩ := Bool.and_eq_true_iff.mp ok
  exact ⟨internal inside,applied last⟩

theorem sound (ok : whole t d fuel = true) : HasIndices t d :=
  fun p m => verified (List.all_eq_true.mp ok p m)

end IndexInference
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
