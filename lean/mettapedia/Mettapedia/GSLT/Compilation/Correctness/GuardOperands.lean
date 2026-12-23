module

public import Mettapedia.GSLT.Compilation.Correctness.DependentBranches
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedSubstitution

/-!
# Opening a structural test at an actual assignment

A written application consumes a binder when the function supplied
at that position is an abstraction. The argument can then disappear
or be copied. Test the resulting object. Testing the syntax of a
pending application would count even discarded arguments as uses.

No equation of the object language participates in this operation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
variable {ds : Signature} {n m : Nat}

namespace Guard

def consume (f x : Term n) : Term n :=
  match f with
  | .lam b => inst0 x b
  | b => .app b x

/-- Traverse the written expression, never an arbitrary rewriting
relation on its values. Each formal receives its full argument spine. -/
def operand : {m n : Nat} → Assignment m n → Term m → Term n
  | _,_,σ,.app f x => consume (operand σ f) (operand σ x)
  | _,_,σ,.lam b => .lam (operand (liftSub σ) b)
  | _,_,σ,t => subst σ t
termination_by structural _ _ _ p => p

theorem consumed (f x : Term n) :
    Conv Tower.rules.headEq (.app f x) (consume f x) Tower.rules.computation := by
  cases f <;> first | exact .refl _ | exact .rel _ _ (.betaPi _ _)

theorem compatible (σ : Assignment m n) (p : Term m) :
    Conv Tower.rules.headEq (subst σ p) (operand σ p) Tower.rules.computation := by
  induction p generalizing n with
  | app f x left right =>
    exact .trans _ _ _ (Conv.congApp (left σ) (right σ)) (consumed _ _)
  | lam b ih => exact Conv.congLam (ih (liftSub σ))
  | _ => exact .refl _

def instanceAt (σ : Assignment m n) : Goal ds m → Goal ds n
  | .absent x t => .absent (x.atSub σ) ⟨subst σ t.type,operand σ t.value⟩
  | .apart a x y => .apart (subst σ a) (operand σ x) (operand σ y)
  | g => g.atSub σ

/-- Keep the syntactic formation requirements of the original
application as well as those of the terms actually compared. -/
def ask (g : Goal ds m) : Branch ds m := fun σ Γ hs =>
  let q : Sequent ds := ⟨_,Γ,hs,instanceAt σ g⟩
  let extra := match g with
    | .absent .. | .apart .. => (Sequent.mk _ Γ hs (g.atSub σ)).requirements
    | _ => []
  ⟨q.requirements ++ extra,[q],[]⟩

theorem unused (x a : Term n) : consume (.lam (rename wk a)) x = a :=
  inst0_rename_wk x a

theorem kept (x : Term n) : consume (.lam (.var 0)) x = x := rfl

theorem constant_images (a x y : Term n) :
    consume (.lam (rename wk a)) x = consume (.lam (rename wk a)) y := by
  rw [unused,unused]

end Guard

#print axioms Guard.compatible

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion
