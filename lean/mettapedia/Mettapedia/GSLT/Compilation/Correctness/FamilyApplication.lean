module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyReadings

/-!
# Supplying a dependent unknown beneath another binder

The unknown takes one explicit argument. At a use below a binder the
argument may refer to that binder or only to the caller. Substitution
into the first case composes. In the second case the application can
be made outside the binder and the result weakened. Keeping the
explicit argument bound instead requires lifting beneath it.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.OSLF.Binding
open Mettapedia.OSLF.Binding.ContextualAssignment (joinSub)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (unit)
open ParametricSource (ParameterTerms)

variable {H : Sorts} {V : Type} {cs : Schemes H Constructor}
  {B : Frame (Constructor.signature cs V)} {Γ : List (Ty H V)} {a b k : Ty H V}

def writtenUnderAt (x : Term (ParameterTerms cs B) (k :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: Γ) b) : Term (ParameterTerms cs B) (k :: Γ) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) x .nil))
    (GuardedPremises.liftCaller [k] (unit (Δ := Γ) B)))
    (show Term (ParameterTerms cs B) ([a] ++ Γ) b from t)

/-- Supplying the enclosing binder before or after a use gives the
same term, including when its value is open in the caller. -/
theorem supply_writtenUnderAt (x : Term (ParameterTerms cs B) (k :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: Γ) b) (value : Term (ParameterTerms cs B) Γ k) :
    inst (S := ParameterTerms cs B) (writtenUnderAt x t) value =
      inst (S := ParameterTerms cs B) t (inst (S := ParameterTerms cs B) x value) := by
  unfold writtenUnderAt inst
  rw [bind_comp]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext s v
  cases v <;> rfl

theorem writtenUnderAt_weaken (k : Ty H V) (x : Term (ParameterTerms cs B) Γ a)
    (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    writtenUnderAt (k := k) (weaken (S := ParameterTerms cs B) x) t =
      weaken (S := ParameterTerms cs B) (inst (S := ParameterTerms cs B) t x) := by
  unfold writtenUnderAt weaken inst
  rw [rename_bind]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext s v
  cases v <;> rfl

/-- Reopen the distinguished variable of the unknown beneath one extra
binder. The new binder sits between that variable and the caller. -/
def reopenUnder (k : Ty H V) (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    Term (ParameterTerms cs B) (a :: k :: Γ) b :=
  rename (S := ParameterTerms cs B) (liftRen (fun _ x => .succ x) [a]) t

def writtenUnderVar (k : Ty H V) (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    Term (ParameterTerms cs B) (a :: k :: Γ) b :=
  Mettapedia.OSLF.Binding.bind (joinSub (dependencies := [a])
    (argsToSub (S := ParameterTerms cs B) (bs := [a]) (.cons (bs := []) (.var .zero) .nil))
    (GuardedPremises.liftCaller [a] (GuardedPremises.liftCaller [k] (unit (Δ := Γ) B))))
    (show Term (ParameterTerms cs B) ([a] ++ Γ) b from t)

theorem writtenUnderVar_eq (k : Ty H V) (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    writtenUnderVar k t = reopenUnder k t := by
  unfold writtenUnderVar reopenUnder
  refine Eq.trans ?_ (bind_var_eq_rename _ _)
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext s v
  cases v <;> rfl

theorem fill_reopened (x : Term (ParameterTerms cs B) (k :: Γ) a)
    (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    inst (S := ParameterTerms cs B) (reopenUnder k t) x = writtenUnderAt x t := by
  unfold inst reopenUnder writtenUnderAt
  rw [bind_rename]
  refine congrArg (fun σ => Mettapedia.OSLF.Binding.bind σ t) ?_
  funext s v
  cases v <;> rfl

theorem fill_shifted (k : Ty H V) (x : Term (ParameterTerms cs B) Γ a)
    (t : Term (ParameterTerms cs B) (a :: Γ) b) :
    inst (S := ParameterTerms cs B) (reopenUnder k t) (weaken (S := ParameterTerms cs B) x) =
      weaken (S := ParameterTerms cs B) (inst (S := ParameterTerms cs B) t x) := by
  rw [fill_reopened,writtenUnderAt_weaken]

/-- At equal sorts, an indiscriminate weakening would still typecheck
but would substitute the intervening binder for the argument. -/
theorem crossed (a : Ty H V) :
    reopenUnder (B := B) (Γ := Γ) a (.var (.zero (s := a))) ≠
      weaken (S := ParameterTerms cs B) (t := a)
        (Term.var (.zero (s := a)) : Term (ParameterTerms cs B) (a :: Γ) a) := by
  nofun

/-- A reference to the outer context ignores the supplied argument.
It is still shifted past the intervening binder. -/
theorem writtenUnderAt_outer (x : Term (ParameterTerms cs B) (k :: Γ) a)
    (t : Term (ParameterTerms cs B) Γ b) :
    writtenUnderAt x (weaken (S := ParameterTerms cs B) t) =
      weaken (S := ParameterTerms cs B) t := by
  rw [← fill_reopened]
  have moved : reopenUnder (B := B) (a := a) k (weaken (S := ParameterTerms cs B) t) =
      weaken (S := ParameterTerms cs B) (weaken (S := ParameterTerms cs B) t) := by
    simp only [reopenUnder,weaken,rename_comp]
    rfl
  rw [moved,inst_weaken]

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation
