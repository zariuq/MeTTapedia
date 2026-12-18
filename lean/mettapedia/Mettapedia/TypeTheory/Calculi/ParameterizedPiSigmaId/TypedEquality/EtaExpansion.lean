module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.TypedEquality.Structural

/-!
# η-expansion in the typed equality

The typed definitional equality of `TypedEquality.Judgment` validates η for dependent functions as
extensionality (`etaPi`): two functions are equal when their applications to a fresh variable are.
For every rule package this yields the usual η-law: **every typed function equals its
η-expansion** (`eta_expansion`), `Γ ⊢ f ≡ λ x. f x : Π (x : A). B`.

The proof types the expansion by λ-introduction, and compares the two applications to the fresh
variable by one β-step: the β-redex `(λ x. f x) x` reduces to `f x` because opening a binder at the
fresh variable after weakening below it is the identity.

Iterating under a binder gives double η (`eta_expansion_two`): a typed motive `P` of an identity
eliminator equals `λ y p. P y p`. This is the pair on which exact identity elimination with a
family-only input fails under the β(ι) conversion
(`CumulativePiSigmaId.NativeEliminatorSpines.family_not_supportsExact`); the typed equality
identifies it.

More generally, η makes the family determine the motive: two typed functions of two arguments are
equal when their applications to two fresh variables are (`family_determines_motive`, extensionality
twice). So a **family-only interface is exact up to typed equality**: any typed eliminator, for
instance a declared identity eliminator, applied to two motives with equal families gives equal
results (`eliminator_family_exact`). This is the typed counterpart of the βη row of
`CumulativePiSigmaId.NativeEliminatorSpines.exactness_table`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
namespace TypedEquality

variable {Head : Type} {R : Rules Head}

/-- Opening the newest binder at the newest variable, after weakening below it, is the identity. -/
private theorem open_fresh {n : Nat} (t : Tm Head (n + 1)) :
    inst0 (.var 0) (Presentation.rename (liftRen wk) t) = t := by
  unfold inst0
  rw [subst_rename]
  refine (subst_ext (fun i => ?_) t).trans (subst_ids t)
  exact Fin.cases rfl (fun _ => rfl) i

/-- **η for functions**: every typed function equals its η-expansion. -/
theorem eta_expansion {n : Nat} {Γ : Ctx Head n} {f A : Tm Head n} {B : Tm Head (n + 1)} {u : Head}
    (formed : Typed R Γ (.pi A B) (.head u)) (isUniverse : R.isUniverse u)
    (typed : Typed R Γ f (.pi A B)) :
    Equal R Γ f (.lam (.app (Presentation.rename wk f) (.var 0))) (.pi A B) := by
  have weakened : Typed R (.snoc Γ A) (Presentation.rename wk f)
      (.pi (Presentation.rename wk A) (Presentation.rename (liftRen wk) B)) := typed.weaken
  have fresh : Typed R (.snoc Γ A) (.var 0) (Presentation.rename wk A) := .var 0
  have body : Typed R (.snoc Γ A) (.app (Presentation.rename wk f) (.var 0)) B := by
    have applied := Derivable.appElim weakened fresh
    rwa [open_fresh] at applied
  have expansion : Typed R Γ (.lam (.app (Presentation.rename wk f) (.var 0))) (.pi A B) :=
    .lamIntro formed isUniverse body
  refine .etaPi typed expansion ?_
  have compatible : CtxRen (.snoc Γ A) (.snoc (.snoc Γ A) (Presentation.rename wk A)) (liftRen wk) :=
    CtxRen.snoc (fun _ => rfl) A
  have lifted := body.rename compatible
  have formedWeakened : Typed R (.snoc Γ A)
      (.pi (Presentation.rename wk A) (Presentation.rename (liftRen wk) B)) (.head u) := formed.weaken
  have beta := Derivable.betaPi formedWeakened isUniverse lifted fresh
  rw [open_fresh, open_fresh] at beta
  exact .symm beta

/-- **Double η**: a typed function of two arguments equals `λ x y. f x y`. This is the shape of
an identity-eliminator motive `P : Π (y : A). Id A x y → U` and its expansion `λ y p. P y p`. -/
theorem eta_expansion_two {n : Nat} {Γ : Ctx Head n} {f A : Tm Head n} {B : Tm Head (n + 1)}
    {C : Tm Head (n + 2)} {u v : Head}
    (formed : Typed R Γ (.pi A (.pi B C)) (.head u)) (isUniverse : R.isUniverse u)
    (innerFormed : Typed R (.snoc Γ A) (.pi B C) (.head v)) (innerUniverse : R.isUniverse v)
    (typed : Typed R Γ f (.pi A (.pi B C))) :
    Equal R Γ f
      (.lam (.lam (.app (.app (Presentation.rename wk (Presentation.rename wk f)) (.var 1)) (.var 0))))
      (.pi A (.pi B C)) := by
  refine .trans (eta_expansion formed isUniverse typed) (.lamCong formed isUniverse ?_)
  have weakened : Typed R (.snoc Γ A) (Presentation.rename wk f)
      (.pi (Presentation.rename wk A) (Presentation.rename (liftRen wk) (.pi B C))) := typed.weaken
  have applied : Typed R (.snoc Γ A) (.app (Presentation.rename wk f) (.var 0)) (.pi B C) := by
    have step := Derivable.appElim weakened (.var 0)
    rwa [open_fresh] at step
  exact eta_expansion innerFormed innerUniverse applied

/-- A typed function, weakened and applied to the fresh variable, has the codomain type. -/
private theorem applied_fresh {n : Nat} {Γ : Ctx Head n} {f A : Tm Head n} {B : Tm Head (n + 1)}
    (typed : Typed R Γ f (.pi A B)) :
    Typed R (.snoc Γ A) (.app (Presentation.rename wk f) (.var 0)) B := by
  have weakened : Typed R (.snoc Γ A) (Presentation.rename wk f)
      (.pi (Presentation.rename wk A) (Presentation.rename (liftRen wk) B)) := typed.weaken
  have step := Derivable.appElim weakened (.var 0)
  rwa [open_fresh] at step

/-- **The family determines the motive**: two typed functions of two arguments are equal when their
applications to two fresh variables are. -/
theorem family_determines_motive {n : Nat} {Γ : Ctx Head n} {P P' A : Tm Head n}
    {B : Tm Head (n + 1)} {C : Tm Head (n + 2)}
    (typed : Typed R Γ P (.pi A (.pi B C))) (typed' : Typed R Γ P' (.pi A (.pi B C)))
    (family : Equal R (.snoc (.snoc Γ A) B)
      (.app (.app (Presentation.rename wk (Presentation.rename wk P)) (.var 1)) (.var 0))
      (.app (.app (Presentation.rename wk (Presentation.rename wk P')) (.var 1)) (.var 0)) C) :
    Equal R Γ P P' (.pi A (.pi B C)) :=
  .etaPi typed typed' (.etaPi (applied_fresh typed) (applied_fresh typed') family)

/-- **A family-only interface is exact up to typed equality**: a typed eliminator applied to two
motives with equal families gives equal results. -/
theorem eliminator_family_exact {n : Nat} {Γ : Ctx Head n} {E P P' A : Tm Head n}
    {B : Tm Head (n + 1)} {C : Tm Head (n + 2)} {T : Tm Head (n + 1)}
    (eliminator : Typed R Γ E (.pi (.pi A (.pi B C)) T))
    (typed : Typed R Γ P (.pi A (.pi B C))) (typed' : Typed R Γ P' (.pi A (.pi B C)))
    (family : Equal R (.snoc (.snoc Γ A) B)
      (.app (.app (Presentation.rename wk (Presentation.rename wk P)) (.var 1)) (.var 0))
      (.app (.app (Presentation.rename wk (Presentation.rename wk P')) (.var 1)) (.var 0)) C) :
    Equal R Γ (.app E P) (.app E P') (inst0 P T) :=
  .appCong (.refl eliminator) (family_determines_motive typed typed' family)

end TypedEquality
end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
