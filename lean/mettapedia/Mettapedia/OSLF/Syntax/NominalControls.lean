module

public import Mettapedia.OSLF.Syntax.NominalSubstitution

/-!
# Controls for the nominal layer

Positive and negative controls for nominal syntax, over a one-sorted binding signature with a
one-binder abstraction `lam`, application `app`, a two-binder abstraction `lam2`, and an operator
`bindUse` taking one binding and one non-binding argument. Atom `n` is the atom `⟨(), n⟩`.

* **Occurrence is not freeness**: in `λ0.0` the atom `0` occurs, as binder and bound occurrence, and
  is not free (`bound_occurs_not_free`). The raw term is supported by its occurring atoms, its alpha-class
  by its free atoms (`raw_support_ne_class_support`).
* **Alpha-equivalence identifies and separates**: `λ0.0 ≈α λ1.1` (`alpha_lam_id`) with equal native
  readings; `λ0.λ1.0` and `λ0.λ1.1` are not alpha-equivalent (`not_alpha_fst_snd`) and read
  differently. Both are decided by `decide`.
* **Equivariance is weaker than alpha-invariance**: `bindUse([0]0, 0) ≈α bindUse([1]1, 0)`, which
  renames one binder while the free occurrence of the same atom stays; no global permutation
  relates the two terms (`alpha_not_global_permutation`).
* **Shadowing**: with distinct atoms `0` and `1`, `[0,0]0 ≈α [1,0]1`, both reading as the innermost
  bound variable, while `[0,0]0` and `[0,1]1` are not alpha-equivalent, the latter reading as the
  outer bound variable (`shadow_alpha`, `shadow_not_alpha`).
* **A capturing substitution is refused**: substituting `1` for `0` in `λ1.0` would capture
  (`capture_refused`). The literal substitution reads differently from native plugging
  (`capture_literal_wrong`), while the alpha-variant `λ2.0` substitutes and agrees with it
  (`capture_avoided_agrees`).
* **Swappings through a third atom**: `(m n) = (m k)(n k)(m k)` needs `m ≠ n`; for `m = n` the right
  side is `(m k) ≠ 1` (`swap_cube_ne_one`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.Nominal.Controls

/-- The operators of the control signature. -/
inductive LamOp : Type
  | lam
  | app
  | lam2
  | bindUse
  deriving DecidableEq

/-- A one-sorted binding signature with one- and two-binder abstractions. It is a `def`, so that
`lamSig.Srt` stays a projection when instances are looked up. -/
def lamSig : Signature where
  Srt := Unit
  Op := fun _ => LamOp
  arity := fun {_} o => match o with
    | .lam => [([()], ())]
    | .app => [([], ()), ([], ())]
    | .lam2 => [([(), ()], ())]
    | .bindUse => [([()], ()), ([], ())]

instance : DecidableEq lamSig.Srt := inferInstanceAs (DecidableEq Unit)

instance (s : lamSig.Srt) : DecidableEq (lamSig.Op s) := inferInstanceAs (DecidableEq LamOp)

/-- The one sort. -/
def star : lamSig.Srt := ()

/-- Raw terms of the control signature. -/
abbrev Tm : Type := Raw lamSig star

/-- An occurrence of the atom `⟨(), n⟩`. -/
def var (n : ℕ) : Tm := .atom n

/-- `λx.b`. -/
def lam (x : ℕ) (b : Tm) : Tm :=
  .op (S := lamSig) (s := star) LamOp.lam (.cons (Names.cons (s := star) x .nil) b .nil)

/-- Application. -/
def app (f a : Tm) : Tm :=
  .op (S := lamSig) (s := star) LamOp.app (.cons .nil f (.cons .nil a .nil))

/-- `[x, y]b`: two binders, `x` innermost. -/
def lam2 (x y : ℕ) (b : Tm) : Tm :=
  .op (S := lamSig) (s := star) LamOp.lam2
    (.cons (Names.cons (s := star) x (Names.cons (s := star) y .nil)) b .nil)

/-- `bindUse([x]b, a)`: one binding and one non-binding argument. -/
def bindUse (x : ℕ) (b a : Tm) : Tm :=
  .op (S := lamSig) (s := star) LamOp.bindUse
    (.cons (Names.cons (s := star) x .nil) b (.cons .nil a .nil))

/-- The atom `⟨(), n⟩`. -/
abbrev at_ (n : ℕ) : Atom lamSig.Srt := ⟨star, n⟩

/-! ## Occurrence is not freeness -/

/-- **A bound atom occurs and is not free.** -/
theorem bound_occurs_not_free : at_ 0 ∈ (lam 0 (var 0)).occurs ∧ at_ 0 ∉ (lam 0 (var 0)).free := by
  decide

theorem occurs_lam_id : (lam 0 (var 0)).occurs = {at_ 0} := by decide

theorem free_lam_id : (lam 0 (var 0)).free = ∅ := by decide

/-- **The raw term and its alpha-class have different supports**: the raw `λ0.0` is supported by
its occurring atom `0`; its alpha-class has empty support. -/
theorem raw_support_ne_class_support :
    supp (σ := lamSig.Srt) (lam 0 (var 0)) = {at_ 0} ∧
      supp (σ := lamSig.Srt) (Alpha.mk (lam 0 (var 0))) = ∅ := by
  refine ⟨?_, ?_⟩
  · rw [Raw.supp_eq_occurs, occurs_lam_id]
    simp
  · rw [Alpha.supp_mk, free_lam_id]
    simp

/-! ## Alpha-equivalence identifies and separates -/

/-- **Positive control**: `λ0.0 ≈α λ1.1`, decided. -/
theorem alpha_lam_id : AlphaEq (lam 0 (var 0)) (lam 1 (var 1)) := by decide

/-- The two read alike, as the identity. -/
theorem read_lam_id :
    (lam 0 (var 0)).read Names.nil = some (Term.op (S := lamSig) (s := star) LamOp.lam (.cons (.var .zero) .nil)) ∧
      (lam 1 (var 1)).read Names.nil =
        some (Term.op (S := lamSig) (s := star) LamOp.lam (.cons (.var .zero) .nil)) := by
  decide

/-- **Negative control**: `λ0.λ1.0` and `λ0.λ1.1` (first and second projection) are not
alpha-equivalent, decided. -/
theorem not_alpha_fst_snd : ¬ AlphaEq (lam 0 (lam 1 (var 0))) (lam 0 (lam 1 (var 1))) := by decide

/-- They read differently: the first refers to the outer binder, the second to the inner. -/
theorem read_fst_ne_snd :
    (lam 0 (lam 1 (var 0))).read Names.nil ≠ (lam 0 (lam 1 (var 1))).read Names.nil := by
  decide

/-! ## Equivariance is weaker than alpha-invariance -/

/-- `bindUse([0]0, 0)`: the atom `0` is bound in the first argument and free in the second. -/
def boundAndFree : Tm := bindUse 0 (var 0) (var 0)

/-- `bindUse([1]1, 0)`: the binder renamed, the free occurrence left alone. -/
def binderRenamed : Tm := bindUse 1 (var 1) (var 0)

/-- **Alpha-equivalence renames one binder locally.** -/
theorem alpha_binder_renamed : AlphaEq boundAndFree binderRenamed := by decide

/-- **No global permutation relates the two terms**: a permutation acts on the atom `0` everywhere,
so it cannot rename the binder and keep the free occurrence; the permuted term has one occurring
atom, the other has two. -/
theorem alpha_not_global_permutation : ∀ π : Perm lamSig.Srt, π • boundAndFree ≠ binderRenamed := by
  intro π h
  have hcard := congrArg (fun w : Tm => w.occurs.card) h
  rw [Raw.occurs_smul, Finset.card_image_of_injective _ (MulAction.injective π)] at hcard
  revert hcard
  decide

/-! ## Shadowing -/

/-- **Shadowing, positive**: `[0,0]0 ≈α [1,0]1`. The inner binder shadows the outer one of the same
name, so both bodies refer to the innermost binder. -/
theorem shadow_alpha : AlphaEq (lam2 0 0 (var 0)) (lam2 1 0 (var 1)) := by decide

theorem shadow_read_inner :
    (lam2 0 0 (var 0)).read Names.nil =
        some (Term.op (S := lamSig) (s := star) LamOp.lam2 (.cons (.var .zero) .nil)) ∧
      (lam2 1 0 (var 1)).read Names.nil =
        some (Term.op (S := lamSig) (s := star) LamOp.lam2 (.cons (.var .zero) .nil)) := by
  decide

/-- **Shadowing, negative**: `[0,0]0` and `[0,1]1` are not alpha-equivalent: in the second the body
refers to the outer binder. -/
theorem shadow_not_alpha : ¬ AlphaEq (lam2 0 0 (var 0)) (lam2 0 1 (var 1)) := by decide

theorem shadow_read_outer :
    (lam2 0 1 (var 1)).read Names.nil =
      some (Term.op (S := lamSig) (s := star) LamOp.lam2 (.cons (.var (.succ .zero)) .nil)) := by
  decide

/-! ## A capturing substitution is refused -/

/-- Substituting the atom `1` for the atom `0`. -/
def oneForZero : Subst lamSig := Subst.single (at_ 0) (var 1)

/-- **A capturing substitution is refused**: in `λ1.0` the binder `1` would capture the
substituted `1`. -/
theorem capture_refused : Raw.substCA oneForZero (lam 1 (var 0)) = none := by
  rw [Raw.substCA_eq_none_iff, ← Raw.avoidsB_iff]
  decide

/-- The context `[1]` naming the free atom of the substituted term. -/
def ctxOne : Names [star] := Names.cons (s := star) 1 .nil

/-- **The literal substitution captures**: it gives `λ1.1`, the identity, whose reading is not
native plugging of the free `1` into `λ1.0`. -/
theorem capture_literal_wrong :
    ((lam 1 (var 0)).subst oneForZero).read ctxOne ≠
      some (inst (((lam 1 (var 0)).read (Names.cons (s := star) 0 ctxOne)).getD (.var .zero))
        (((var 1).read ctxOne).getD (.var .zero))) := by
  decide

/-- **The alpha-variant `λ2.0` avoids capture**, and the substitution agrees with native plugging. -/
theorem capture_avoided_agrees :
    Raw.Avoids oneForZero (lam 2 (var 0)) ∧
      ((lam 2 (var 0)).subst oneForZero).read ctxOne =
        some (inst (((lam 2 (var 0)).read (Names.cons (s := star) 0 ctxOne)).getD (.var .zero))
          (((var 1).read ctxOne).getD (.var .zero))) := by
  refine ⟨(Raw.avoidsB_iff _ _).mp (by decide), ?_⟩
  decide

/-- The capturing term and its alpha-variant are alpha-equivalent: capture is a property of the raw
representative, refused there and avoided by renaming the binder. -/
theorem capture_variants_alpha : AlphaEq (lam 1 (var 0)) (lam 2 (var 0)) := by decide

/-! ## Swappings through a third atom -/

/-- **`swap_eq_conj` needs `m ≠ n`**: for `m = n` the left side is the identity, while the cube of
`(m k)` is `(m k)`, which moves `m`. -/
theorem swap_cube_ne_one :
    Perm.swap star 0 1 * Perm.swap star 0 1 * Perm.swap star 0 1 ≠ (1 : Perm lamSig.Srt) := by
  intro h
  have := congrArg (fun π : Perm lamSig.Srt => π • at_ 0) h
  simp [Perm.swap_apply_same, Equiv.swap_apply_left] at this

/-- The distinct case holds, as an instance of `Perm.swap_eq_conj`. -/
theorem swap_through_third : Perm.swap star 0 1 =
    Perm.swap star 0 2 * Perm.swap star 1 2 * Perm.swap star 0 2 :=
  Perm.swap_eq_conj star (by decide) (by decide)

end Mettapedia.OSLF.Binding.Nominal.Controls
