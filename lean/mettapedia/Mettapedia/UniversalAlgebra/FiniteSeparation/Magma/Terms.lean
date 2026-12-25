module

public import Mathlib.Basic.Finite.Prod

/-!
# Magma terms and finite separation

A magma is a set with one binary operation and no laws. A term (`MagmaTerm`) is built from variables
and the operation; there are no constants. `MModels op E` says that the operation `op` satisfies
every equation of the list `E`.

`FinSepM E s t` (*finite separation*): some finite magma that satisfies `E` gives `s` and `t`
different values under some assignment. Its negation says that `s ≈ t` holds in every finite model
of `E`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.UniversalAlgebra.FiniteSeparation.Magma

/-! ## Magma terms and finite separation -/

/-- Terms of a magma: variables and one binary operation; no constants. -/
inductive MagmaTerm : Type
  | var (n : ℕ) : MagmaTerm
  | ap (a b : MagmaTerm) : MagmaTerm
  deriving DecidableEq

def MagmaTerm.eval {M : Type} (op : M → M → M) (γ : ℕ → M) : MagmaTerm → M
  | .var n => γ n
  | .ap a b => op (a.eval op γ) (b.eval op γ)

/-- Does variable `n` occur? -/
def MagmaTerm.occurs (n : ℕ) : MagmaTerm → Bool
  | .var m => m == n
  | .ap a b => a.occurs n || b.occurs n

/-- `op` satisfies every identity of `E`. -/
def MModels {M : Type} (op : M → M → M) (E : List (MagmaTerm × MagmaTerm)) : Prop :=
  ∀ r ∈ E, ∀ γ : ℕ → M, r.1.eval op γ = r.2.eval op γ

/-- Some finite magma satisfying `E` gives `s` and `t` different values. -/
def FinSepM (E : List (MagmaTerm × MagmaTerm)) (s t : MagmaTerm) : Prop :=
  ∃ (M : Type) (_ : Finite M) (op : M → M → M), MModels op E ∧
    ∃ γ : ℕ → M, s.eval op γ ≠ t.eval op γ

theorem eval_foldl {M : Type} (op : M → M → M) (γ : ℕ → M) (h : MagmaTerm) (l : List MagmaTerm) :
    (l.foldl MagmaTerm.ap h).eval op γ = (l.map (MagmaTerm.eval op γ)).foldl op (h.eval op γ) := by
  induction l generalizing h with
  | nil => rfl
  | cons a l ih => simp only [List.foldl_cons, List.map_cons, ih, MagmaTerm.eval]

end Mettapedia.UniversalAlgebra.FiniteSeparation.Magma
