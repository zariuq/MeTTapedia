module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.IndexedFamilySource
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.ProductRecursionReduction

/-!
# Computation of constructor indices

Only the numerical projections read from a constructor argument
have to compute as numbers. No evaluation of a recursive child
is needed for its index.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource

open Paths

open ProductRecursion

variable {p n : Nat} {Γ : Context p n}


/-- The arithmetic grammar can compose arbitrarily many local
functions around a single requested input. A constant needs none. -/
def Index.request : Index Γ → Option (Access Γ .number)
  | .zero => none
  | .localNat a => some a
  | .succ x | .compute _ x => x.request

theorem Index.of_request (i : Index Γ) {σ : Sub Nat n 0} {e : Env Γ}
    (read : ∀ a, i.request = some a → Reduces (subst σ a.raw) (numeral (a.atEnv e))) :
    Reduces (subst σ i.raw) (numeral (i.atEnv e)) := by
  induction i with
  | zero => exact .refl
  | succ x h => exact argument (.const `succ) (h read)
  | localNat a => exact read a rfl
  | compute f x h =>
    exact read_sound ((ProductRecursion.read_iff (n := n) (e := f)).mpr rfl) σ (h read)

theorem computed_index {t : Term n} {i : Index Γ} (parsed : index Γ t = some i)
    {σ : Sub Nat n 0} {e : Env Γ}
    (input : ∀ a, i.request = some a → Reduces (subst σ a.raw) (numeral (a.atEnv e))) :
    Reduces (subst σ t) (numeral (i.atEnv e)) := by
  rw [← written_index parsed]
  exact i.of_request input

theorem independent (i : Index Γ) (e f : Env Γ)
    (same : ∀ a, i.request = some a → a.atEnv e = a.atEnv f) :
    i.atEnv e = i.atEnv f := by
  induction i with
  | zero => rfl
  | succ _ h => exact congrArg Nat.succ (h same)
  | localNat a => exact same a rfl
  | compute op _ h => exact congrArg (ProductRecursion.apply op) (h same)

/-- Closed arithmetic cannot refer to a family with a fresh name.
This includes the motive and both case bodies of every fold. -/
theorem arithmetic_fresh {key : DeclName} (valid : key ∉ [`Nat,`zero,`succ,`IndG])
    (f : ProductRecursion.Unary) (size : ℕ) :
    absent key (ProductRecursion.functionAt f size) = true := by
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at valid
  obtain ⟨a,b,c,d⟩ := valid
  have kind (k : SortKey) (m : ℕ) : absent key (k.typeAt m) = true := by
    induction k generalizing m <;> simp_all [SortKey.typeAt,absent,Ne.symm a]
  have body {k : SortKey} {m : ℕ} {S : ProductRecursion.Scope m}
      (e : ProductRecursion.Expr S k) : absent key e.raw = true := by
    induction e <;> simp_all [ProductRecursion.Expr.raw,absent,Ne.symm b,Ne.symm c,Ne.symm d]
  apply (absent_iff ..).mpr
  apply FreeOf.rename
  exact (absent_iff ..).mp (show absent key f.raw.lam = true from body f)

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Declaration.IndexedFamily.IndexedSource
