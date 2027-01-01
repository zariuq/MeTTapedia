module

public import Mettapedia.Languages.Lean.Spec.ClosureAdmission
public import Mettapedia.Languages.Lean.Spec.ExpressionExtent

/-!
# Closures which keep the original code

A term record can retain its original binder positions. Capture
only the occupied slots and restore them by the same enumeration
at a call site. The ascending enumeration is convenient for a mask
or a wide list. It need not agree with the order of occurrence used
when canonicalizing a body.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures

open NatWeakHead Expr.Extent

theorem upper (e : Expr) (i : Nat) (used : e.hasLooseBVar i) : i < loose e := by
  induction e generalizing i with
  | bvar j => simp [Expr.hasLooseBVar] at used; simp [loose,used]
  | app _ _ l r | lam _ _ l r | forallE _ _ l r =>
    simp only [Expr.hasLooseBVar,Bool.or_eq_true] at used
    rcases used with h|h
    · have := l _ h; simp only [loose]; omega
    · have := r _ h; simp only [loose]; omega
  | letE _ _ _ a b c =>
    simp only [Expr.hasLooseBVar,Bool.or_eq_true] at used
    rcases used with (h|h)|h
    · have := a _ h; simp only [loose]; omega
    · have := b _ h; simp only [loose]; omega
    · have := c _ h; simp only [loose]; omega
  | proj _ _ _ ih => exact ih _ used
  | lit | const | sort => contradiction

def ascending (e : Expr) := (List.range (loose e)).filter e.hasLooseBVar

theorem ascending_iff (e : Expr) (i : Nat) : i ∈ ascending e ↔ e.hasLooseBVar i = true := by
  simp only [ascending,List.mem_filter,List.mem_range]
  exact ⟨And.right,fun used => ⟨upper _ _ used,used⟩⟩

theorem ordered (e : Expr) : (ascending e).Pairwise (· < ·) :=
  List.pairwise_lt_range.filter _

theorem permutation (e : Expr) : (ascending e).Perm (slots e) := by
  apply (List.perm_ext_iff_of_nodup ((ordered e).imp fun {_ _} h => Nat.ne_of_lt h) (distinct e)).mpr
  intro i; rw [ascending_iff,member]

variable {V : Type}

/-- An absent position has no value. A whole range of unoccupied
positions therefore needs no choice of default expression. -/
def spread (is : List Nat) (values : List V) (i : Nat) : Option V :=
  values[is.idxOf i]?

theorem spread_iff (is : List Nat) (env : Nat → V) (i : Nat) :
    spread is (is.map env) i = if i ∈ is then some (env i) else none := by
  rw [spread,List.getElem?_map]
  split
  next yes => rw [List.getElem?_idxOf yes]; rfl
  next no => rw [List.idxOf_eq_length no,List.getElem?_eq_none (Nat.le_refl _)]; rfl

theorem live (e : Expr) (env : Nat → V) (i : Nat) :
    spread (ascending e) ((ascending e).map env) i =
      if e.hasLooseBVar i then some (env i) else none := by
  simp only [spread_iff,ascending_iff]

def restore (e : Expr) (read : V → Expr) (values : List V) (unused : Subst) : Subst :=
  fun i => ((spread (ascending e) values i).map read).getD (unused i)

theorem restore_exact (e : Expr) (read : V → Expr) (env : Nat → V) (unused : Subst) :
    esubst (restore e read ((ascending e).map env) unused) e = esubst (read ∘ env) e := by
  apply (read_iff ..).mpr
  intro i hit
  simp only [restore,live,hit,↓reduceIte,Option.map_some,Option.getD_some,Function.comp_apply]

theorem row_iff (e : Expr) (read : V → Expr) (canonical : Function.Injective read)
    (env env' : Nat → V) :
    (ascending e).map env = (ascending e).map env' ↔
      esubst (read ∘ env) e = esubst (read ∘ env') e := by
  simp only [List.map_inj_left,ascending_iff,read_iff,Agree,Function.comp_apply,canonical.eq_iff]

theorem least_width (e : Expr) (indices : List Nat)
    (sufficient : ∀ σ τ : Subst, indices.map σ = indices.map τ → esubst σ e = esubst τ e) :
    (ascending e).length ≤ indices.length := by
  rw [(permutation e).length_eq]
  exact List.Nodup.length_le_of_subset (distinct e) (necessary e indices sufficient)

/-- The closure uses slots 65 and 2, the latter twice. Numeric order
and occurrence order are both legitimate, and may differ. -/
theorem wide :
    let e := Expr.lam (.bvar 2) (.app (.bvar 3) (.app (.bvar 0) (.bvar 66)))
    ascending e = [2,65] ∧ loose e = 66 ∧
      spread (ascending e) ((ascending e).map Nat.succ) 65 = some 66 ∧
      spread (ascending e) ((ascending e).map Nat.succ) 0 = none := by
  decide +kernel

theorem slot_alias :
    ascending (.bvar 32) = [32] ∧ ascending (.app (.bvar 0) (.bvar 32)) = [0,32] ∧
    (ascending (.bvar 32)).map (· % 32) = [0] := by decide +kernel

end Mettapedia.Languages.Lean.Spec.Closures
