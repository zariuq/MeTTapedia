module

public import Mettapedia.Languages.Lean.Spec.SortedWords
public import Mettapedia.Languages.Lean.Spec.LevelImages

/-!
# Exact keys for closures with universe parameters

The universe map belongs to the text. Supplied arguments retain the
levels of their caller. For the same representative there are two
independent sources of text equality. Only the levels occurring in
the representative and only the values in its captured row matter.
This holds even if substitution removes all variable occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Closures.Sorted

open Lean4Lean NatWeakHead OpenTerms
open LevelImages (decorate roots Policy)

variable {e f : Expr} {V : Type}

/-- A change to a supplied term cannot compensate for a change to
a level written in the text, even when both are below a binder. -/
theorem independent (e : Expr) (l r : VLevel → VLevel) (σ τ : Subst) :
    esubst σ (decorate l e) = esubst τ (decorate r e) ↔
      decorate l e = decorate r e ∧ esubst σ e = esubst τ e := by
  induction e generalizing σ τ <;>
    simp_all only [decorate,esubst,Expr.app.injEq,Expr.lam.injEq,Expr.forallE.injEq,
      Expr.letE.injEq,Expr.proj.injEq,true_and,and_true] <;> tauto

theorem demands (e : Expr) (l r : VLevel → VLevel) (σ τ : Subst) :
    esubst σ (decorate l e) = esubst τ (decorate r e) ↔
      (∀ u ∈ roots e, l u = r u) ∧ (∀ i ∈ ascending e, σ i = τ i) := by
  simp only [independent,LevelImages.exact_roots,ascending_iff,read_iff,Agree]

theorem structural (e : Expr) (ls rs : List VLevel) (σ τ : Subst) :
    esubst σ (e.instL ls) = esubst τ (e.instL rs) ↔
      (∀ i ∈ LevelImages.slots e, ls.getD i .zero = rs.getD i .zero) ∧
      (∀ i ∈ ascending e, σ i = τ i) := by
  rw [← LevelImages.structural,← LevelImages.structural,independent,
    LevelImages.structural,LevelImages.structural,LevelImages.exact_slots,read_iff]
  simp only [ascending_iff,Agree]

theorem renamed_levels (ρ : Nat → Nat) (l : VLevel → VLevel) (e : Expr) :
    decorate l (ren ρ e) = ren ρ (decorate l e) := by
  induction e generalizing ρ <;>
    simp_all [decorate,OpenTerms.var,OpenTerms.sort,OpenTerms.const,OpenTerms.lit,
      OpenTerms.app,OpenTerms.lam,OpenTerms.pi,OpenTerms.letE,OpenTerms.proj]

theorem level_row (l : VLevel → VLevel) (e : Expr) :
    ascending (decorate l e) = ascending e := by
  have same (i : Nat) : (decorate l e).hasLooseBVar i = e.hasLooseBVar i := by
    induction e generalizing i <;> simp_all [decorate,Expr.hasLooseBVar]
  have a := ordered (decorate l e)
  have b := ordered e
  apply List.Perm.eq_of_pairwise (fun _ _ _ _ x y => (Nat.lt_asymm x y).elim) a b
  apply (List.perm_ext_iff_of_nodup (a.imp fun {_ _} x => Nat.ne_of_lt x)
    (b.imp fun {_ _} x => Nat.ne_of_lt x)).mpr
  intro i
  simp only [ascending_iff,same]

theorem level_code (l : VLevel → VLevel) (e : Expr) :
    code (decorate l e) = decorate l (code e) := by
  rw [code,code,level_row,renamed_levels]

def fromText (f : Expr) (l : VLevel → VLevel) (draw : V → Expr)
    (row : List V) (defaultValue : Subst) :=
  esubst (restore f draw row defaultValue) (decorate l f)

theorem read_text (same : code e = code f) (l : VLevel → VLevel) (draw : V → Expr)
    (env : Nat → V) (other : Subst) :
    fromText f l draw ((ascending e).map env) other = esubst (draw ∘ env) (decorate l e) := by
  have leveled : code (decorate l e) = code (decorate l f) := by
    rw [level_code,level_code,same]
  have h := representative leveled draw env other
  have sameRestore (row : List V) : restore (decorate l f) draw row other = restore f draw row other := by
    funext i
    rw [restore,restore,level_row]
  rwa [sameRestore,level_row] at h

theorem exact_reuse (same : code e = code f) (l r : VLevel → VLevel)
    (draw : V → Expr) (left right : Nat → V) (a b : Subst) :
    fromText f l draw ((ascending e).map left) a =
        fromText f r draw ((ascending f).map right) b ↔
      (∀ u ∈ roots e, l u = r u) ∧
      (∀ i ∈ ascending e, draw (left i) = draw (right (transfer e f i))) := by
  rw [read_text same,read_text (e := f) rfl]
  conv_lhs => rhs; rw [← recover same,renamed_levels,ren,esubst_comp]
  exact demands _ _ _ _ _

/-- Two occupants of one raw number use different levels. Including
the caller's value in the callee's level substitution changes it. -/
theorem keep_caller :
    let e := Expr.app (.sort (.param 0)) (.bvar 0)
    let σ : Subst := fun _ => .sort (.param 0)
    esubst σ (e.instL [.zero]) = .app (.sort .zero) (.sort (.param 0)) ∧
      esubst σ (e.instL [.zero]) ≠ (esubst σ e).instL [.zero] := by
  decide +kernel

theorem irrelevant_level :
    let e := Expr.sort (.imax (.param 0) .zero)
    let a := [VLevel.zero]
    let b := [VLevel.succ .zero]
    e.instL a ≠ e.instL b ∧
      decorate (Policy.onParameter.act a) e = decorate (Policy.onParameter.act b) e := by
  decide +kernel

end Mettapedia.Languages.Lean.Spec.Closures.Sorted
