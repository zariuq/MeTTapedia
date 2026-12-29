module

public import Mettapedia.Languages.Lean.Spec.TelescopeMovement
public import Mettapedia.Languages.Lean.Spec.Versions.ConstructorTelescopes

/-!
# Comparing dependent telescopes in the original context

After every pair of domains, extend the context with the original
domain on the right. This makes later comparisons usable even when
the new domain agrees only by conversion. In particular a sequence
of independent methods can be moved through the same earlier fields.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.TelescopeComparison

open Expr Lean4Lean Revision
open Block (Judgment)
open _root_.Lean (DefinitionSafety)
open TelescopeMovement (insert)

variable {t : Theory} {s : DefinitionSafety} {U n k : Nat}
    {Γ Δ xs ys us vs : List Expr} {d : InductDecl}

abbrev Related (t : Theory) (s : DefinitionSafety) (U : Nat) (Γ : List Expr) (x y : Expr) :=
  ∃ l, familyJ t s U Γ x y (.sort l)

theorem reflexive (wf : (familyJ t s).TelWF U Γ xs) :
    (familyJ t s).TelDefEq U Γ xs xs := by
  induction xs generalizing Γ with
  | nil => trivial
  | cons _ _ ih => exact ⟨wf.1,ih wf.2⟩

theorem append (prefixes : (familyJ t s).TelDefEq U Γ xs ys)
    (tail : (familyJ t s).TelDefEq U (ys.reverse ++ Γ) us vs) :
    (familyJ t s).TelDefEq U Γ (xs ++ us) (ys ++ vs) := by
  induction xs generalizing ys Γ with
  | nil =>
    cases ys with
    | nil => exact tail
    | cons => cases prefixes
  | cons a xs ih =>
    cases ys with
    | nil => cases prefixes
    | cons b ys =>
      rw [List.reverse_cons,List.append_assoc,List.singleton_append] at tail
      exact ⟨prefixes.1,ih prefixes.2 tail⟩

theorem reindex (p : Recursors.Policy)
    (same : (familyJ t s).TelDefEq d.uvars Γ xs ys) :
    (familyJ t s).TelDefEq (p.arity d) (Γ.map (p.liftLevels d))
      (xs.map (p.liftLevels d)) (ys.map (p.liftLevels d)) := by
  induction xs generalizing ys Γ with
  | nil => cases ys with | nil => trivial | cons => cases same
  | cons a xs ih =>
    cases ys with
    | nil => cases same
    | cons b ys =>
      obtain ⟨⟨u,first⟩,rest⟩ := same
      exact ⟨⟨u.inst (p.levels d),TelescopeMovement.reindex (d := d) p first⟩,ih rest⟩

theorem shift (closed : EnvClosed t.visible t.equations)
    (move : LiftCtx n k (Γ.map .cdecl) (Δ.map .cdecl))
    (same : (familyJ t s).TelDefEq U Γ xs ys) :
    (familyJ t s).TelDefEq U Δ (liftTel n k xs) (liftTel n k ys) := by
  induction xs generalizing ys Γ Δ k with
  | nil => cases ys with | nil => trivial | cons => cases same
  | cons a xs ih =>
    cases ys with
    | nil => cases same
    | cons b ys =>
      obtain ⟨⟨u,first⟩,rest⟩ := same
      exact ⟨⟨u,Derives.weakN closed first move⟩,
        ih (Γ := b::Γ) (Δ := b.liftN n k::Δ) (k := k+1) (move.succ (d := .cdecl b)) rest⟩

theorem independent (closed : EnvClosed t.visible t.equations)
    (same : List.Forall₂ (Related t s U Γ) xs ys) (prior : List Expr) :
    (familyJ t s).TelDefEq U (prior ++ Γ) (indepTel prior.length xs) (indepTel prior.length ys) := by
  induction same generalizing prior with
  | nil => trivial
  | @cons a b xs ys first _ ih =>
    obtain ⟨u,domain⟩ := first
    exact ⟨⟨u,Derives.weakN closed domain (insert Γ prior)⟩,ih (b.liftN prior.length::prior)⟩

theorem compare (same : (familyJ t s).TelDefEq U Γ xs ys)
    {X Y : Expr} (body : Related t s U (ys.reverse ++ Γ) X Y) :
    Related t s U Γ (forallTel xs X) (forallTel ys Y) := by
  obtain ⟨_,proof⟩ := body
  exact ConstructorTelescopes.abstract_compatible same proof

end Mettapedia.Languages.Lean.Spec.TelescopeComparison
