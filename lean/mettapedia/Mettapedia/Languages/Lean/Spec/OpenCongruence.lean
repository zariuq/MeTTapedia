module

public import Mettapedia.Languages.Lean.Spec.OpenProjections

/-!
# Structural comparison, eta and the transport of typed congruence
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

theorem const_fixed (ρ : Nat → Nat) (hE : EnvClosed E eqs) (c : Name) (ls vs : List VLevel) :
    Res.ofOption (constJ E U safety c ls vs) =
      (Res.ofOption (constJ E U safety c ls vs)).map (ren ρ) := by
  unfold constJ
  split
  · next ci hit =>
    split
    · exact congrArg Res.ok (closed ρ ((hE.type_closed hit).instL ls)).symm
    · rfl
  · rfl

theorem Natural.congruence (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (x y : Expr) :
    cong ext pg E U safety rec Δ (ren ρ x) (ren ρ y) =
      (cong ext pg E U safety rec Γ x y).map (ren ρ) := by
  cases x <;> cases y <;> try rfl
  · simp only [var, cong, w.inj.eq_iff, w.type, map_option, map_ite, map_no]
  · simp only [sort, cong, map_ite, map_ok, map_no]
  · simp only [const, cong, map_ite, map_no]
    split
    · exact const_fixed ρ hE _ _ _
    · rfl
  · simp only [app, cong, h.compare w, mapped_bind, h.argument w, map_after_bind]
  · rename_i A b A' b'
    simp only [lam, cong, h.compare w, h.compare (w.binder A), mapped_bind, h.sortOf w,
      map_after_bind, map_twice, pi]
  · rename_i A b A' b'
    simp only [pi, cong, h.compare w, h.compare (w.binder A), mapped_bind, h.sortOf w,
      h.sortOf (w.binder A), map_after_bind, map_twice, sort]
  · rename_i A v b A' v' b'
    simp only [letE, cong, map_ite, map_no, h.compare w, h.compare (w.definition A v),
      mapped_bind, h.sortOf w, h.convert w, map_after_bind, map_twice, ren_inst]
  case lit.lit l l' =>
    cases l <;> cases l' <;> try rfl
    · simp only [lit, cong, map_ite, map_no, h.numeral w, map_twice, const]
    · simp only [lit, cong, map_ite, map_no, h.string w, map_twice, const]
  case proj.proj => simp only [proj, cong, map_ite, map_no, h.field w hE]
  all_goals cases ‹Lean.Literal› <;> rfl

theorem Natural.close (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (x y T : Expr) :
    closeJ ext pg E U safety rec Δ (ren ρ x) (ren ρ y) (ren ρ T) =
      closeJ ext pg E U safety rec Γ x y T := by
  simp only [closeJ, ren_eqB w.inj, h.congruence w hE, mapped_bind, h.convert w]

theorem Natural.spine (h : Natural rec) (w : Embeds ρ Γ Δ) (f g T : Expr) (args : List Expr) :
    spineCong rec Δ (ren ρ f) (ren ρ g) (ren ρ T) (args.map (ren ρ)) =
      (spineCong rec Γ f g T args).map (ren ρ) := by
  induction args generalizing f g T with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.map_cons, spineCong, h.argument w, mapped_bind, map_after_bind]
    exact bind_pointwise fun t => ih (.app f a) (.app g a) t

theorem Natural.etaOne (h : Natural rec) (w : Embeds ρ Γ Δ) (A b x : Expr) :
    etaL rec Δ (ren ρ A) (ren (up ρ) b) (ren ρ x) =
      (etaL rec Γ A b x).map (ren ρ) := by
  simp only [etaL, h.compare w, h.piOf w, mapped_bind, map_after_bind, product]
  apply bind_pointwise
  intro T
  apply bind_pointwise
  intro p
  have cmp := h.compare w (.lam A b) (.lam A (.app x.lift (.bvar 0)))
  simp only [lam, app, var, up, ren_lift] at cmp
  have cv := h.convert w (.forallE p.1 p.2) (.forallE A p.2)
  have last (t : Expr) := h.convert w t (.forallE A p.2)
  simp only [pi] at cv last
  simp only [cv, cmp, mapped_bind, last, map_twice, pi]

theorem Natural.eta (h : Natural rec) (w : Embeds ρ Γ Δ) (x y : Expr) :
    etaJ rec Δ (ren ρ x) (ren ρ y) = (etaJ rec Γ x y).map (ren ρ) := by
  cases x <;> cases y <;> try rfl
  all_goals
    simp only [lam, etaJ, var, sort, const, lit, app, pi, letE, proj]
    rw [← h.etaOne w]
    first | rfl | rw [pi] | rw [letE]

theorem top_name (ρ : Nat → Nat) (c : Name) (e : Expr) :
    headIsConstNamed c (ren ρ e) = headIsConstNamed c e := by cases e <;> rfl

theorem parameters (ρ : Nat → Nat) (c : Name) (us : List VLevel) (xs : List Expr) (n : Nat) :
    (Expr.const c us).appN ((xs.map (ren ρ)).take n) =
      ren ρ ((Expr.const c us).appN (xs.take n)) := by
  rw [← List.map_take]
  exact applications ρ (.const c us) (xs.take n)

theorem expand (ρ : Nat → Nat) (t c : Name) (us : List VLevel) (xs : List Expr)
    (n i : Nat) (e : Expr) :
    etaExpand t c us ((xs.map (ren ρ)).take n) i (ren ρ e) =
      ren ρ (etaExpand t c us (xs.take n) i e) := by
  unfold etaExpand
  rw [projection_arguments]
  exact applications ρ (.const c us) _

theorem Natural.recordOne (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (e s : Expr) :
    etaStructL ext pg E U safety rec Δ (ren ρ e) (ren ρ s) =
      (etaStructL ext pg E U safety rec Γ e s).map (ren ρ) := by
  unfold etaStructL
  rw [spine_head]
  obtain ⟨head, args⟩ := Check.spine s []
  cases head <;> try rfl
  rename_i cn ls
  simp only [const]
  cases E.lookup cn with
  | none => rfl
  | some ci =>
    cases ci <;> try rfl
    rename_i c u A tn idx np nf unsafeFlag
    simp only
    cases structRec? E tn with
    | none => rfl
    | some r =>
      simp only [List.length_map, spine_head, top_name, map_ite, expand, parameters, h.compare w,
        h.congruence w hE, h.convert w, mapped_bind, map_after_bind, map_twice, map_no]

theorem Natural.record (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (x y : Expr) :
    etaStructJ ext pg E U safety rec Δ (ren ρ x) (ren ρ y) =
      (etaStructJ ext pg E U safety rec Γ x y).map (ren ρ) := by
  simp only [etaStructJ, h.recordOne w hE, map_after_else]

end Mettapedia.Languages.Lean.Spec.OpenTerms
