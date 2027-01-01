module

public import Mettapedia.Languages.Lean.Spec.OpenPremises

/-!
# Projection guards and telescopes under a change of local names
-/

open Lean (DefinitionSafety)

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.OpenTerms

open Lean4Lean Check

variable {Γ Δ : List LocalDecl} {ρ : Nat → Nat} {rec : Task → Res Expr}
    {E : Env} {pg : ProjGuardPolicy} {ext : Bool} {U : Nat} {safety : DefinitionSafety}
    {eqs : Equation → Prop}

theorem bind_pointwise {α β : Type} {x : Res α} {f g : α → Res β}
    (h : ∀ a, f a = g a) : x.bind f = x.bind g := congrArg (Res.bind x) (funext h)

theorem default_ren (ρ : Nat → Nat) (xs : List Expr) (i : Nat) :
    (xs.map (ren ρ)).getD i (.sort .zero) = ren ρ (xs.getD i (.sort .zero)) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases xs[i]? <;> rfl

def traceTypes (ρ : Nat → Nat) (p : List Expr × List Expr × List Expr) :=
  (p.1.map (ren ρ), p.2.1.map (ren ρ), p.2.2.map (ren (up ρ)))

theorem walk_ren (ρ : Nat → Nat)
    {g g' : Nat → Expr → Expr → Expr → Res Unit}
    (guard : ∀ j v A B, g' j (ren ρ v) (ren ρ A) (ren (up ρ) B) = g j v A B)
    (j : Nat) (T : Expr) (xs : List Expr) :
    walk g' j (ren ρ T) (xs.map (ren ρ)) = (walk g j T xs).map (traceTypes ρ) := by
  induction xs generalizing T j with
  | nil => rfl
  | cons v xs ih =>
    cases T <;> try rfl
    simp only [List.map_cons, pi, walk, guard, ren_inst, ih, map_after_bind,
      map_twice, traceTypes]

theorem Natural.fieldGuard (h : Natural rec) (w : Embeds ρ Γ Δ)
    (n : Nat) (u : VLevel) (j : Nat) (A B : Expr) :
    projGuard pg U rec Δ n u j (ren ρ A) (ren (up ρ) B) = projGuard pg U rec Γ n u j A B := by
  simp only [projGuard, uses, h.proposition w]

private theorem ctor_closed (hE : EnvClosed E eqs) {name : Name} {r : StructRec}
    (found : structRec? E name = some r) (us : List VLevel) :
    (r.ctorTy.instL us).ClosedN 0 := by
  obtain ⟨_, _, _, _, _, _, lookup, _, _⟩ := structRec?_sound found
  exact (hE.type_closed lookup).instL us

theorem projection_arguments (ρ : Nat → Nat) (tn : Name) (s : Expr)
    (args : List Expr) (n i : Nat) :
    (args.map (ren ρ)).take n ++ ((List.range i).map fun j => Expr.proj tn j (ren ρ s)) =
      (args.take n ++ ((List.range i).map fun j => Expr.proj tn j s)).map (ren ρ) := by
  simp only [List.map_append, List.map_take, List.map_map, Function.comp_def, proj]

theorem Natural.project (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (tn : Name) (i : Nat) (s T : Expr) :
    projAt ext pg E U rec Δ tn i (ren ρ s) (ren ρ T) =
      (projAt ext pg E U rec Γ tn i s T).map (ren ρ) := by
  unfold projAt
  split
  · cases hr : structRec? E tn with
    | none => rfl
    | some r =>
      simp only [h.head w, mapped_bind, map_after_bind]
      apply bind_pointwise
      intro t
      rw [spine_head]
      obtain ⟨head, args⟩ := spine t []
      cases head <;> try rfl
      rename_i c ls
      simp only [const, List.length_map]
      split
      · have checked := h.typed w t (.sort (r.lT.inst ls))
        rw [sort] at checked
        have cells := walk_ren ρ
          (g := fun j _ d b => projGuard pg U rec Γ r.nP (r.lT.inst ls) j d b)
          (g' := fun j _ d b => projGuard pg U rec Δ r.nP (r.lT.inst ls) j d b)
          (fun j _ A B => h.fieldGuard w _ _ j A B) 0 (r.ctorTy.instL ls)
          (args.take r.nP ++ ((List.range i).map fun j => Expr.proj tn j s))
        rw [closed ρ (ctor_closed hE hr ls)] at cells
        simp only [checked, projection_arguments, cells, mapped_bind, map_after_bind,
          traceTypes, default_ren]
        apply bind_pointwise
        intro _
        apply bind_pointwise
        intro row
        cases row.1.getD (r.nP + i) (.sort .zero) <;> try rfl
        simp only [pi, h.compare w, mapped_bind, h.sortOf w, map_after_bind, map_twice]
      · rfl
  · rfl

theorem Natural.field (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (tn : Name) (i : Nat) (s t : Expr) :
    projJ ext pg E U rec Δ tn i (ren ρ s) (ren ρ t) =
      (projJ ext pg E U rec Γ tn i s t).map (ren ρ) := by
  simp only [projJ, h.compare w, mapped_bind, h.project w hE, map_after_bind]

theorem Natural.fieldStep (h : Natural rec) (w : Embeds ρ Γ Δ) (hE : EnvClosed E eqs)
    (tn : Name) (i : Nat) (s : Expr) :
    projBetaJ ext pg E U rec Δ tn i (ren ρ s) =
      (projBetaJ ext pg E U rec Γ tn i s).map (both ρ) := by
  unfold projBetaJ
  rw [spine_head]
  cases hr : structRec? E tn with
  | none => rfl
  | some r =>
    obtain ⟨head, args⟩ := spine s []
    cases head <;> try rfl
    rename_i c ls
    simp only [const, List.length_map]
    split
    · rw [List.getElem?_map]
      cases args[r.nP + i]? with
      | none => rfl
      | some val =>
        have cells := walk_ren ρ
          (g := fun _ v d _ => typedAt rec Γ v d)
          (g' := fun _ v d _ => typedAt rec Δ v d)
          (fun _ v d _ => h.typed w v d) 0 (r.ctorTy.instL ls) args
        rw [closed ρ (ctor_closed hE hr ls)] at cells
        simp only [Option.map_some, h.field w hE, h.compare w, mapped_bind, h.convert w, cells,
          map_twice, map_after_bind, both]
    · rfl

end Mettapedia.Languages.Lean.Spec.OpenTerms
