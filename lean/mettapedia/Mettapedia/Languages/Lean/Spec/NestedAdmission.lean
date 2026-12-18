module

public import Mettapedia.Languages.Lean.Spec.NestedCorrespondence
public import Mettapedia.Languages.Lean.Spec.NestedFinality
public import Mettapedia.Languages.Lean.Spec.NestedExpansionFuel

/-!
# Finality and soundness at the nested source entry point

A larger bound may complete discovery, field inference or judgment
search. The two explicit exhaustion results and the partial field
inference result are therefore left open. Every other outcome is final,
including the exact generated declaration and its ordered copy table
on success. This is a result about the procedure, without a completeness
assumption on inference or conversion.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Nested

open Lean4Lean

open Check (Res)

def Settled (r : Except Error (Res Expansion)) : Prop :=
  r ≠ .ok .out ∧ r ≠ .error .exhausted ∧ r ≠ .error .inference

variable {E : Env} {eqs : Equation → Prop} {eqL : List Equation} {prior : List InductDecl}
  {src : InductDecl} {p : Expansion} {ext : Bool} {pg : ProjGuardPolicy} {f g : Nat}
  {x y : Except Error (Res Expansion)}

theorem check_le (le : f ≤ g) :
    check E eqL prior src f ext pg = .ok .out ∨
    Fuel.Refines (check E eqL prior src f ext pg) (check E eqL prior src g ext pg) := by
  unfold check
  rcases expand_le (E := E) (src := src) (ext := ext) (safety := .safe) (eqL := eqL) (pg := pg) le with
    out | unfinished | eq
  · rw [out]
    exact .inr (.inl rfl)
  · rw [unfinished]
    exact .inr (.inr (.inl rfl))
  · rw [← eq]
    cases expand E f src ext .safe eqL pg with
    | error => exact .inr (.refl _)
    | ok q =>
      simp only [Except.map]
      rcases checkExpansion_mono (E := E) (eqL := eqL) (prior := prior)
          (p := q) (ext := ext) (pg := pg) le with out | same
      · rw [out]
        exact .inl rfl
      · rw [same]
        exact .inr (.refl _)

theorem check_mono (le : f ≤ g) (answer : check E eqL prior src f ext pg = x)
    (final : Settled x) : check E eqL prior src g ext pg = x := by
  have more := check_le (E := E) (eqL := eqL) (prior := prior) (src := src)
    (ext := ext) (pg := pg) le
  rw [answer] at more
  exact (((more.resolve_left final.1).resolve_left final.2.1).resolve_left final.2.2).symm

/-- Two settled answers for one source agree even at different bounds. -/
theorem check_unique (first : check E eqL prior src f ext pg = x)
    (second : check E eqL prior src g ext pg = y) (hx : Settled x) (hy : Settled y) :
    x = y := by
  rcases Nat.le_total f g with le | le
  · exact (check_mono le first hx).symm.trans second
  · exact first.symm.trans (check_mono le second hy)

theorem check_ok_mono (le : f ≤ g) (ok : check E eqL prior src f ext pg = .ok (.ok p)) :
    check E eqL prior src g ext pg = .ok (.ok p) :=
  check_mono le ok (by simp [Settled])

/-- A replay refusal precludes success at every source fuel bound. -/
theorem no_admission (refusal : check E eqL prior src f ext pg = .ok .no)
    (g : Nat) (p : Expansion) : check E eqL prior src g ext pg ≠ .ok (.ok p) := by
  intro ok
  have eq := check_unique refusal ok (by simp [Settled]) (by simp [Settled])
  cases eq

/-- An accepted source gives the typed construction, the exact public
interface and computation rules, and the same result at every greater
bound. The old equation list need only consist of allowed equations. -/
theorem admission (hL : ∀ df ∈ eqL, eqs df)
    (ok : check E eqL prior src f ext pg = .ok (.ok p)) :
    Checked ext pg E eqs f src p ∧
    (restore p).typeConstants ++ (restore p).ctorConstants ++ (restore p).recConstants =
      interface src p ∧
    Block.blockEqns (restore p) false = p.auxiliary.iotaRules.map (restoreEquation p) ∧
    ∀ g ≥ f, check E eqL prior src g ext pg = .ok (.ok p) := by
  have typed := check_sound hL ok
  exact ⟨typed,typed.correspondence.1,typed.correspondence.2,fun _ le => check_ok_mono le ok⟩

#print axioms check_unique
#print axioms no_admission
#print axioms admission

end Mettapedia.Languages.Lean.Spec.Nested
