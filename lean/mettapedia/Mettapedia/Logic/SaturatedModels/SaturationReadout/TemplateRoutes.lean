module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.TemplateModels
public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Branches

/-!
# Two routes over the parity template

The problem `examples/routes.p`: the parity clauses, `route_a ∨ route_b`, `¬ route_a ∨ ¬ route_b`,
`route_a → odd(z)`, `route_b → even(s(z))`. Exactly one route is authorized.

* `fire` holds in every model, by cases on the route (`fire_by_cases`): on route a through `odd(z)`, on
  route b through `even(s(z))` and `odd(s(z))`. No single derivation serves both.
* `odd(z)` is independent (`oddz_independent`): it holds on route a and fails in a model of route b.
* The two routes cannot be merged (`no_merge`).
* Reading one branch as the cover would make `odd(z)` look entailed (`overlooked_branch`): it holds in
  every model of route a, and not in every model.
* The learned constraint `¬ route_b` is not a consequence (`spurious_constraint`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

open Mettapedia.Logic.SaturatedModels.SaturationReadout

/-- A structure with the two route atoms. -/
structure RStr extends Str where
  routeA : Prop
  routeB : Prop

/-- The clauses of `routes.p`, read in a structure. -/
def RStr.Models (M : RStr) : Prop :=
  M.toStr.Models ∧ (M.routeA ∨ M.routeB) ∧ ¬ (M.routeA ∧ M.routeB) ∧
    (M.routeA → M.odd M.z) ∧ (M.routeB → M.even (M.s M.z))

/-- `fire` in every model, by cases on the route. -/
theorem fire_by_cases (M : RStr) (h : M.Models) : M.fire := by
  obtain ⟨⟨h1, -, h3, h4, -, -⟩, hr, -, ha, hb⟩ := h
  rcases hr with hA | hB
  · exact h4 _ h1 (ha hA)
  · exact h4 _ (hb hB) (h3 _ h1)

/-- The two branches of the cover. -/
def routeA (M : RStr) : Prop := M.Models ∧ M.routeA
def routeB (M : RStr) : Prop := M.Models ∧ M.routeB

theorem routes_cover (M : RStr) (h : M.Models) : ∃ b ∈ [routeA, routeB], b M := by
  rcases h.2.1 with hA | hB
  · exact ⟨routeA, by simp, h, hA⟩
  · exact ⟨routeB, by simp, h, hB⟩

theorem no_merge (M : RStr) (h : M.Models) : ¬ (M.routeA ∧ M.routeB) := h.2.2.1

/-- Route a: every atom true except `route_b`. -/
def modelA : RStr := { topStr with routeA := True, routeB := False }

theorem modelA_models : modelA.Models :=
  ⟨topStr_models, Or.inl trivial, fun h => h.2, fun _ => trivial, fun h => h.elim⟩

/-- Route b over the natural numbers: every number even, the positive ones odd, `pair` the equality. -/
def modelB : RStr :=
  { D := ℕ, z := 0, s := Nat.succ, even := fun _ => True, odd := fun n => 0 < n, fire := True,
    pair := fun a b => a = b, routeA := False, routeB := True }

theorem modelB_models : modelB.Models := by
  refine ⟨⟨trivial, fun _ _ => trivial, fun _ _ => Nat.succ_pos _, fun _ _ _ => trivial, fun _ => rfl,
    fun _ _ h => by simp only [modelB] at h ⊢; omega⟩, Or.inr trivial, fun h => h.1, fun h => h.elim,
    fun _ => trivial⟩

/-- `odd(z)` is independent. -/
theorem oddz_independent : (∃ M : RStr, M.Models ∧ M.odd M.z) ∧ (∃ M : RStr, M.Models ∧ ¬ M.odd M.z) :=
  ⟨⟨modelA, modelA_models, trivial⟩, ⟨modelB, modelB_models, Nat.lt_irrefl 0⟩⟩

/-- On route a, `odd(z)` holds in every model; taking route a as the whole cover would read it as entailed. -/
theorem overlooked_branch : (∀ M : RStr, routeA M → M.odd M.z) ∧ ¬ (∀ M : RStr, M.Models → M.odd M.z) :=
  ⟨fun _ h => h.1.2.2.2.1 h.2, fun h => oddz_independent.2.elim fun N ⟨hN, hn⟩ => hn (h N hN)⟩

/-- `¬ route_b` is not a consequence: it fails in the model of route b. -/
theorem spurious_constraint : ¬ ∀ M : RStr, M.Models → ¬ M.routeB :=
  fun h => h modelB modelB_models trivial

/-- `fire` follows over the cover, as an instance of `cover_entails`. -/
theorem fire_over_cover : ∀ M : RStr, M.Models → M.fire :=
  cover_entails RStr.Models [routeA, routeB] routes_cover (fun M => M.fire) (by
    intro b hb M hM
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> exact fire_by_cases M hM.1)

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
