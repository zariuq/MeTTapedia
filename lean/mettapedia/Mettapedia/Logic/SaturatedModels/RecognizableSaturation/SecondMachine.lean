module

public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedInstances
public import Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedSaturation

/-!
# A second rule system without computable models

`System.tag` puts every configuration under the tag `p(l, _)`: a rule `step(a) = b` becomes
`step(p(l, a)) = p(l, b)`, and the outputs become `p(l, o₀)` and `p(l, o₁)`. Every computation of
the original system is a computation of the tagged one (`System.tag_steps`), so a computable
separator for the tagged system gives one for the original (`separable_of_tag`).

`machine2` is the universal machine under the tag: 18 other rules and other outputs. Its clocked
theory has models, none computable, and the final set of its clocked run is saturated
(`machine2_facts`). The inseparability witness is that of the universal machine composed with the
computable map `x ↦ p(l, x)`; the general theorem `computable_model_iff` does the rest. This is the
second hard instance of that theorem; a second universal machine with its own simulation proof
is not given here.
-/

@[expose] public section

set_option autoImplicit false

open Mettapedia.Logic.SaturatedModels.RecognizableSaturation.EqFree
open Relation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Superposition (SelSaturated)

namespace Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

/-- Every configuration under the tag `p(l, _)`. -/
def System.tag (S : System) : System where
  rules := S.rules.map fun r => (.pair .leaf r.1, .pair .leaf r.2)
  out0 := .pair .leaf S.out0
  out1 := .pair .leaf S.out1

theorem System.tag_step {S : System} {x y : BTree} (h : S.Step x y) :
    S.tag.Step (.pair .leaf x) (.pair .leaf y) := by
  obtain ⟨r, hr, θ, rfl, rfl⟩ := h
  exact ⟨(.pair .leaf r.1, .pair .leaf r.2), List.mem_map.mpr ⟨r, hr, rfl⟩, θ, rfl, rfl⟩

theorem System.tag_steps {S : System} {x y : BTree} (h : ReflTransGen S.Step x y) :
    ReflTransGen S.tag.Step (.pair .leaf x) (.pair .leaf y) := by
  induction h with
  | refl => exact .refl
  | tail _ step ih => exact .tail ih (System.tag_step step)

/-- A computable separator for the tagged system gives one for the original. -/
theorem separable_of_tag {S : System} (hS : S.Deterministic) (hT : S.tag.Deterministic)
    (h : Separable S.tag) : Separable S := by
  obtain ⟨R, hR, h0, h1⟩ := h
  obtain ⟨f, hf, rfl⟩ := ComputablePred.computable_iff.mp hR
  refine ⟨fun x => f (.pair .leaf x) = true, ComputablePred.computable_iff.mpr
    ⟨fun x => f (.pair .leaf x), hf.comp (primrec_pair.comp (Primrec.const _) Primrec.id).to_comp, rfl⟩,
    fun x hx => h0 _ ?_, fun x hx => h1 _ ?_⟩
  · exact hT.reach_iff.mpr (System.tag_steps (hS.reach_iff.mp hx))
  · exact hT.reach_iff.mpr (System.tag_steps (hS.reach_iff.mp hx))

/-- The universal machine under the tag. -/
def machine2 : System := machine.tag

theorem machine2_check : machine2.check 7 = true := by decide

theorem machine2_deterministic : machine2.Deterministic := System.deterministic_of_check machine2_check

theorem machine2_not_separable : ¬ Separable machine2 := fun h =>
  machine_not_separable (separable_of_tag machine_deterministic machine2_deterministic h)

theorem machine2_no_computable (d : Bool) :
    ¬ ∃ (I : Structure) (_ : Primcodable I.D),
      Theory machine2 ⟨d, true, true⟩ I ∧ ComputableModel I :=
  fun h => machine2_not_separable ((computable_model_iff machine2_deterministic d).mp h)

/-- **A second machine with the same outcome.** It has other rules than the universal machine; its
clocked theory has models but no computable one; the final set of its clocked run is saturated; and
without `h0 ≠ h1` and one separator clause it has a finite model. -/
theorem machine2_facts :
    machine2.rules ≠ machine.rules ∧
    (∃ I, Theory machine2 ⟨true, true, true⟩ I) ∧
    (¬ ∃ (I : Structure) (_ : Primcodable I.D),
      Theory machine2 ⟨true, true, true⟩ I ∧ ComputableModel I) ∧
    SelSaturated (Clauses.selection machine2) (Clauses.final machine2) :=
  ⟨by decide, exists_model machine2_deterministic _, machine2_no_computable true,
    Clauses.saturated (Clauses.orthogonal_of_check machine2_check)⟩

end Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine

#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.separable_of_tag
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.machine2_no_computable
#print axioms Mettapedia.Logic.SaturatedModels.RecognizableSaturation.ClockedMachine.machine2_facts
