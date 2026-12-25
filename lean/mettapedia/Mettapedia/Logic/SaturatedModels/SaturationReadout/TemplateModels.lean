module

public import Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

/-!
# The parity template over all structures

`Str` is a structure for the template signature with arbitrary carrier, and `Str.Models` reads the clauses
of `prog` in it. On Herbrand structures this is the same as `isModel` (`herbrand_models_iff`), so the two
readings of the program are one program.

* A closed equality: `s(s(z)) = z` fails in every Herbrand structure and holds in the two-element model
  with `s` the swap, so it is independent over all models (`eq_independent`). Two terms in one state of
  an automaton need not be equal, and two different terms can be one element of a model.
* `fire` is independent over all models as well (`fire_independent_structures`).
* A transported equality: in every model where `s(z) = z`, `fire` holds (`transported_fire`). The parity
  automaton separates `s(z)` from `z`, so it is not a certificate for the program with that equation
  (`parity_rejects_equation`): the guard of `fire` changes with the identification.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.SaturatedModels.SaturationReadout.Template

open Mettapedia.Logic.LP
open Mettapedia.Logic.SaturatedModels.Regular
open Mettapedia.Logic.SaturatedModels.SaturationReadout

/-- A structure for the template signature. -/
structure Str where
  D : Type
  z : D
  s : D → D
  even : D → Prop
  odd : D → Prop
  fire : Prop
  pair : D → D → Prop

/-- The clauses of `prog`, read in a structure. -/
def Str.Models (M : Str) : Prop :=
  M.even M.z ∧ (∀ x, M.even x → M.even (M.s (M.s x))) ∧ (∀ x, M.even x → M.odd (M.s x)) ∧
    (∀ y, M.even y → M.odd y → M.fire) ∧ (M.fire → M.pair M.z M.z) ∧
    (∀ x y, M.pair x y → M.pair (M.s x) (M.s y))

/-- The Herbrand structure of an interpretation. -/
def herbrand (I : Interpretation sig) : Str :=
  ⟨G, gz, gs, fun t => evenG t ∈ I, fun t => oddG t ∈ I, fireG ∈ I, fun a b => pairG a b ∈ I⟩

theorem groundTerm_xt (g : Grounding sig) : g.groundTerm xt = g .x := rfl
theorem groundTerm_yt (g : Grounding sig) : g.groundTerm yt = g .y := rfl

/-- The structure reading and the Herbrand reading of the program agree. -/
theorem herbrand_models_iff (I : Interpretation sig) : (herbrand I).Models ↔ isModel (kbOf prog) I := by
  rw [isModel, T_P_LP_le_iff]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6⟩
    refine ⟨Set.empty_subset _, ?_⟩
    intro c g hc hbody
    have hc' : c = ⟨evenA zt, []⟩ ∨ c = ⟨evenA (st (st xt)), [evenA xt]⟩ ∨
        c = ⟨oddA (st xt), [evenA xt]⟩ ∨ c = ⟨fireA, [evenA yt, oddA yt]⟩ ∨ c = ⟨pairA zt zt, [fireA]⟩ ∨
        c = ⟨pairA (st xt) (st yt), [pairA xt yt]⟩ := by
      simpa [prog, kbOf] using hc
    rcases hc' with rfl | rfl | rfl | rfl | rfl | rfl
    · rw [groundAtom_evenA, groundTerm_zt]; exact h1
    · have hb := hbody _ (List.mem_singleton_self _)
      rw [groundAtom_evenA] at hb
      rw [groundAtom_evenA, groundTerm_st, groundTerm_st]
      exact h2 _ hb
    · have hb := hbody _ (List.mem_singleton_self _)
      rw [groundAtom_evenA] at hb
      rw [groundAtom_oddA, groundTerm_st]
      exact h3 _ hb
    · have he := hbody (evenA yt) (by simp)
      have ho := hbody (oddA yt) (by simp)
      rw [groundAtom_evenA] at he
      rw [groundAtom_oddA] at ho
      rw [groundAtom_fireA]
      exact h4 _ he ho
    · have hb := hbody _ (List.mem_singleton_self _)
      rw [groundAtom_fireA] at hb
      rw [groundAtom_pairA, groundTerm_zt]
      exact h5 hb
    · have hb := hbody _ (List.mem_singleton_self _)
      rw [groundAtom_pairA] at hb
      rw [groundAtom_pairA, groundTerm_st, groundTerm_st]
      exact h6 _ _ hb
  · rintro ⟨-, h⟩
    have mem : ∀ c ∈ prog, c ∈ (kbOf prog).prog := fun c hc => hc
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := h ⟨evenA zt, []⟩ (gr gz gz) (mem _ (by simp [prog])) (by simp)
      rwa [groundAtom_evenA] at this
    · intro x hx
      have := h ⟨evenA (st (st xt)), [evenA xt]⟩ (gr x x) (mem _ (by simp [prog]))
        (fun b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_evenA]; exact hx)
      rwa [groundAtom_evenA, groundTerm_st, groundTerm_st] at this
    · intro x hx
      have := h ⟨oddA (st xt), [evenA xt]⟩ (gr x x) (mem _ (by simp [prog]))
        (fun b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_evenA]; exact hx)
      rwa [groundAtom_oddA, groundTerm_st] at this
    · intro y he ho
      have := h ⟨fireA, [evenA yt, oddA yt]⟩ (gr y y) (mem _ (by simp [prog]))
        (by
          intro b hb
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
          rcases hb with rfl | rfl
          · rw [groundAtom_evenA]; exact he
          · rw [groundAtom_oddA]; exact ho)
      rwa [groundAtom_fireA] at this
    · intro hf
      have := h ⟨pairA zt zt, [fireA]⟩ (gr gz gz) (mem _ (by simp [prog]))
        (fun b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_fireA]; exact hf)
      rwa [groundAtom_pairA, groundTerm_zt] at this
    · intro x y hxy
      have := h ⟨pairA (st xt) (st yt), [pairA xt yt]⟩ (gr x y) (mem _ (by simp [prog]))
        (fun b hb => by
          simp only [List.mem_singleton] at hb
          subst hb
          rw [groundAtom_pairA]; exact hxy)
      rwa [groundAtom_pairA, groundTerm_st, groundTerm_st] at this

/-- The least model as a structure. -/
noncomputable def leastStr : Str := herbrand (leastHerbrandModel (kbOf prog))

theorem leastStr_models : leastStr.Models :=
  (herbrand_models_iff _).mpr (leastHerbrandModel_isModel _)

/-- The two-element model: `s` swaps, `even` is the starting element. -/
def z2 : Str := ⟨Bool, true, not, fun b => b = true, fun b => b = false, False, fun _ _ => False⟩

theorem z2_models : z2.Models := by
  refine ⟨rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; change x = true at hx; change (!(!x)) = true; rw [hx]; rfl
  · intro x hx; change x = true at hx; change (!x) = false; rw [hx]; rfl
  · intro y he ho; change y = true at he; change y = false at ho; rw [he] at ho; cases ho
  · intro h; exact h.elim
  · intro _ _ h; exact h.elim

/-- The one-element model in which every atom holds. -/
def topStr : Str := ⟨Unit, (), id, fun _ => True, fun _ => True, True, fun _ _ => True⟩

theorem topStr_models : topStr.Models :=
  ⟨trivial, fun _ _ => trivial, fun _ _ => trivial, fun _ _ _ => trivial, fun _ => trivial, fun _ _ _ => trivial⟩

/-- The closed equality `s(s(z)) = z`, over all models of the program. -/
def eqQuestion : Question Str := ⟨Str.Models, fun M => M.s (M.s M.z) = M.z⟩

theorem gs_gs_ne_gz : gs (gs gz) ≠ gz := fun h => by cases h

theorem eq_independent : (Reading.independent).Meaning eqQuestion :=
  independent_of_witnesses (M := z2) (N := leastStr) ⟨z2_models, rfl⟩ ⟨leastStr_models, gs_gs_ne_gz⟩

/-- `fire`, over all models of the program. -/
def fireStrQuestion : Question Str := ⟨Str.Models, fun M => M.fire⟩

theorem fire_independent_structures : (Reading.independent).Meaning fireStrQuestion :=
  independent_of_witnesses (M := topStr) (N := leastStr) ⟨topStr_models, trivial⟩
    ⟨leastStr_models, fire_absent⟩

/-- In every model in which `s(z) = z`, `fire` holds. -/
theorem transported_fire (M : Str) (hM : M.Models) (h : M.s M.z = M.z) : M.fire := by
  obtain ⟨h1, -, h3, h4, -, -⟩ := hM
  have ho : M.odd (M.s M.z) := h3 _ h1
  rw [h] at ho
  exact h4 _ h1 ho

/-- The parity automaton does not respect `s(z) = z`, so it is no certificate once that equation is part
of the program. -/
theorem parity_rejects_equation :
    ¬ parity.RespectsRules ({⟨st zt, zt⟩} : Set (Mettapedia.Logic.LP.FirstOrderRewriting.Equation sig)) := by
  intro h
  have := h ⟨st zt, zt⟩ rfl (fun _ => true)
  exact absurd this (by decide)

end Mettapedia.Logic.SaturatedModels.SaturationReadout.Template
