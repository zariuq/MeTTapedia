module

public import Mettapedia.Logic.TierZero.Certification.Systems.LeanLevels
public import Mettapedia.Languages.Lean.Spec.LevelFrontier

/-!
# Finite witnesses for the authored universe clauses

A maximum in the host of LeanLevels denotes a downward closed set.
The bucketed comparison retains only a finite antichain. The two
representations answer the same queries. An imax can use a sign
observation of its right operand even if its parameters are open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Certification.Systems.LeanLevels

open Lean4Lean (VLevel)
open Mettapedia.Languages.Lean.Spec
open LevelMaxima (Summand)
open LevelFrontier (frontier sign)

/-- Complete description of the potentially infinite semantic form by
the actual surviving summands. -/
theorem finite_form (u : VLevel) (a : Summand) :
    a ∈ (host.operation "level:form" [.level (.of u)]).asMaximum ↔
      a.Valid ∧ ∃ b ∈ frontier u, b.Covers a := by
  change a ∈ LevelMaxima.below (LevelMaxima.size u) ↔ _
  rw [LevelMaxima.mem_below]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro ⟨b, hb, ba⟩
    obtain ⟨c, hc, cb⟩ := LevelFrontier.witness (LevelFrontier.retains u) hb
    exact ⟨c, hc, cb.trans ba⟩
  · rintro ⟨b, hb, ba⟩
    exact ⟨b, (LevelFrontier.retains u).subset hb, ba⟩

theorem finite_order (u v : VLevel) :
    (host.operation "level:order" [host.operation "Below" [.level (.of u), .level (.of v)]]).holds ↔
      LevelFrontier.atMost u v :=
  (order_iff u v).trans (LevelFrontier.atMost_iff u v).symm

theorem finite_equality (u v : VLevel) :
    (host.operation "level:order" [host.operation "Same" [.level (.of u), .level (.of v)]]).holds ↔
      LevelFrontier.atMost u v ∧ LevelFrontier.atMost v u :=
  (equality_iff u v).trans (LevelFrontier.equality u v)

/-- Choose an existing level or a maximum only when the corresponding
observations justify it. Otherwise retain the dependent maximum. -/
def choose (u v : VLevel) : VLevel :=
  if !sign true v then v
  else if LevelFrontier.atMost u (.succ .zero) then v
  else if LevelFrontier.atMost u v then v
  else if sign false v then
    if LevelFrontier.atMost v u then u else .max u v
  else .imax u v

private theorem zero_test (v : VLevel) :
    (!sign true v) = true ↔ (Level.of v).AtMost (.of .zero) := by
  change _ ↔ ∀ ls, v.eval ls ≤ 0
  rw [Bool.not_eq_true', ← Bool.not_eq_true, LevelFrontier.sign_on]
  simp

private theorem one_test (v : VLevel) :
    sign false v ↔ (Level.of .zero).succ.AtMost (.of v) :=
  (LevelFrontier.sign_off v).trans (LevelFrontier.always v)

theorem finite_product (u v : VLevel) :
    (host.operation "level:product" [host.operation "Family" [.level (.of u), .level (.of v)]]) =
      .level (.of (choose u v)) := by
  classical
  change Value.level ((Level.of u).imax (Level.of v)) = _
  rw [product_level, choose]
  have one : Level.of (.succ .zero) = (Level.of .zero).succ := rfl
  simp only [zero_test, one_test, LevelFrontier.atMost_iff, ← Level.of_atMost, one]
  split_ifs <;> try rfl
  exact congrArg Value.level (Level.of_imax u v)

/-- Dropping the guarded fallback would allow a universe to be
positive when the codomain evaluates to zero. -/
theorem conditional_product :
    let u := VLevel.succ (.succ .zero)
    let v := VLevel.param 0
    (choose u v).eval [] ≠ (VLevel.max u v).eval [] := by
  have act (u v : VLevel) : Level.of (.imax u v) = Level.of (choose u v) :=
    (Level.of_imax u v).symm.trans (Value.level.inj (finite_product u v))
  dsimp only
  have val (u v : VLevel) : (VLevel.imax u v).eval [] = (choose u v).eval [] :=
    congrArg (fun l : Level => l.1 []) (act u v)
  rw [← val]
  have no := LevelMaxima.size_imax (.succ (.succ .zero)) (.param 0) []
  unfold LevelMaxima.size at no
  rw [no]
  simp [VLevel.eval, List.getD]

end Mettapedia.Logic.TierZero.Certification.Systems.LeanLevels
