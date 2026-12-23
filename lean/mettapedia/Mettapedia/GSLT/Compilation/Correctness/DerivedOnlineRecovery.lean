module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineExchange

/-!
# What an extra proof exchange buys

The four-pair policy cannot answer without foresight. Postcompose it
with the certified exchange at the left box. This gives exactly the
six-pair policy, with both choices available in live operation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

open Exchange.Box (installed)
open _root_.CategoryTheory

abbrev L : Language := ⟨installed⟩
def early : L ⟶ L := interpreter identity demand
def late : L ⟶ L := interpreter identity unrestrictedSecond

theorem early_policy : early.carries = allows demand := by
  funext p q
  exact propext (full identity demand ((agrees ..).mp controls.1) p q)

theorem late_choices : admitted (allows unrestrictedSecond) identity = allows unrestrictedSecond := by
  have yes := congrArg (fun r : Bool × Bool × ℕ => r.2.1) three_cases.2.2
  exact (preservesAll_iff ..).mp yes

theorem late_policy : late.carries = allows unrestrictedSecond := by
  have seg := ((exact_past_future ..).mp late_choices).1
  have ok := (agrees identity unrestrictedSecond).mp ((verify_iff ..).mpr ((local_iff ..).mpr seg))
  funext p q
  exact propext (full _ _ ok p q)

theorem earlier_refused : ¬ ∃ u : Controller installed installed identity, Selects early.carries u := by
  rw [early_policy]
  exact family_only.2

theorem incomplete : ¬ Sustainable early := by
  change ¬ admitted early.carries identity = early.carries
  rw [early_policy]
  intro eq
  have hit : allows demand (firstBox .body) (firstBox .body) := List.mem_cons_self
  rw [← eq] at hit
  obtain ⟨u,yes,_⟩ := hit
  exact family_only.2 ⟨u,yes⟩

theorem complete : Sustainable late := by
  change admitted late.carries identity = late.carries
  rw [late_policy]
  exact late_choices

theorem completes : early ≫ Exchange.arrow toggle = late := by
  refine Arrow.ext rfl ?_
  funext p q
  apply propext
  change (∃ h, early.carries p h ∧ (Exchange.arrow toggle).carries h q) ↔ late.carries p q
  rw [late_policy,early_policy]
  have first := first_image _ _ turn_body
  have second := first_image _ _ turn_port
  have bothBody := pair_image _ _ .body turn_body
  have bothPort := pair_image _ _ (.port "y") turn_port
  constructor
  · rintro ⟨x,h,send⟩
    rw [Exchange.offered] at send
    simp only [allows,demand,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      simp only [first,second,bothBody,bothPort,Option.some.injEq] at send
      rcases send with rfl|rfl <;> simp [allows,unrestrictedSecond,flexible,demand]
  · intro h
    simp only [allows,unrestrictedSecond,flexible,List.mem_cons] at h
    rcases h with h | h | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨_,by simp [allows,demand],(Exchange.offered ..).mpr (Or.inr bothBody)⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj h
      exact ⟨_,by simp [allows,demand],(Exchange.offered ..).mpr (Or.inr bothPort)⟩
    · exact ⟨q,tail,Exchange.keep _ _⟩

end TwoBoxes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
