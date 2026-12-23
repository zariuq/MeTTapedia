module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedOnlineRecovery

/-!
# One ind-morphism with two different online outcomes

The earlier leg has no controller covering both continuations. A single
exchange of binder proofs changes exactly the permissions needed to
serve every input online. The two legs represent the same map. Taking
only the online choices before making the comparison loses information.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Live (word)

variable {A B C : Stage} {f : State A → State B} {g : State B → State C}

namespace TwoBoxes

open _root_.CategoryTheory
open Mettapedia.CategoryTheory (IndDiagram)
open Mettapedia.CategoryTheory.IndDiagram (Represents)
open Exchange.Box (installed)
open Exchange (topOnly stopped)
open Derived.Growth (strict)

noncomputable section

def submit : IndDiagram.Family (topOnly toggle) (stopped toggle) where
  stage _ := 0
  leg _ := early
  commutes := by
    intro i j v
    obtain rfl : i = j := Subsingleton.elim _ _
    erw [show v = 𝟙 i from Subsingleton.elim _ _,(topOnly toggle).F.map_id,Category.id_comp]
    exact ⟨0,𝟙 _,𝟙 _,rfl⟩

theorem first_leg (i : (topOnly toggle).I) : Represents submit.hom i 0 early :=
  submit.rep i

theorem next_leg (i : (topOnly toggle).I) : Represents submit.hom i 1 late := by
  let u := Exchange.last 0
  have grow : (stopped toggle).F.map u = Exchange.arrow toggle := by
    change (if (0 : Fin 2) = 1 then 𝟙 L else Exchange.arrow toggle) = _
    rw [ite_eq_right (by decide : (0 : Fin 2) ≠ 1)]
  have ok := later (first_leg i) u
  erw [grow,completes] at ok
  exact ok

theorem stagewise : Stagewise submit.hom := fun i => ⟨1,late,next_leg i,complete⟩

theorem grows : Transition (stopped toggle) := exchanges toggle _

def options (b : L ⟶ L) : Set (History installed) :=
  {q | admitted b.carries b.term (firstBox .body) q}

theorem early_empty : options early = ∅ := by
  ext q
  exact ⟨fun ⟨u,h,_⟩ => False.elim (earlier_refused ⟨u,h⟩),fun h => False.elim h⟩

theorem late_hit : firstBox .body ∈ options late := by
  change admitted late.carries late.term _ _
  rw [show admitted late.carries late.term = late.carries from complete,late_policy]
  exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)

/-- Computing online choices on an arbitrary representative and
packing the result is not a map on ind-morphisms. -/
theorem different :
    strict.pack (stopped toggle) 0 (options early) ≠
      strict.pack (stopped toggle) 1 (options late) := by
  intro same
  obtain ⟨k,u,v,e⟩ := (strict.pack_eq ..).mp same
  have carried := Exchange.fixed toggle v (firstBox .body)
  have visible : firstBox .body ∈
      histories.direct ((stopped toggle).F.map v) (options late) :=
    ⟨_,late_hit,carried⟩
  erw [← e,early_empty,histories.direct_empty] at visible
  exact visible

theorem no_independent_value :
    ¬ ∃ value : Derived.Growth.Options (stopped toggle),
      ∀ j (b : (topOnly toggle).F.obj 0 ⟶ (stopped toggle).F.obj j),
        Represents submit.hom 0 j b → strict.pack (stopped toggle) j (options b) = value := by
  rintro ⟨v,h⟩
  exact different ((h 0 early (first_leg 0)).trans (h 1 late (next_leg 0)).symm)

end

end TwoBoxes

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Prefixes.Online
