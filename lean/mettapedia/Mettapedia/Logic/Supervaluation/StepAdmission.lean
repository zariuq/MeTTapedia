module

public import Mettapedia.Logic.Supervaluation
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.Frames

/-!
# The step's admission is a supervaluation

The completions of an equation store over indexed frames are its solutions into later frames. Semantic solvability
is realizability (`solvable_iff_realizable`), and an ask, an observation that holds at every solution, is the
settled answer `true` (`entails_iff_settles`). Asks persist along any morphism that maps the solutions of a later
store to solutions of the earlier one (`entails_along`): the general pullback of settled answers, which is what the
step's `cut_preserved` uses along a run.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.Supervaluation.StepAdmission

open Mettapedia.Logic.Supervaluation
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface

universe uO uT uH

variable {Obj : Type uO} {Tm : Obj → Type uT} {Hom : Obj → Obj → Type uH} (X : Frames Tm Hom)

/-- The completions of a store: its solutions into some later frame. -/
def solutions {a : Obj} (store : EquationStore (Tm a)) (c : Σ b, Hom a b) : Prop := X.Models c.2 store

/-- **Solvability is realizability.** -/
theorem solvable_iff_realizable {a : Obj} (store : EquationStore (Tm a)) :
    X.Solvable store ↔ Realizable (solutions X) store :=
  ⟨fun ⟨b, f, solved⟩ => ⟨⟨b, f⟩, solved⟩, fun ⟨⟨b, f⟩, solved⟩ => ⟨b, f, solved⟩⟩

open Classical in
/-- **An ask is the settled answer `true`**: the observation holds at every solution. -/
theorem entails_iff_settles {a : Obj} (store : EquationStore (Tm a)) (observation : (b : Obj) → Hom a b → Prop) :
    X.Entails store observation ↔ Settles (solutions X) (fun c => decide (observation c.1 c.2)) store true := by
  rw [settles_iff]
  exact ⟨fun asks c solved => decide_eq_true (asks c.1 c.2 solved),
    fun settled b f solved => of_decide_eq_true (settled ⟨b, f⟩ solved)⟩

/-- **Asks persist along morphisms**: if every solution of a later store, composed with `τ`, solves the earlier store,
the observation, read through `τ`, holds at every solution of the later store. -/
theorem entails_along {a a' : Obj} {store : EquationStore (Tm a)} {store' : EquationStore (Tm a')}
    (τ : Hom a a') (maps : ∀ b (g : Hom a' b), X.Models g store' → X.Models (X.comp g τ) store)
    {observation : (b : Obj) → Hom a b → Prop} (asks : X.Entails store observation) :
    X.Entails store' fun b g => observation b (X.comp g τ) := by
  classical
  have settled := (entails_iff_settles X store observation).mp asks
  have pulled := settled.pullback (admits' := solutions X) (t := store') (fun c => ⟨c.1, X.comp c.2 τ⟩)
    fun c solved => maps c.1 c.2 solved
  exact (entails_iff_settles X store' _).mpr pulled

end Mettapedia.Logic.Supervaluation.StepAdmission
