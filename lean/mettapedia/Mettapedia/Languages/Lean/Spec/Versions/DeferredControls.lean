module

import all Init.Data.ToString.Name
public import Mettapedia.Languages.Lean.Spec.Versions.DeferredHead
public import Mettapedia.Languages.Lean.Spec.Versions.ReuseControls

/-!
# Controls for delayed definition loading

The two histories used here are built from checked definitions. They
agree on signatures and the first equation, but disagree on the second.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Deferred.Controls

open _root_.Lean (Name)
open ReuseControls
local instance : DecidableEq Name := fun _ _ => decidable_of_iff _ nameEqB_iff
open Mettapedia.Machines ReadOnlyQuery ReadOnlyQueryDemand

def cold (_ : Name) := false
def start := Head.begin aliasTerm

theorem type_without_value :
    Derives (stage cold old) 0 .safe [] aliasTerm aliasTerm kind ∧
      Derives old 0 .safe [] aliasTerm aliasTerm kind := by
  have found : Check.constJ (stage cold old).visible 0 .safe `Alias [] [] = some kind := rfl
  have seen : Derives (stage cold old) 0 .safe [] aliasTerm aliasTerm kind :=
    Core.lift (Check.constJ_sound found)
  exact ⟨seen, accept seen⟩

/-- Sealing a deferred entry would give the wrong head even on this
well-typed example. The comparison with a sort needs both equations. -/
theorem sealed_changes_answer :
    Head.answer (stage cold old) 0 .safe 3 start = .ok aliasTerm ∧
    Head.answer old 0 .safe 3 start = .ok original ∧ aliasTerm ≠ original := by
  refine ⟨?_, before, by nofun⟩
  change Check.Res.ok (HeadMachine.Demand.answer (Delayed.load aliasTerm)) = _
  rw [HeadMachine.Demand.answer_eq, Delayed.Language.read_load]

theorem two_loads :
    (query cold old 0 .safe 3 start 0).2 = .error (`Alias, []) ∧
    (query cold old 0 .safe 3 start 1).2 = .error (`Leaf, []) ∧
    (query cold old 0 .safe 3 start 2).1 = [`Alias, `Leaf] ∧
    (query cold old 0 .safe 3 start 2).2 = .ok (.ok original) :=
  ⟨rfl, rfl, rfl, exact_result.mpr ⟨by decide +kernel, before⟩⟩

theorem wrong_provider :
    (query cold old 0 .safe 3 start 2).2 ≠ (query cold edit 0 .safe 3 start 2).2 := by
  have updated : (query cold edit 0 .safe 3 start 2).2 = .ok (.ok changed) :=
    exact_result.mpr ⟨by decide +kernel, after⟩
  rw [updated, two_loads.2.2.2]
  nofun

theorem missing_and_limited :
    (query cold Theory.empty 0 .safe 3 start 0).2 = .ok .no ∧
    (query cold old 0 .safe 2 start 2).2 = .ok .out ∧
    request cold old 0 .safe (`Alias, [.zero]) = some .absent :=
  ⟨rfl, exact_result.mpr ⟨by decide +kernel, exact_budget⟩, rfl⟩

/-- The permission on a partial definition would be lost if its
statement were treated as a safe assumption. -/
theorem partial_permission :
    let ci := ConstInfo.defnInfo `Loop 0 kind original .partial
    statement ci = ci ∧ ¬ constAllowed .safe ci ∧
      constAllowed .safe (.axiomInfo `Loop 0 kind false) := by
  exact ⟨rfl, fun h => h.2 rfl rfl, ⟨nofun, nofun⟩⟩

def joined := Name.str .anonymous ("a" ++ "." ++ "b")
def pair := Name.str (Name.str .anonymous "a") "b"

theorem printed_collision :
    joined ≠ pair ∧ joined.toString (escape := false) = pair.toString (escape := false) ∧
      Name.num .anonymous 7 ≠ Name.str .anonymous "7" := by
  refine ⟨?_, ?_, by nofun⟩
  · intro h
    cases h
  · rfl

/-- The same cell answers different arguments. The second occurrence
uses the answer for its own argument. A dotted component and a path
with two components still need separate cells. -/
def client : Program (Name × Bool) Bool (Bool × Bool) :=
  .read (joined, false) fun f =>
    .read (joined, !f) fun g =>
      if g then .read (pair, true) fun h => .pure (g, h) else .pure (g, true)

theorem one_load_per_name :
    Load.retry Prod.fst (fun k => if nameEqB k.1 joined then k.2 else false) client 2 (fun _ => none)
      = ([joined, pair], .ok (true, false)) := rfl

end Mettapedia.Languages.Lean.Spec.Revision.Deferred.Controls
