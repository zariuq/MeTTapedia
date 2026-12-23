module

public import Mettapedia.Languages.MeTTa.PeTTa.Serial.Cases

/-!
# Reading the fields selected by PeTTa patterns

An already bound variable tests the input for equality. In either case
its lookup after a successful match is the corresponding field.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PeTTa.Serial

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open SpaceSemantics (Program)
open _root_.Mettapedia.Languages.MeTTa.PeTTa.Effects (State)
open EagerDFS (World Control Frame Branch pending closed controlImage LocalTransition)

open SpaceSemantics (matchValue)

variable {b bound : Subst} {x y v : Atom} {first rest : String}

theorem matched_variable (h : matchValue b (.var first) v = some bound) :
    bound.lookup first = some v := by
  cases known : b.lookup first with
  | none =>
    rw [fresh_value known h]
    simp [Subst.lookup]
  | some a =>
    have matched : (if v == a then some b else none) = some bound := by
      cases v <;> simpa [matchValue, Mettapedia.Languages.ProcessCalculi.MORK.matchAtom,
        known] using h
    split at matched
    · rename_i same
      cases matched
      rwa [beq_iff_eq.mp same]
    · contradiction

theorem bound_variable (h : SpaceSemantics.matchBinding b (.var first) v = some bound) :
    bound.lookup first = some v := by
  rw [SpaceSemantics.matchBinding_ordinary _ _ _ (by intro a eq; cases eq)] at h
  exact matched_variable h

theorem matched_cons (h : matchValue b (form "cons" [x,y]) v = some bound) :
    ∃ a as mid, v = .expression (a :: as) ∧ matchValue b x a = some mid ∧
      matchValue mid y (.expression as) = some bound := by
  cases SpaceSemantics.matchValue_sound h with
  | cons head tail =>
    exact ⟨_, _, _, rfl, SpaceSemantics.matchValue_complete head, SpaceSemantics.matchValue_complete tail⟩
  | expression plain _ => exact (plain _ _ rfl).elim
  | atomic plain _ => exact (plain _ rfl).elim

theorem matched_cons_vars
    (h : matchValue b (form "cons" [.var first, .var rest]) v = some bound) :
    ∃ a as, v = .expression (a :: as) ∧
      bound.lookup first = some a ∧ bound.lookup rest = some (.expression as) := by
  obtain ⟨a, as, _, rfl, head, tail⟩ := matched_cons h
  exact ⟨a, as, rfl,
    SpaceSemantics.matchValue_lookup_extends tail first a (matched_variable head), matched_variable tail⟩

end Mettapedia.Languages.MeTTa.PeTTa.Serial
