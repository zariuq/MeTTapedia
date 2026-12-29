module

public import Mettapedia.OSLF.MeTTaIL.PremiseScope

/-!
# Transporting a remainder through a change of notation

Whether a head is a bound variable and the elements of a closed
collection are the two observations needed by the request reader.
A map preserving both commutes with the contribution of the tail
whenever the passage for individual operands commutes with it.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.ReferenceStep

open Syntax

def boundHead : Pattern → Bool
  | .bvar _ => true
  | _ => false

theorem remainder_view (k : CollType) (name : String) (act : Pattern → Option Pattern) (p : Pattern) :
    restContribution k name act p =
      if boundHead p then some (asRemainder name ((act p).bind (closedElements k))) else
        match closedElements k p with
        | some xs => (xs.mapM act).map fun ys => (ys, none)
        | none => some ([], some name) := by
  cases p <;> try rfl
  rename_i kind xs tail
  cases tail <;> try rfl
  simp only [restContribution, boundHead, closedElements, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

variable (φ : Pattern → Pattern) {act act' : Pattern → Option Pattern}

theorem members_map (send : ∀ v, act' (φ v) = (act v).map φ) (xs : List Pattern) :
    (xs.map φ).mapM act' = (xs.mapM act).map (List.map φ) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    rw [List.map_cons, List.mapM_cons, List.mapM_cons, send, ih]
    cases act p <;> cases ps.mapM act <;> rfl

theorem restContribution_map (k : CollType) (name : String)
    (index : ∀ p, boundHead (φ p) = boundHead p)
    (list : ∀ p, closedElements k (φ p) = (closedElements k p).map (List.map φ))
    (send : ∀ v, act' (φ v) = (act v).map φ) (p : Pattern) :
    restContribution k name act' (φ p) =
      (restContribution k name act p).map (fun r => (r.1.map φ, r.2)) := by
  rw [remainder_view, remainder_view, index, list]
  split
  · rw [send]
    cases act p with
    | none => rfl
    | some v =>
      simp only [Option.map_some, Option.bind_some, list]
      cases closedElements k v <;> rfl
  · cases closedElements k p with
    | none => rfl
    | some xs =>
      simp only [Option.map_some, members_map φ send]
      cases xs.mapM act <;> rfl

end Mettapedia.OSLF.MeTTaIL.ReferenceStep
