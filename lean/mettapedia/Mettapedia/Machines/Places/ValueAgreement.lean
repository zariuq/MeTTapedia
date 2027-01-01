module

public import Mettapedia.Machines.ImageVerdict
public import Mettapedia.Machines.Places.DirectOpening

/-!
# Finished pieces of a comparison under binders

The finished pieces may be named by any injective term numbering.
We may compare two such numbers conclusively, in either direction.
At an unfinished head the binding-tree observer exposes the head of
the image, including the binding arities of the fields. An expression
in operator position is a child if it can change during substitution.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Images

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting.Thinnings.ContextualPatterns
open Mettapedia.Machines.ImageAgreement

variable {H K : Type}

theorem internal (row : List (Term H)) {i d : Nat} (below : i < d) :
    fill row d (.idx i) = .idx i := by
  simp [fill, Term.substituteMany_idx, underBinders_eq, below]

theorem protected_body (row : List (Term H)) (d : Nat) (t : Term H)
    (protect : Term.supportedAt d t = true) : fill row d t = t :=
  unchanged ⟨.apply row, d, t⟩ (by simp [fixed, protect])

theorem lookup_iff {row : List (Term H)} {i d : Nat} {t : Term H}
    (outside : d ≤ i) (found : row[i-d]? = some t) :
    fill row d (.idx i) = t ↔ d = 0 ∨ Term.supportedAt 0 t = true := by
  rw [fill, Term.substituteMany_idx, underBinders_eq, ite_eq_right (Nat.not_lt.mpr outside),
    slots, found, Option.getD_some, lift_fixed_iff]

/-- At the root any value is ready, even if it is open. Below a
binder an unshifted value must be independent of that binder. -/
def finished (v : Binders.View (Term H)) : Option (Term H) :=
  if fixed v then some v.term else
  match v with
  | ⟨.apply row, d, .idx i⟩ =>
    if i < d then some (.idx i) else
    match row[i-d]? with
    | none => none
    | some t => if d == 0 || Term.supportedAt 0 t then some t else none
  | _ => none

theorem finished_read {v : Binders.View (Term H)} {t : Term H}
    (hit : finished v = some t) : read v = t := by
  unfold finished at hit
  split at hit
  · rename_i yes
    cases hit
    exact unchanged v yes
  · split at hit
    · split at hit
      · rename_i below
        cases hit
        exact internal _ below
      · rename_i outside
        split at hit
        · contradiction
        · rename_i _ found
          split at hit
          · rename_i lawful
            cases hit
            exact (lookup_iff (Nat.le_of_not_gt outside) found).mpr (by simpa using lawful)
          · contradiction
    · contradiction

variable [DecidableEq H]

def identifiers (code : Term H → K) (canonical : Function.Injective code) :
    Terminal (machine (H := H)) K where
  key v := (finished v).map code
  exactKey := by
    intro x y a b left right
    obtain ⟨u, fu, rfl⟩ := Option.map_eq_some_iff.mp left
    obtain ⟨v, fv, rfl⟩ := Option.map_eq_some_iff.mp right
    change code u = code v ↔ read x = read y
    rw [finished_read fu, finished_read fv, canonical.eq_iff]

/-- Both verdicts concern syntactic equality of the images. A negative
answer can still leave two definitionally equal terms. -/
theorem compare_rows [DecidableEq K] (code : Term H → K) (canonical : Function.Injective code)
    (allows : Binders.View (Term H) → Binders.View (Term H) → Bool)
    {space steps d : Nat} {ρ σ : List (Term H)} {x y : Term H} {answer : Bool}
    (ok : (identifiers code canonical).inspect allows space steps
      [(⟨.apply ρ, d, x⟩, ⟨.apply σ, d, y⟩)] = some answer) :
    (answer = true ↔ fill ρ d x = fill σ d y) ∧
      (answer = false ↔ fill ρ d x ≠ fill σ d y) :=
  (identifiers code canonical).final ok

omit [DecidableEq H] in
theorem below_cut (args : List (Term H)) (i d : Nat) (h : i < d) :
    finished ⟨.apply args, d, .idx i⟩ = some (.idx i) := by
  simp [finished, fixed, Term.supportedAt, h]

end Mettapedia.Machines.Delayed.BindingTrees.Images
