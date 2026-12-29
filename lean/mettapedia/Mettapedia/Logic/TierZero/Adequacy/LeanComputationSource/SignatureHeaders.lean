module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentSignatures
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilySchedules

/-!
# Signatures before attaching computational laws

Forgetting registrations keeps the entries, the quotient marker,
the revision and the permissions. This operation preserves independent
joins. A valid theory with no active equations already has no
registrations, so this operation leaves that theory unchanged.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory Grows)
open _root_.Lean (Name)

namespace IndependentSignatures

open FamilySchedules (Holds Fact)

variable {a b t u : Theory}

def headers (t : Theory) := { t with registered := fun _ _ => False }

theorem header_growth (more : Grows a t) : Grows (headers a) (headers t) where
  revision := more.revision
  projection := more.projection
  names := more.names
  features := more.features
  equations := by nofun

theorem no_laws (t : Theory) (df : Equation) : ¬ (headers t).equations df := by
  rintro ⟨_,bad,_⟩
  cases bad

theorem Join.headers (parts : Join a b t) :
    Join (headers a) (headers b) (headers t) :=
  ⟨header_growth parts.left,header_growth parts.right,parts.cover,parts.apart,
    parts.first,parts.second,fun ⦃_⦄ law => (no_laws t _ law).elim⟩

theorem fixed (valid : t.Valid) (quiet : ∀ df, ¬ t.equations df) : headers t = t := by
  refine FamilySchedules.determined ?_ rfl rfl
  intro fact
  cases fact with
  | record | quotient | features => rfl
  | equation o df =>
    exact iff_of_false (by nofun) (fun seen => quiet df ⟨o,seen,valid.active seen⟩)

theorem grows (older : Grows u a) (newer : Grows u t)
    (keep : ∀ f : Fact, Holds a f → Holds t f) : Grows a t where
  revision := older.revision.symm.trans newer.revision
  projection := older.projection.symm.trans newer.projection
  names := {
    lookup := fun h => keep (.record _ _) h
    quotInit := keep .quotient }
  features _ _ h := keep (.features _ _) h
  equations _ _ h := keep (.equation _ _) h

theorem Join.exclusive (parts : Join a b t) {n : Name} {c d : ConstInfo}
    (left : a.visible.lookup n = some c) (right : b.visible.lookup n = some d) : False := by
  rw [parts.apart right] at left
  cases left

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
