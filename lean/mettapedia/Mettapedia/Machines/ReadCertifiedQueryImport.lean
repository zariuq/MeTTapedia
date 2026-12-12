module

public import Mettapedia.Machines.ReadCertifiedQueryReuse
public import Mettapedia.Machines.ReadOnlyQuery.RecordedReplay

/-!
# Importing a read-certified query entry

An external entry gains historical provenance by checking its full observation
against the program identified by the supplied authority and the recorded
snapshot. The result is a captured entry for the existing reuse interface.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadCertifiedQueryReuse

open ReadOnlyQuery

universe u v w x y

variable {Authority : Type u} {Query : Type v} {Key : Type w} {Value : Type x} {Answer : Type y}
variable [DecidableEq Authority] [DecidableEq Key] [DecidableEq Value] [DecidableEq Answer]

def admitRecorded (family : Authority → Query → Program Key Value Answer)
    (authority : Authority) (store : Key → Value)
    (entry : Entry Authority Query Key Value Answer) :
    Option (Supported.Captured (programObserver family)) :=
  if valid : entry.authority = authority ∧
      checkObservation store (family authority entry.key) entry.value = true then
    some ⟨entry, ⟨(authority, store), valid.1,
      ((checkObservation_iff _ _ _).mp valid.2).symm⟩⟩
  else none

theorem admitRecorded_isSome_iff (family : Authority → Query → Program Key Value Answer)
    (authority : Authority) (store : Key → Value)
    (entry : Entry Authority Query Key Value Answer) :
    (admitRecorded family authority store entry).isSome = true ↔
      entry.authority = authority ∧ run store (family authority entry.key) = entry.value := by
  constructor
  · intro accepted
    unfold admitRecorded at accepted
    split at accepted
    · rename_i valid
      exact ⟨valid.1, (checkObservation_iff _ _ _).mp valid.2⟩
    · simp at accepted
  · rintro ⟨sameAuthority, observed⟩
    have checked := (checkObservation_iff _ _ _).mpr observed
    simp [admitRecorded, sameAuthority, checked]

end Mettapedia.Machines.ReadCertifiedQueryReuse
