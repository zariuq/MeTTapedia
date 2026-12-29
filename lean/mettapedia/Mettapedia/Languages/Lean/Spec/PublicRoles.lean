module

public import Mettapedia.Languages.Lean.Spec.Versions.PublishedNames

/-!
# Recover a declaration name from its public role

Members and constructors stop at the public prefix, even when a
normalized presentation inserts further copies. Every recursor of
the expanded block has a public name. Constructor ordinals are local
to a member of their block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.PublicRoles

open _root_.Lean (Name)
open Revision.BlockNames (Role find)
open Revision.PublishedNames (names entries)
open Revision
open ConstructorOrder (Slot)
open Revision.CanonicalRecursion (display)

variable {d : InductDecl} {i j : Nat} {n m : Name} {r : Role}

def resolve (d : InductDecl) : Role → Option Name
  | .member j => if j < d.norig then some (d.typeName j) else none
  | .ctor j i => if j < d.norig then do
      let family ← d.types[j]?
      let ctor ← family.ctors[i]?
      return ctor.name
    else none
  | .recursor j => if j < d.ntypes then some (d.recNameOf j) else none

theorem inverse (unique : (names d).Nodup) :
    resolve d r = some n ↔ find n (entries d) = some r := by
  cases r with
  | member j =>
    rw [PublishedNames.member_iff unique,resolve]
    split <;> rename_i bound <;> simp [bound]
  | recursor j =>
    rw [PublishedNames.recursor_iff unique,resolve]
    split <;> rename_i bound <;> simp [bound]
  | ctor j i =>
    rw [PublishedNames.constructor_iff unique,resolve]
    split
    · rename_i bound
      simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq]
      constructor
      · rintro ⟨t,here,c,atCtor,rfl⟩
        exact ⟨bound,c,ConstructorOrder.member.mpr ⟨t,here,atCtor⟩,rfl⟩
      · rintro ⟨_,c,slot,rfl⟩
        obtain ⟨t,here,atCtor⟩ := ConstructorOrder.member.mp slot
        exact ⟨t,here,c,atCtor,rfl⟩
    · rename_i no
      simp [no]

theorem entry (unique : (names d).Nodup) :
    resolve d r = some n ↔ (n,r) ∈ entries d :=
  (inverse unique).trans (PublishedNames.find_iff unique)

theorem name_unique (unique : (names d).Nodup)
    (first : find n (entries d) = some r) (second : find m (entries d) = some r) :
    n = m :=
  Option.some.inj (((inverse unique).mpr first).symm.trans ((inverse unique).mpr second))

theorem domain (unique : (names d).Nodup) :
    (∃ r, resolve d r = some n) ↔ n ∈ names d := by
  constructor
  · rintro ⟨r,h⟩
    exact List.mem_map.mpr ⟨_,(entry unique).mp h,rfl⟩
  · intro h
    obtain ⟨⟨a,r⟩,found,rfl⟩ := List.mem_map.mp h
    exact ⟨r,(entry unique).mpr found⟩

theorem normalize (unique : (names d).Nodup) (r : Role) :
    resolve (display d) r = resolve d r := by
  have preserve : names (display d) = names d := by
    rw [names,PublishedNames.displayed_entries]
    rfl
  have unique' : (names (display d)).Nodup := preserve.symm ▸ unique
  apply Option.ext
  intro x
  rw [entry unique',entry unique,PublishedNames.displayed_entries]

theorem copy (hidden : d.norig ≤ j) (inside : j < d.ntypes) :
    resolve d (.member j) = none ∧ (∀ i, resolve d (.ctor j i) = none) ∧
    resolve d (.recursor j) = some (d.recNameOf j) := by
  simp [resolve,inside,Nat.not_lt_of_ge hidden]

theorem all_records {v : Revision} {r : Revision.Layout.Request} (matched : r.Matches v)
    (unique : (r.records.map ConstInfo.name).Nodup) :
    (∃ role, resolve r.d role = some n) ↔ n ∈ r.records.map ConstInfo.name := by
  rw [← PublishedNames.records matched] at unique ⊢
  exact domain unique

end Mettapedia.Languages.Lean.Spec.PublicRoles
