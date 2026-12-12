module

public import Mathlib.Data.List.Nodup
public import Mettapedia.Machines.Storage.Regions

/-!
# Interning of immutable keys

An interner presents a partial read map with one live handle per key.
Successful operations preserve every earlier reading. The reference
pool allocates natural handles and can serve any decidable key type.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Storage.Interning

variable {Store Handle Key Error : Type*}

def Canonical (read : Handle → Option Key) : Prop :=
  ∀ ⦃left right key⦄, read left = some key → read right = some key → left = right

structure Result (read : Store → Handle → Option Key) (before : Store) (key : Key) where
  store : Store
  handle : Handle
  retained : Regions.Extends (read before) (read store)
  stored : read store handle = some key
  canonical : Canonical (read store)

structure Interface (Store Handle Key Error : Type*) where
  read : Store → Handle → Option Key
  intern (store : Store) (key : Key) : Except Error (Result read store key)

variable {read : Store → Handle → Option Key} {before : Store} {key : Key}

theorem Result.reuses (result : Result read before key) {handle : Handle}
    (known : read before handle = some key) : result.handle = handle :=
  result.canonical result.stored (result.retained known)

theorem Result.fresh (result : Result read before key)
    (missing : ∀ handle, read before handle ≠ some key) :
    read before result.handle = none := by
  cases found : read before result.handle with
  | none => rfl
  | some previous =>
    have same := Option.some.inj ((result.retained found).symm.trans result.stored)
    exact (missing result.handle (by simpa only [same] using found)).elim

theorem Result.handle_eq_iff (first : Result read before key) {other : Key}
    (second : Result read first.store other) : first.handle = second.handle ↔ key = other := by
  constructor
  · intro same
    have stored := second.retained first.stored
    rw [same] at stored
    exact Option.some.inj (stored.symm.trans second.stored)
  · rintro rfl
    exact (second.reuses first.stored).symm

structure Pool (Key : Type*) where
  values : Array Key := #[]
  unique : values.toList.Nodup := by simp

def Pool.lookup (pool : Pool Key) : Nat → Option Key
  | 0 => none
  | index + 1 => pool.values[index]?

theorem Pool.extends_of_prefix {before after : Pool Key}
    (kept : before.values.toList <+: after.values.toList) :
    Regions.Extends before.lookup after.lookup := by
  intro handle value stored
  cases handle with
  | zero => cases stored
  | succ index =>
    have known : before.values.toList[index]? = some value := by simpa [Pool.lookup] using stored
    obtain ⟨suffix, layout⟩ := kept
    have found : after.values.toList[index]? = some value := by
      rw [← layout, List.getElem?_append_left (List.getElem?_eq_some_iff.mp known).1, known]
    simpa [Pool.lookup] using found

theorem Pool.canonical (pool : Pool Key) : Canonical pool.lookup := by
  intro left right value first second
  cases left with
  | zero => cases first
  | succ l =>
    cases right with
    | zero => cases second
    | succ r =>
      have atLeft : pool.values.toList[l]? = some value := by simpa [Pool.lookup] using first
      have atRight : pool.values.toList[r]? = some value := by simpa [Pool.lookup] using second
      exact congrArg Nat.succ (pool.unique.eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp atLeft).1
        (atLeft.trans atRight.symm))

def Pool.intern [DecidableEq Key] (pool : Pool Key) (key : Key) : Result Pool.lookup pool key :=
  match found : pool.values.findIdx? (· == key) with
  | some index => by
    refine ⟨pool, index + 1, .refl _, ?_, pool.canonical⟩
    obtain ⟨inside, same, _⟩ := Array.findIdx?_eq_some_iff_getElem.mp found
    exact Array.getElem?_eq_some_iff.mpr ⟨inside, beq_iff_eq.mp same⟩
  | none => by
    have fresh : key ∉ pool.values.toList := by
      intro stored
      have mismatch := (Array.findIdx?_eq_none_iff.mp found) key (Array.mem_toList_iff.mp stored)
      simp at mismatch
    let updated : Pool Key := ⟨pool.values.push key, by
      rw [Array.toList_push]
      refine List.nodup_append.mpr ⟨pool.unique, by simp, ?_⟩
      intro old present new singleton same
      exact fresh ((same.trans (List.mem_singleton.mp singleton)) ▸ present)⟩
    refine ⟨updated, pool.values.size + 1, Pool.extends_of_prefix ?_, ?_, updated.canonical⟩
    · simp [updated]
    · simp [Pool.lookup, updated]

def Pool.interface [DecidableEq Key] : Interface (Pool Key) Nat Key Empty where
  read := Pool.lookup
  intern pool key := .ok (pool.intern key)

section Controls

private def first := ({} : Pool Nat).intern 4
private def retained := first.store.intern 4
private def second := retained.store.intern 9

example : first.handle = retained.handle ∧ first.handle ≠ second.handle ∧
    second.store.lookup first.handle = some 4 ∧ second.store.lookup second.handle = some 9 := by
  decide +kernel

end Controls

end Mettapedia.Machines.Storage.Interning
