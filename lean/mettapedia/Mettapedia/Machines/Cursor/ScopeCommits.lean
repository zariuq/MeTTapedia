module

public import Mettapedia.Machines.Cursor.ScopeChoices

/-!
# Each match takes one enclosing occurrence

At a snapshot the left labels denote existing occurrences. A new
occurrence has a fresh identity indexed by the chosen match. Its
payload may be the next private bag, a public answer, or nothing at
all. A closed owner has no remaining private occurrence.

The payload type is unrestricted. In particular a scoped term can
carry a continuation or a bag of scoped terms. This construction
does not inspect or identify payloads when testing for conflict.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.JointChoices.Enclosure

open Mettapedia.Languages.ProcessCalculi.MeTTaCalculus.OccurrenceCommits

variable {A K R : Type} [DecidableEq A] [DecidableEq K]

def commit (owner : A → K) (publish : A → Bool) (x : A) : Commit (K ⊕ A) R :=
  ⟨{.inl (owner x)},∅,if publish x then {.inr x} else ∅,[]⟩

def store (keys : Finset K) : Finset (K ⊕ A) := keys.image Sum.inl

@[simp] theorem present (keys : Finset K) (k : K) :
    (Sum.inl k : K ⊕ A) ∈ store keys ↔ k ∈ keys := by simp [store]

@[simp] theorem future (keys : Finset K) (a : A) : Sum.inr a ∉ store keys := by simp [store]

variable (owner : A → K) (publish : A → Bool) (label : K ⊕ A → R)
    {active : Finset A} {keys : Finset K}

theorem isolated (offered : ∀ i ∈ active, owner i ∈ keys) :
    Isolated label (commit owner publish) (Sum.inl ∘ owner) (store keys) active where
  enabled := by
    intro i hi
    refine ⟨?_,?_,?_,?_,?_⟩
    · simp [commit,offered i hi]
    · simp [commit]
    · simp [commit]
    · cases h : publish i <;> simp [commit,h]
    · simp [commit]
  takes := fun _ _ => rfl
  privateRead := by simp [commit]
  positive := fun _ _ => rfl
  allocations := by
    intro i _ j _ diff
    cases a : publish i <;> cases b : publish j <;> simp [commit,a,b,diff]

theorem ring (offered : ∀ i ∈ active, owner i ∈ keys) (t : Finset A) :
    t ∈ (claims label (commit owner publish)).search (active) ∅ ↔
      OneEach owner active t := by
  rw [(isolated owner publish label offered).maximal]
  simp [OneEach,Set.InjOn]

/-- Every originally enabled owner disappears, including when its last
act produces no reply. Disabled neighbors are left intact. -/
theorem removed (offered : ∀ i ∈ active, owner i ∈ keys) {t : Finset A}
    (picked : t ∈ (claims label (commit owner publish)).search active ∅)
    (xs : List A) (unique : xs.Nodup) (used : xs.toFinset = t) (k : K) :
    Sum.inl k ∈ fireList (store keys) (xs.map (commit (R := R) owner publish)) ↔
      k ∈ keys ∧ ¬∃ i ∈ active, owner i = k := by
  rw [(final_store label _ (isolated owner publish label offered).enabled picked xs unique used).2]
  have presentBefore : Sum.inl k ∈ takenOf (xs.map (commit (R := R) owner publish)) ↔
      ∃ i ∈ active, owner i = k := by
    have group := (ring owner publish label offered t).mp picked
    rw [mem_takenOf]
    constructor
    · rintro ⟨c,mem,hit⟩
      obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
      refine ⟨i,group.1 (used ▸ List.mem_toFinset.mpr hi),?_⟩
      simpa [commit] using (Finset.mem_singleton.mp hit).symm
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨j,hj,same⟩ := group.2.2 i hi
      refine ⟨_,List.mem_map.mpr ⟨j,List.mem_toFinset.mp (used.symm ▸ hj),rfl⟩,?_⟩
      simp [commit,same]
  have absent : Sum.inl k ∉ madeOf (xs.map (commit (R := R) owner publish)) := by
    intro h
    obtain ⟨c,mem,hit⟩ := mem_madeOf.mp h
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
    cases h : publish i <;> simp [commit,h] at hit
  simp only [fire,effectOf,Finset.mem_union,Finset.mem_sdiff,present,presentBefore,
    absent,or_false]

/-- The selected results are precisely the new occurrences, including
distinct copies with the very same answer as label. -/
theorem released (offered : ∀ i ∈ active, owner i ∈ keys) {t : Finset A}
    (picked : t ∈ (claims label (commit owner publish)).search active ∅)
    (xs : List A) (unique : xs.Nodup) (used : xs.toFinset = t) (x : A) :
    Sum.inr x ∈ fireList (store keys) (xs.map (commit (R := R) owner publish)) ↔
      x ∈ t ∧ publish x := by
  rw [(final_store label _ (isolated owner publish label offered).enabled picked xs unique used).2]
  simp only [fire,effectOf,Finset.mem_union,Finset.mem_sdiff,future,false_and,
    false_or,mem_madeOf]
  constructor
  · rintro ⟨c,mem,hit⟩
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    cases h : publish i with
    | false => simp [commit,h] at hit
    | true =>
      simp only [commit,h,↓reduceIte,Finset.mem_singleton,Sum.inr.injEq] at hit
      subst x
      exact ⟨used ▸ List.mem_toFinset.mpr hi,h⟩
  · rintro ⟨hx,yes⟩
    exact ⟨_,List.mem_map.mpr ⟨x,List.mem_toFinset.mp (used.symm ▸ hx),rfl⟩,
      by simp [commit,yes]⟩

end Mettapedia.Machines.Cursor.JointChoices.Enclosure
