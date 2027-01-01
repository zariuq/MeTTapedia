module

public import Mettapedia.Machines.ValueRewindIndex

/-!
# Rebuilding the index of a shared value table

The slot order can wrap around, and different keys can have identical
orders. Rebuilding in a new order preserves all lookups when the same
key always represents the same address. Without uniqueness, membership
is still exact and every returned representative has the requested key.

In particular, when a key forgets some arguments, the new index has to
use the same projection as the original lookup. Installing the projection
after growing the table can lose the very row which caused growth.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ValueRewind.Probing

variable {Slot Key K : Type}
  {t u : Table Slot Key K} {order : List Slot} {i : Slot}
  {key : Key} {v : K} {rows : List (Key × K)} {walk : Key → List Slot}

def vacancy (t : Table Slot Key K) : List Slot → Option Slot
  | [] => none
  | j :: js => if (t j).isSome then vacancy t js else some j

theorem vacant (hit : vacancy t order = some i) : t i = none := by
  induction order with
  | nil => contradiction
  | cons j js ih =>
    cases h : t j <;> simp [vacancy,h] at hit
    · exact hit ▸ h
    · exact ih hit

variable [DecidableEq Key]

theorem lookup_source (hit : lookup t key order = some v) :
    ∃ j, t j = some (key,v) := by
  induction order with
  | nil => contradiction
  | cons j js ih =>
    cases h : t j with
    | none => simp [lookup,h] at hit
    | some row =>
      obtain ⟨k,w⟩ := row
      by_cases same : k = key
      · subst k
        simp [lookup,h] at hit
        exact ⟨j,hit ▸ h⟩
      · exact ih (by simpa [lookup,h,same] using hit)

theorem keep_hit (hit : lookup t key order = some v)
    (growth : ∀ j a, t j = some a → u j = some a) :
    lookup u key order = some v := by
  induction order with
  | nil => contradiction
  | cons j js ih =>
    cases h : t j with
    | none => simp [lookup,h] at hit
    | some row =>
      obtain ⟨k,w⟩ := row
      by_cases same : k = key
      · simpa [lookup,growth _ _ h,same] using (show w = v by simpa [lookup,h,same] using hit)
      · simp only [lookup,growth _ _ h,same,↓reduceIte]
        exact ih (by simpa [lookup,h,same] using hit)

variable [DecidableEq Slot]

theorem put_hit (slot : vacancy t order = some i) (miss : lookup t key order = none) (v : K) :
    lookup (Function.update t i (some (key,v))) key order = some v := by
  induction order with
  | nil => contradiction
  | cons j js ih =>
    cases h : t j with
    | none =>
      have eq : j = i := by simpa [vacancy,h] using slot
      simp [lookup,eq]
    | some row =>
      obtain ⟨k,w⟩ := row
      have ne : j ≠ i := by
        intro same
        subst j
        rw [vacant slot] at h
        contradiction
      have diff : k ≠ key := by
        intro same
        simp [lookup,h,same] at miss
      simp only [lookup,Function.update_of_ne ne,h,diff,↓reduceIte]
      exact ih (by simpa [vacancy,h] using slot) (by simpa [lookup,h,diff] using miss)

/-- Entry order here is most recently inserted first. -/
inductive Built (walk : Key → List Slot) : List (Key × K) → Table Slot Key K → Prop
  | empty : Built walk [] (fun _ => none)
  | step {rows t k v i} (earlier : Built walk rows t)
      (slot : vacancy t (walk k) = some i) :
      Built walk ((k,v) :: rows) (Function.update t i (some (k,v)))

omit [DecidableEq Key] in
theorem Built.stored (built : Built walk rows t) {j : Slot} {entry : Key × K}
    (found : t j = some entry) : entry ∈ rows := by
  induction built with
  | empty => contradiction
  | @step rows t k v i _ _ ih =>
    by_cases eq : j = i
    · simp [eq] at found
      exact found ▸ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih (by simpa [Function.update_of_ne eq] using found))

theorem Built.sound (built : Built walk rows t) (hit : lookup t key (walk key) = some v) :
    (key,v) ∈ rows := by
  obtain ⟨j,here⟩ := lookup_source hit
  exact built.stored here

theorem Built.found (built : Built walk rows t) (present : (key,v) ∈ rows) :
    ∃ w, lookup t key (walk key) = some w := by
  induction built with
  | empty => contradiction
  | @step rows t k a i _ slot ih =>
    have growth : ∀ j b, t j = some b →
        Function.update t i (some (k,a)) j = some b := by
      intro j b stored
      by_cases eq : j = i
      · subst j
        rw [vacant slot] at stored
        contradiction
      · rwa [Function.update_of_ne eq]
    rcases List.mem_cons.mp present with eq | member
    · cases eq
      cases h : lookup t key (walk key) with
      | none => exact ⟨_,put_hit slot h _⟩
      | some w => exact ⟨w,keep_hit h growth⟩
    · obtain ⟨w,hit⟩ := ih member
      exact ⟨w,keep_hit hit growth⟩

theorem Built.miss (built : Built walk rows t) :
    lookup t key (walk key) = none ↔ ∀ v, (key,v) ∉ rows := by
  constructor
  · intro no v added
    obtain ⟨_,hit⟩ := built.found added
    rw [no] at hit
    contradiction
  · intro absent
    cases hit : lookup t key (walk key) with
    | none => rfl
    | some v => exact (absent v (built.sound hit)).elim

theorem Built.exact (built : Built walk rows t)
    (single : ∀ a b, (key,a) ∈ rows → (key,b) ∈ rows → a = b) :
    lookup t key (walk key) = some v ↔ (key,v) ∈ rows := by
  refine ⟨built.sound,fun mem => ?_⟩
  obtain ⟨w,hit⟩ := built.found mem
  rw [hit,single w v (built.sound hit) mem]

/-- Resizing may change both the probe order and the order in which
the old entries are inserted. It need not preserve any physical slot. -/
theorem reindexed {Slot' : Type} [DecidableEq Slot'] {new : Key → List Slot'}
    {next : Table Slot' Key K} {ys : List (Key × K)}
    (prior : Built walk rows t) (later : Built new ys next)
    (same : ∀ x, x ∈ rows ↔ x ∈ ys)
    (single : ∀ a b, (key,a) ∈ rows → (key,b) ∈ rows → a = b) :
    lookup t key (walk key) = lookup next key (new key) := by
  cases h : lookup t key (walk key) with
  | none => exact (later.miss.mpr fun w mem => prior.miss.mp h w ((same _).mpr mem)).symm
  | some v =>
    exact ((later.exact fun a b ha hb => single a b ((same _).mpr ha) ((same _).mpr hb)).mpr
      ((same _).mp (prior.sound h))).symm

/-- Two probe orders for a value with one ignored item. Placing by the
unmasked first item while asking by the masked one loses the row,
despite a free slot, the original address and no collision. -/
theorem late_mask :
    let cell : Table Bool Bool Nat := Function.update (fun _ => none) true (some (false,8))
    lookup cell false [true,false] = some 8 ∧ lookup cell false [false,true] = none := by
  decide

end Mettapedia.Machines.ValueRewind.Probing
