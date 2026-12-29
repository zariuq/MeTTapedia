module

public import Mettapedia.Machines.BoundedAdmissionCache

/-!
# One inline fact before a table is needed

A whole store belongs to one revision. A second key may promote the first
entry to a table, retain only the first if allocation fails, or evict it
on a collision. Probe positions may overlap across keys. The service must
factor through the revision and the full key, including the argument count.
The service returns an ordered list so a fact can describe absence as well
as multiple occurrences.

The local theorem concerns a stable observation. A change of revision
between observations invalidates all occupied positions at once.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.InlineQueryCache

open RevisionedQueryFacts BoundedAdmissionCache

variable {Stamp Key Fact Slot : Type}

abbrev Item (Key Fact : Type) := Key × List Fact

inductive Store (Slot Key Fact : Type)
  | small (first : Option (Item Key Fact))
  | large (slots : Slot → Option (Item Key Fact))

def Sound (service : Stamp → Key → List Fact) (s : Stamp) (item : Item Key Fact) : Prop :=
  item.2 = service s item.1

def Accurate (service : Stamp → Key → List Fact) (s : Stamp) :
    Store Slot Key Fact → Prop
  | .small first => ∀ item ∈ first, Sound service s item
  | .large slots => ∀ i, ∀ item ∈ slots i, Sound service s item

/-- Only occupied entries at the chosen probe positions are observable. -/
def visible (positions : List Slot) : Store Slot Key Fact → List (Item Key Fact)
  | .small first => first.toList
  | .large slots => positions.filterMap slots

def candidates (s : Stamp) (positions : List Slot) (store : Store Slot Key Fact) :
    Cache Stamp Key Fact :=
  (visible positions store).map fun item => ⟨s, item.1, item.2⟩

theorem candidates_valid (service : Stamp → Key → List Fact) (s : Stamp)
    (positions : List Slot) (store : Store Slot Key Fact)
    (ok : Accurate service s store) : Valid service (candidates s positions store) := by
  intro entry member
  obtain ⟨item, inside, rfl⟩ := List.mem_map.mp member
  change Sound service s item
  cases store with
  | small first => exact ok item (by simpa [visible] using inside)
  | large slots =>
    obtain ⟨i, _, found⟩ := List.mem_filterMap.mp inside
    exact ok i item found

variable [DecidableEq Stamp] [DecidableEq Key] [DecidableEq Slot]

def refresh (old current : Stamp) (store : Store Slot Key Fact) : Store Slot Key Fact :=
  if old = current then store else
    match store with
    | .small _ => .small none
    | .large _ => .large (fun _ => none)

omit [DecidableEq Key] [DecidableEq Slot] in
theorem refresh_accurate (service : Stamp → Key → List Fact) (old current : Stamp)
    (store : Store Slot Key Fact) (ok : Accurate service old store) :
    Accurate service current (refresh old current store) := by
  by_cases same : old = current
  · subst current
    simpa [refresh] using ok
  · cases store <;> simp [refresh, same, Accurate]

/-- On expansion the first entry goes to its home. The new entry may
replace any slot, including that one. -/
def insert (home : Key → Slot) (victim : Slot) (room : Bool) (item : Item Key Fact) :
    Store Slot Key Fact → Store Slot Key Fact
  | .small none => .small (some item)
  | .small (some first) =>
    if first.1 = item.1 then .small (some item)
    else if room then .large (Function.update
      (Function.update (fun _ => none) (home first.1) (some first)) victim (some item))
    else .small (some first)
  | .large slots => .large (Function.update slots victim (some item))

omit [DecidableEq Stamp] [DecidableEq Key] in
private theorem write_accurate (service : Stamp → Key → List Fact) (s : Stamp)
    (slots : Slot → Option (Item Key Fact)) (i : Slot) (item : Item Key Fact)
    (ok : Accurate service s (.large slots)) (right : Sound service s item) :
    Accurate service s (.large (Function.update slots i (some item))) := by
  intro j seen found
  by_cases same : j = i
  · subst j
    simp at found
    exact found ▸ right
  · exact ok j seen (by simpa [Function.update_of_ne same] using found)

omit [DecidableEq Stamp] in
theorem insert_accurate (service : Stamp → Key → List Fact) (s : Stamp)
    (home : Key → Slot) (victim : Slot) (room : Bool) (item : Item Key Fact)
    (store : Store Slot Key Fact) (ok : Accurate service s store)
    (right : Sound service s item) :
    Accurate service s (insert home victim room item store) := by
  cases store with
  | large slots => exact write_accurate service s slots victim item ok right
  | small first =>
    cases first with
    | none => simpa [insert, Accurate]
    | some first =>
      have before : Sound service s first := ok first rfl
      simp only [insert]
      split
      · simpa [Accurate]
      split
      · apply write_accurate _ _ _ _ _ _ right
        apply write_accurate _ _ _ _ _ _ before
        simp [Accurate]
      · exact ok

def read (service : Stamp → Key → List Fact) (old : Stamp) (q : Request Stamp Key)
    (positions : Key → List Slot) (home : Key → Slot) (victim : Slot) (room : Bool)
    (store : Store Slot Key Fact) : List Fact × Store Slot Key Fact :=
  let now := refresh old q.stamp store
  match (probe q.stamp q.key (candidates q.stamp (positions q.key) now)).1 with
  | some facts => (facts, now)
  | none =>
    let facts := service q.stamp q.key
    (facts, insert home victim room (q.key, facts) now)

theorem read_exact (service : Stamp → Key → List Fact) (old : Stamp)
    (q : Request Stamp Key) (positions : Key → List Slot) (home : Key → Slot)
    (victim : Slot) (room : Bool) (store : Store Slot Key Fact)
    (ok : Accurate service old store) :
    let result := read service old q positions home victim room store
    result.1 = service q.stamp q.key ∧ Accurate service q.stamp result.2 := by
  have current := refresh_accurate service old q.stamp store ok
  unfold read
  dsimp only
  split
  · rename_i facts found
    exact ⟨probe_sound service _ (candidates_valid _ _ _ _ current) _ _ found, current⟩
  · exact ⟨rfl, insert_accurate service q.stamp home victim room _ _ current rfl⟩

/-- Successive requests may change key, revision, victim slot and space
available for promotion independently. -/
def serve (service : Stamp → Key → List Fact) (positions : Key → List Slot)
    (home : Key → Slot) (old : Stamp) (store : Store Slot Key Fact) :
    List (Request Stamp Key × Slot × Bool) → List (List Fact)
  | [] => []
  | (q, victim, room) :: rest =>
    let result := read service old q positions home victim room store
    result.1 :: serve service positions home q.stamp result.2 rest

theorem serve_exact (service : Stamp → Key → List Fact) (positions : Key → List Slot)
    (home : Key → Slot) (old : Stamp) (store : Store Slot Key Fact)
    (requests : List (Request Stamp Key × Slot × Bool)) (ok : Accurate service old store) :
    serve service positions home old store requests =
      requests.map (fun x => service x.1.stamp x.1.key) := by
  induction requests generalizing old store with
  | nil => rfl
  | cons request rest ih =>
    obtain ⟨q, victim, room⟩ := request
    obtain ⟨facts, valid⟩ := read_exact service old q positions home victim room store ok
    simp only [serve, List.map_cons, facts, ih _ _ valid]

omit [DecidableEq Stamp] in
theorem promotion_preserves_first (home : Key → Slot) (victim : Slot)
    (first item : Item Key Fact) (distinct : first.1 ≠ item.1)
    (separate : home first.1 ≠ victim) :
    ∃ slots, insert home victim true item (.small (some first)) = .large slots ∧
      slots (home first.1) = some first ∧ slots victim = some item := by
  simp [insert, distinct, Function.update_of_ne separate]

theorem same_key_stays_inline (service : Stamp → Key → List Fact)
    (q : Request Stamp Key) (positions : Key → List Slot) (home : Key → Slot)
    (victim : Slot) (room : Bool) :
    let item := (q.key, service q.stamp q.key)
    read service q.stamp q positions home victim room (.small (some item)) =
      (item.2, .small (some item)) := by
  simp [read, refresh, candidates, visible, probe]

theorem refused_expansion (service : Stamp → Key → List Fact)
    (q : Request Stamp Key) (positions : Key → List Slot) (home : Key → Slot)
    (victim : Slot) (first : Item Key Fact) (different : first.1 ≠ q.key) :
    read service q.stamp q positions home victim false (.small (some first)) =
      (service q.stamp q.key, .small (some first)) := by
  simp [read, refresh, candidates, visible, probe, different, insert]

/-- A valid old fact becomes a wrong answer when its key alone is checked. -/
theorem stale_key : let service := fun (s k : Nat) => [s + k, s + k]
    let before : Store Nat Nat Nat := .small (some (2, [3, 3]))
    Accurate service 1 before ∧
    (probe 5 2 (candidates 5 [0, 1] before)).1 ≠ some (service 5 2) ∧
    (read service 1 ⟨5, 2⟩ (fun _ => [0, 1]) id 0 false before).1 = [7, 7] := by
  simp [read, refresh, Accurate, Sound, candidates, visible, probe]

end Mettapedia.Machines.InlineQueryCache
