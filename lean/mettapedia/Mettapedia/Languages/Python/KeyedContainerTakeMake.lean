module

public import Mettapedia.Data.KeyedContainers
public meta import Mettapedia.Data.KeyedContainers

/-!
# Dual-Mode Keyed Containers (`S ◁ P`) and Explicit Take/Make Calculus

This module states the take/make update calculus of insertion-ordered keyed containers and a
two-form representation of them:

1. **Abstract specification (`OMap K V`)**: the insertion-ordered finite map and its laws come
   from `Mettapedia.Data.KeyedContainers`: `OMap.get`, monotone `OMap.insert` (`make` into a
   free key) and fused `OMap.upsert` (`take` and `make` of one key in one step, keeping its
   place). This module adds:
   - `OMap.take`: explicit removal returning the prior value and updated map.
   - Disjoint-key commutation of monotone `insert`, and the re-insert-at-end law of
     `take` followed by `insert`.
2. **Abbott–Altenkirch–Ghani `(S ◁ P)` dual-mode implementation (`DualRep K V`)**:
   - `DualRep.shaped keys vals`: interned ordered shape `S` paired with dense position values `P`.
   - `DualRep.tabled entries`: compact insertion-ordered entry table with tombstones (`Option`).
   - Exact data refinement (`toTable_refines`, `get_refines`, `insert_refines`, `take_refines`,
     `upsert_refines`) proving both modes observe the exact same `OMap K V` under `DualRep.abs`.
3. **Negative controls (proved as theorems)**:
   - Silent replace-on-add (`OMap.put`) breaks commutation on a shared key.
   - Deleting in-place inside a shape without transitioning to table mode violates Python's
     re-insert-at-end ordering law.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Python.KeyedContainerTakeMake

open Mettapedia.Data.KeyedContainers

/-! ## 1. Explicit `take` and Silent `put` on `OMap` -/

section OMapOps
variable {K V : Type} [DecidableEq K]

/-- Explicit `take`:
    removes `k` if present and returns its prior value together with the remaining map. -/
def OMap.take : OMap K V → K → Option (V × OMap K V)
  | [], _ => none
  | (k', v') :: rest, k =>
      if k' = k then
        some (v', rest)
      else
        match OMap.take rest k with
        | none => none
        | some (v, rest') => some (v, (k', v') :: rest')

/-- Silent replace-on-add (`put`) kept solely for negative control comparison. -/
def OMap.put (m : OMap K V) (k : K) (v : V) : OMap K V :=
  (m.upsert k v).2

/-! ## 2. Laws of `take` and Disjoint-Key Commutation -/

/-- **Monotone Disjoint-Key Commutation**:
    Two monotone inserts on distinct absent keys `k₁ ≠ k₂` commute up to the order-forgetting
    lookup quotient (`∀ q, m₁₂.get q = m₂₁.get q`). -/
theorem OMap.insert_disjoint_commute_lookup (m : OMap K V)
    (k₁ k₂ : K) (v₁ v₂ : V) (hne : k₁ ≠ k₂)
    (h₁ : m.get k₁ = none) (h₂ : m.get k₂ = none) :
    let (_, m₁) := m.insert k₁ v₁
    let (_, m₁₂) := m₁.insert k₂ v₂
    let (_, m₂) := m.insert k₂ v₂
    let (_, m₂₁) := m₂.insert k₁ v₁
    ∀ q : K, m₁₂.get q = m₂₁.get q := by
  intro q
  have hm₁_k₂ : (m ++ [(k₁, v₁)]).get k₂ = none := by
    rw [OMap.get_append, h₂]; simp [OMap.get, hne]
  have hm₂_k₁ : (m ++ [(k₂, v₂)]).get k₁ = none := by
    rw [OMap.get_append, h₁]; simp [OMap.get, Ne.symm hne]
  simp only [h₁, h₂, hm₁_k₂, hm₂_k₁]
  rw [OMap.get_append, OMap.get_append, OMap.get_append, OMap.get_append]
  cases hmq : m.get q with
  | some v => rfl
  | none =>
      simp only [OMap.get]
      by_cases hq1 : k₁ = q
      · subst hq1
        simp [Ne.symm hne]
      · by_cases hq2 : k₂ = q
        · subst hq2
          simp [hq1]
        · simp [hq1, hq2]

/-- Helper: keys remaining after `take` on a well-formed map equal `keys.filter (· ≠ k)`. -/
theorem OMap.take_keys : ∀ (m : OMap K V) (k : K) (v : V) (m' : OMap K V),
    OMap.WF m → OMap.take m k = some (v, m') →
    OMap.keys m' = (OMap.keys m).filter (fun x => decide (x ≠ k))
  | [], _, _, _, _, htake => by simp [OMap.take] at htake
  | (k', v') :: rest, k, v, m', hwf, htake => by
      obtain ⟨hnot, hwf⟩ := OMap.wf_cons.mp hwf
      simp only [OMap.take] at htake
      by_cases h : k' = k
      · subst h
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at htake
        rcases htake with ⟨_, rfl⟩
        simp only [OMap.keys, List.map_cons, List.filter_cons, ne_eq, not_true_eq_false,
                   decide_false, Bool.false_eq_true, ↓reduceIte]
        have hfilt : ∀ (xs : List K), k' ∉ xs → xs.filter (fun x => decide (x ≠ k')) = xs := by
          intro xs
          induction xs with
          | nil => intro _; rfl
          | cons a as ih =>
              intro hna
              have hne : a ≠ k' := fun heq => hna (by simp [heq])
              have hna' : k' ∉ as := fun hm => hna (by simp [hm])
              rw [List.filter_cons]
              have hd : decide (a ≠ k') = true := decide_eq_true hne
              rw [hd]
              exact congrArg (List.cons a) (ih hna')
        exact (hfilt (OMap.keys rest) hnot).symm
      · simp only [h, ↓reduceIte] at htake
        cases ht : OMap.take rest k with
        | none =>
            rw [ht] at htake
            cases htake
        | some p =>
            rcases p with ⟨v0, rest'⟩
            rw [ht] at htake
            injection htake with hpair
            injection hpair with hv hm
            subst hv hm
            simp only [OMap.keys, List.map_cons, List.filter_cons, ne_eq, h,
                       not_false_eq_true, decide_true, ↓reduceIte]
            exact congrArg (List.cons k') (take_keys rest k v0 rest' hwf ht)

theorem OMap.take_removes_key : ∀ (m : OMap K V) (k : K) (v : V) (m' : OMap K V),
    OMap.WF m → OMap.take m k = some (v, m') → OMap.get m' k = none := by
  intro m k v m' hwf htake
  rw [OMap.get_eq_none_iff_not_mem_keys, take_keys m k v m' hwf htake]
  simp

/-- **Separate `take` + `insert` Moves Key to End (Python `del d[k]; d[k] = v` Law)**:
    Taking `k` and subsequently inserting `(k, v)` places `k` at the very end of the key list. -/
theorem OMap.take_then_insert_moves_to_end (m : OMap K V) (k : K) (v_old v_new : V) (m' : OMap K V)
    (hwf : OMap.WF m) (htake : OMap.take m k = some (v_old, m')) :
    (OMap.insert m' k v_new).1 = .ok ∧
    OMap.keys (OMap.insert m' k v_new).2 = (OMap.keys m).filter (fun x => decide (x ≠ k)) ++ [k] := by
  have habs : OMap.get m' k = none := take_removes_key m k v_old m' hwf htake
  have hkeys := take_keys m k v_old m' hwf htake
  constructor
  · simp [OMap.insert, habs]
  · simp only [OMap.insert, habs, OMap.keys, List.map_append, List.map_cons, List.map_nil]
    exact congrArg (· ++ [k]) hkeys

/-! ## 3. Abbott–Altenkirch–Ghani `(S ◁ P)` Dual-Mode Container & Data Refinement -/

/-- A container in one of two forms:
    - `shaped keys vals`: interned ordered shape `S` (`keys`) paired with payload array `P` (`vals`).
    - `tabled entries`: compact ordered entry table with `none` tombstones on deletion. -/
inductive DualRep (K V : Type) where
  | shaped (keys : List K) (vals : List V)
  | tabled (entries : List (Option (K × V)))
  deriving Repr, DecidableEq

/-- Abstraction map from dual-mode representation to specification `OMap K V`. -/
def DualRep.abs : DualRep K V → OMap K V
  | .shaped keys vals => keys.zip vals
  | .tabled entries => entries.filterMap id

/-- Representation well-formedness invariant. -/
def DualRep.WF : DualRep K V → Prop
  | .shaped keys vals => keys.length = vals.length ∧ keys.Nodup
  | .tabled entries => ((entries.filterMap id).map Prod.fst).Nodup

/-- The form transition `shaped → tabled`. -/
def DualRep.toTable : DualRep K V → DualRep K V
  | .shaped keys vals => .tabled ((keys.zip vals).map some)
  | .tabled entries => .tabled entries

/-- Lookup on shape representation (`keys`, `vals`) by parallel scan. -/
def shapeGet : List K → List V → K → Option V
  | [], _, _ => none
  | _, [], _ => none
  | k' :: ks, v' :: vs, k => if k' = k then some v' else shapeGet ks vs k

/-- Lookup on compact table with tombstones. -/
def tableGet : List (Option (K × V)) → K → Option V
  | [], _ => none
  | none :: rest, k => tableGet rest k
  | some (k', v') :: rest, k => if k' = k then some v' else tableGet rest k

/-- Dual-mode `get`. -/
def DualRep.get : DualRep K V → K → Option V
  | .shaped ks vs, k => shapeGet ks vs k
  | .tabled es, k => tableGet es k

/-- In-place value update on shape payload vector (preserves shape `S`!). -/
def shapeUpdateVal : List K → List V → K → V → Option V × List V
  | [], vs, _, _ => (none, vs)
  | _, [], _, _ => (none, [])
  | k' :: ks, v' :: vs, k, v =>
      if k' = k then
        (some v', v :: vs)
      else
        let (old, vs') := shapeUpdateVal ks vs k v
        (old, v' :: vs')

/-- Tombstone deletion in table mode (sets matching live entry to `none`). -/
def tableTake : List (Option (K × V)) → K → Option (V × List (Option (K × V)))
  | [], _ => none
  | none :: rest, k =>
      match tableTake rest k with
      | none => none
      | some (v, rest') => some (v, none :: rest')
  | some (k', v') :: rest, k =>
      if k' = k then
        some (v', none :: rest)
      else
        match tableTake rest k with
        | none => none
        | some (v, rest') => some (v, some (k', v') :: rest')

/-- In-place update in table mode (preserves slot index and insertion order). -/
def tableUpsert : List (Option (K × V)) → K → V → Option V × List (Option (K × V))
  | [], k, v => (none, [some (k, v)])
  | none :: rest, k, v =>
      let (old, rest') := tableUpsert rest k v
      (old, none :: rest')
  | some (k', v') :: rest, k, v =>
      if k' = k then
        (some v', some (k', v) :: rest)
      else
        let (old, rest') := tableUpsert rest k v
        (old, some (k', v') :: rest')

/-- Dual-mode monotone `insert`: shape mode performs a child-shape transition `keys ++ [k]`! -/
def DualRep.insert : DualRep K V → K → V → InsertStatus × DualRep K V
  | .shaped ks vs, k, v =>
      match shapeGet ks vs k with
      | some _ => (.held, .shaped ks vs)
      | none => (.ok, .shaped (ks ++ [k]) (vs ++ [v]))
  | .tabled es, k, v =>
      match tableGet es k with
      | some _ => (.held, .tabled es)
      | none => (.ok, .tabled (es ++ [some (k, v)]))

/-- `take` on either form: a shape leaves its form for a table on deletion, so that a key
    inserted again stands last rather than in the deleted key's slot. -/
def DualRep.take : DualRep K V → K → Option (V × DualRep K V)
  | .shaped ks vs, k =>
      match shapeGet ks vs k with
      | none => none
      | some _ =>
          match tableTake ((ks.zip vs).map some) k with
          | none => none
          | some (v, es') => some (v, .tabled es')
  | .tabled es, k =>
      match tableTake es k with
      | none => none
      | some (v, es') => some (v, .tabled es')

/-- Dual-mode fused `upsert`: stays in `shaped` mode for both in-place updates and appends! -/
def DualRep.upsert : DualRep K V → K → V → Option V × DualRep K V
  | .shaped ks vs, k, v =>
      match shapeGet ks vs k with
      | some _ =>
          let (old, vs') := shapeUpdateVal ks vs k v
          (old, .shaped ks vs')
      | none =>
          (none, .shaped (ks ++ [k]) (vs ++ [v]))
  | .tabled es, k, v =>
      let (old, es') := tableUpsert es k v
      (old, .tabled es')

/-! ### Helper Refinement Lemmas -/

omit [DecidableEq K] in
private theorem filterMap_id_map_some : ∀ (m : OMap K V),
    (m.map some).filterMap id = m
  | [] => rfl
  | p :: ps => by simp [filterMap_id_map_some ps]

omit [DecidableEq K] in
private theorem zip_append_singleton : ∀ (ks : List K) (vs : List V) (k : K) (v : V),
    ks.length = vs.length → (ks ++ [k]).zip (vs ++ [v]) = ks.zip vs ++ [(k, v)]
  | [], [], _, _, _ => rfl
  | _ :: _, [], _, _, h => by simp at h
  | [], _ :: _, _, _, h => by simp at h
  | k' :: ks, v' :: vs, k, v, h => by
      simp only [List.length_cons, Nat.succ.injEq] at h
      rw [List.cons_append, List.cons_append, List.zip_cons_cons, List.zip_cons_cons, List.cons_append]
      exact congrArg (List.cons (k', v')) (zip_append_singleton ks vs k v h)

private theorem shapeGet_eq_abs_get : ∀ (ks : List K) (vs : List V) (k : K),
    shapeGet ks vs k = OMap.get (ks.zip vs) k
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | k' :: ks, v' :: vs, k => by
      rw [List.zip_cons_cons]
      simp only [shapeGet, OMap.get]
      by_cases h : k' = k
      · simp [h]
      · simp only [h, ↓reduceIte]
        exact shapeGet_eq_abs_get ks vs k

private theorem tableGet_eq_abs_get : ∀ (es : List (Option (K × V))) (k : K),
    tableGet es k = OMap.get (es.filterMap id) k
  | [], _ => rfl
  | none :: rest, k => by simp [tableGet, List.filterMap, tableGet_eq_abs_get rest k]
  | some (k', v') :: rest, k => by
      simp only [tableGet, List.filterMap, id_eq, OMap.get]
      by_cases h : k' = k
      · simp [h]
      · simp [h, tableGet_eq_abs_get rest k]

private theorem tableTake_refines : ∀ (es : List (Option (K × V))) (k : K),
    (tableTake es k).map (fun p => (p.1, p.2.filterMap id)) = OMap.take (es.filterMap id) k
  | [], _ => rfl
  | none :: rest, k => by
      simp only [tableTake, List.filterMap]
      cases ht : tableTake rest k with
      | none =>
          have ih := tableTake_refines rest k
          rw [ht] at ih
          exact ih
      | some p =>
          have ih := tableTake_refines rest k
          rw [ht] at ih
          simpa [List.filterMap] using ih
  | some (k', v') :: rest, k => by
      simp only [tableTake, List.filterMap, id_eq, OMap.take]
      by_cases h : k' = k
      · subst h; simp [List.filterMap]
      · simp only [h, ↓reduceIte]
        have ih := tableTake_refines rest k
        cases ht : tableTake rest k with
        | none =>
            rw [ht] at ih
            simp only [Option.map_none] at ih
            rw [← ih]
            rfl
        | some p =>
            rw [ht] at ih
            simp only [Option.map_some] at ih
            rw [← ih]
            simp [List.filterMap]

private theorem tableUpsert_refines : ∀ (es : List (Option (K × V))) (k : K) (v : V),
    (tableUpsert es k v).1 = (OMap.upsert (es.filterMap id) k v).1 ∧
    (tableUpsert es k v).2.filterMap id = (OMap.upsert (es.filterMap id) k v).2
  | [], k, v => by simp [tableUpsert, OMap.upsert]
  | none :: rest, k, v => by
      have ⟨h1, h2⟩ := tableUpsert_refines rest k v
      simp [tableUpsert, h1, h2]
  | some (k', v') :: rest, k, v => by
      simp only [tableUpsert, List.filterMap, id_eq, OMap.upsert]
      by_cases h : k' = k
      · subst h; simp
      · have ⟨h1, h2⟩ := tableUpsert_refines rest k v
        simp [h, h1, h2]

private theorem shapeUpdateVal_refines : ∀ (ks : List K) (vs : List V) (k : K) (v : V),
    ks.length = vs.length → (OMap.get (ks.zip vs) k).isSome = true →
    (shapeUpdateVal ks vs k v).1 = (OMap.upsert (ks.zip vs) k v).1 ∧
    ks.zip (shapeUpdateVal ks vs k v).2 = (OMap.upsert (ks.zip vs) k v).2
  | [], _, _, _, _, hsome => by simp [OMap.get] at hsome
  | _ :: _, [], _, _, hlen, _ => by simp at hlen
  | k' :: ks, v' :: vs, k, v, hlen, hsome => by
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      simp only [shapeUpdateVal, List.zip, List.zipWith, OMap.upsert]
      by_cases h : k' = k
      · subst h; simp
      · have hsome' : (OMap.get (ks.zip vs) k).isSome = true := by
          simp [List.zip, List.zipWith, OMap.get, h] at hsome
          exact hsome
        have ⟨h1, h2⟩ := shapeUpdateVal_refines ks vs k v hlen hsome'
        simp only [h, ↓reduceIte]
        exact ⟨h1, congrArg (List.cons (k', v')) h2⟩

/-! ### Main Dual-Mode Data Refinement Theorems -/

omit [DecidableEq K] in
/-- **Theorem 1 (Mode-Transition Invariance)**: promoting `shaped → tabled` is an exact identity
    under `DualRep.abs`. -/
theorem DualRep.toTable_refines (r : DualRep K V) :
    r.toTable.abs = r.abs := by
  cases r with
  | shaped ks vs => exact filterMap_id_map_some (ks.zip vs)
  | tabled es => rfl

/-- **Theorem 2 (`get` Refinement)**: dual-mode lookup agrees exactly with `OMap.get`. -/
theorem DualRep.get_refines (r : DualRep K V) (k : K) :
    r.get k = r.abs.get k := by
  cases r with
  | shaped ks vs => exact shapeGet_eq_abs_get ks vs k
  | tabled es => exact tableGet_eq_abs_get es k

/-- **Theorem 3 (`insert` Refinement)**: dual-mode monotone `insert` refines `OMap.insert`. -/
theorem DualRep.insert_refines (r : DualRep K V) (k : K) (v : V) (hwf : r.WF) :
    (r.insert k v).1 = (r.abs.insert k v).1 ∧
    (r.insert k v).2.abs = (r.abs.insert k v).2 := by
  cases r with
  | shaped ks vs =>
      rcases hwf with ⟨hlen, _⟩
      simp only [DualRep.insert, DualRep.abs, OMap.insert, shapeGet_eq_abs_get]
      cases hget : OMap.get (ks.zip vs) k with
      | some _ => exact ⟨rfl, rfl⟩
      | none => exact ⟨rfl, zip_append_singleton ks vs k v hlen⟩
  | tabled es =>
      simp only [DualRep.insert, DualRep.abs, OMap.insert, tableGet_eq_abs_get]
      cases hget : OMap.get (es.filterMap id) k with
      | some _ => exact ⟨rfl, rfl⟩
      | none =>
          constructor
          · rfl
          · simp [List.filterMap_append, List.filterMap]

/-- **Theorem 4 (`take` Refinement)**: dual-mode `take` (including `shaped → tabled` promotion)
    refines `OMap.take` exactly. -/
theorem DualRep.take_refines (r : DualRep K V) (k : K) :
    (r.take k).map (fun p => (p.1, p.2.abs)) = OMap.take r.abs k := by
  cases r with
  | shaped ks vs =>
      simp only [DualRep.take, DualRep.abs, shapeGet_eq_abs_get]
      have htr := tableTake_refines ((ks.zip vs).map some) k
      rw [filterMap_id_map_some] at htr
      cases hget : OMap.get (ks.zip vs) k with
      | none =>
          have hnot : k ∉ OMap.keys (ks.zip vs) := (OMap.get_eq_none_iff_not_mem_keys _ k).mp hget
          have hnone : ∀ (m : OMap K V), k ∉ OMap.keys m → OMap.take m k = none := by
            intro m
            induction m with
            | nil => intro _; rfl
            | cons p ps ih =>
                intro hn
                have hne : p.1 ≠ k := fun heq => hn (by simp [OMap.keys, heq])
                have hn' : k ∉ OMap.keys ps := fun hm => by
                  apply hn
                  simp only [OMap.keys, List.map_cons, List.mem_cons]
                  exact Or.inr hm
                simp [OMap.take, hne, ih hn']
          rw [hnone (ks.zip vs) hnot]
          rfl
      | some _ =>
          cases htt : tableTake ((ks.zip vs).map some) k with
          | none =>
              rw [htt] at htr
              exact htr
          | some p =>
              rw [htt] at htr
              simpa [DualRep.abs] using htr
  | tabled es =>
      simp only [DualRep.take, DualRep.abs]
      have htr := tableTake_refines es k
      cases htt : tableTake es k with
      | none =>
          rw [htt] at htr
          exact htr
      | some p =>
          rw [htt] at htr
          simpa [DualRep.abs] using htr

/-- **Theorem 5 (`upsert` Refinement)**: dual-mode fused `upsert` refines `OMap.upsert` exactly. -/
theorem DualRep.upsert_refines (r : DualRep K V) (k : K) (v : V) (hwf : r.WF) :
    (r.upsert k v).1 = (r.abs.upsert k v).1 ∧
    (r.upsert k v).2.abs = (r.abs.upsert k v).2 := by
  cases r with
  | shaped ks vs =>
      rcases hwf with ⟨hlen, _⟩
      simp only [DualRep.upsert, DualRep.abs, shapeGet_eq_abs_get]
      cases hget : OMap.get (ks.zip vs) k with
      | some _ =>
          have hsome : (OMap.get (ks.zip vs) k).isSome = true := by simp [hget]
          exact shapeUpdateVal_refines ks vs k v hlen hsome
      | none =>
          have hnot : k ∉ OMap.keys (ks.zip vs) := (OMap.get_eq_none_iff_not_mem_keys _ k).mp hget
          rw [OMap.upsert_absent_appends (ks.zip vs) k v hnot]
          exact ⟨rfl, zip_append_singleton ks vs k v hlen⟩
  | tabled es =>
      exact tableUpsert_refines es k v

end OMapOps

/-! ## 4. Negative Controls (Proved Theorems + Executable `#guard` Checks) -/

/-- **Negative Control 1**: Silent replace-on-add (`OMap.put`) does NOT commute on a shared key. -/
theorem silent_replace_fails_same_key_commutation :
    OMap.put (OMap.put ([] : OMap String Nat) "x" 1) "x" 2 ≠
    OMap.put (OMap.put ([] : OMap String Nat) "x" 2) "x" 1 := by
  decide

/-- Naive shape deletion that clears a slot to `none` in place without leaving shape mode,
    and re-fills that slot in place on re-insertion. -/
def naiveShapeDelete (ks : List String) (vs : List (Option Nat)) (k : String) :
    List String × List (Option Nat) :=
  (ks, (ks.zip vs).map fun (k', v') => if k' = k then none else v')

def naiveShapeInsert (ks : List String) (vs : List (Option Nat)) (k : String) (v : Nat) :
    List String × List (Option Nat) :=
  if k ∈ ks then
    (ks, (ks.zip vs).map fun (k', v') => if k' = k then some v else v')
  else
    (ks ++ [k], vs ++ [some v])

def naiveLiveKeys (ks : List String) (vs : List (Option Nat)) : List String :=
  (ks.zip vs).filterMap fun (k, ov) => ov.map (fun _ => k)

/-- **Negative Control 2**: Keeping a deleted key's shape slot violates Python's re-insert-at-end
    insertion-order law (`del d['a']; d['a'] = 3` must yield `["b", "a"]`, NOT `["a", "b"]`). -/
theorem naive_shape_delete_violates_python_order :
    let (ks1, vs1) := naiveShapeDelete ["a", "b"] [some 1, some 2] "a"
    let (ks2, vs2) := naiveShapeInsert ks1 vs1 "a" 3
    naiveLiveKeys ks2 vs2 ≠ ["b", "a"] := by
  decide

/-! ### Executable Positive & Negative `#guard` Controls -/

-- Positive control 1: monotone insert succeeds on fresh keys and refuses held key
#guard
  let r0 : DualRep String Nat := .shaped [] []
  let (st1, r1) := r0.insert "a" 1
  let (st2, r2) := r1.insert "b" 2
  let (st3, r3) := r2.insert "a" 99
  st1 == .ok && st2 == .ok && st3 == .held && r3.get "a" == some 1 && r3.abs.keys == ["a", "b"]

-- Positive control 2: fused upsert preserves order; separate take + insert moves key to end
#guard
  let r0 : DualRep String Nat := .shaped ["a", "b"] [1, 2]
  let (oldU, rUp) := r0.upsert "a" 10
  let okUp := oldU == some 1 && rUp.abs.keys == ["a", "b"] && rUp.get "a" == some 10
  let okTake :=
    match r0.take "a" with
    | some (vOld, rTaken) =>
        let (stIns, rRe) := rTaken.insert "a" 30
        vOld == 1 && stIns == .ok && rRe.abs.keys == ["b", "a"] && rRe.get "a" == some 30
    | none => false
  okUp && okTake

-- Negative control: silent replace on same key does not commute
#guard
  OMap.put (OMap.put ([] : OMap String Nat) "x" 1) "x" 2 !=
  OMap.put (OMap.put ([] : OMap String Nat) "x" 2) "x" 1

end Mettapedia.Languages.Python.KeyedContainerTakeMake
