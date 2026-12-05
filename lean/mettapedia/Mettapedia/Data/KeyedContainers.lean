module

meta import Mettapedia.Tools.ExposedRepr
meta import MeTTailCore.Tools.EnumIndex
public import Mathlib.Logic.Relator

/-!
# Insertion-ordered finite maps

`OMap K V` is a finite map stored as an association list in insertion order. It is well formed
(`OMap.WF`) when no key occurs twice.

* `OMap.insert` binds an absent key at the end and refuses a held key, leaving the map unchanged.
  `OMap.upsert` replaces the value of a held key in place, keeping the insertion order, and
  appends an absent key.
* A finite relation is the graph of a well-formed map exactly when it satisfies the functional
  dependency `K → V` (`functionalRel_iff_exists_omap`).
* Retrieval on a secondary key, the keys whose value satisfies a nonconstant predicate, has a
  query lower bound by an adversary argument: an exact procedure reads the value at every key,
  even when the key list is given to it (`OMap.keys_subset_probes`). The full scan attains the
  bound. For a constant predicate no value needs to be read.
* Records with a common key list factor exactly as one shape, in the sense of the containers of
  Abbott, Altenkirch and Ghani, and one row of values per record. For `N ≥ 1` records of `k`
  bindings the factored form stores `(N - 1) * k` fewer cells than the separate maps
  (`SharedShape.recordCells_records`). Records with different key lists have no common shape.
* Ephemeral update forgets the previous version: no function of the updated map recovers it
  (`OMap.no_previous_of_upsert`). A persistent overlay answers lookups as the updated map while
  keeping the previous map as its shared, unchanged base (`Overlay.upsert_represents`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Data.KeyedContainers

universe u v

/-! ## Insertion-ordered finite maps -/

/-- Outcome of `OMap.insert`: the key was absent and is now bound, or it was held and the map is
unchanged. -/
inductive InsertStatus where
  | ok
  | held
derive_exposed_repr _root_.Mettapedia.Data.KeyedContainers.InsertStatus
derive_enum_index _root_.Mettapedia.Data.KeyedContainers.InsertStatus
deriving instance BEq for _root_.Mettapedia.Data.KeyedContainers.InsertStatus

/-- An insertion-ordered finite map: its bindings, as an association list in insertion order. -/
abbrev OMap (K : Type u) (V : Type v) := List (K × V)

namespace OMap

variable {K : Type u} {V : Type v}

/-- The keys, in insertion order. -/
def keys (m : OMap K V) : List K :=
  m.map Prod.fst

/-- Well-formedness: no key occurs twice. -/
def WF (m : OMap K V) : Prop :=
  m.keys.Nodup

@[simp] theorem keys_nil : OMap.keys ([] : OMap K V) = [] := rfl

@[simp] theorem keys_cons (k : K) (v : V) (m : OMap K V) :
    OMap.keys ((k, v) :: m) = k :: m.keys := rfl

theorem keys_append (m₁ m₂ : OMap K V) : OMap.keys (m₁ ++ m₂) = m₁.keys ++ m₂.keys :=
  List.map_append

theorem wf_nil : OMap.WF ([] : OMap K V) :=
  List.nodup_nil

theorem wf_cons {k : K} {v : V} {m : OMap K V} :
    OMap.WF ((k, v) :: m) ↔ k ∉ m.keys ∧ m.WF :=
  List.nodup_cons

theorem WF.append_singleton {m : OMap K V} (hwf : m.WF) {k : K} (hk : k ∉ m.keys) (v : V) :
    OMap.WF (m ++ [(k, v)]) := by
  unfold WF
  rw [keys_append]
  refine List.nodup_append.mpr ⟨hwf, List.pairwise_singleton _ k, ?_⟩
  intro a ha b hb heq
  simp only [keys_cons, keys_nil, List.mem_singleton] at hb
  exact hk (hb ▸ heq ▸ ha)

variable [DecidableEq K]

/-- Lookup of a key. -/
def get : OMap K V → K → Option V
  | [], _ => none
  | (k', v') :: rest, k => if k' = k then some v' else get rest k

/-- Monotone insertion: binds an absent key at the end, and refuses a held key (`.held`) without
changing the map. -/
def insert (m : OMap K V) (k : K) (v : V) : InsertStatus × OMap K V :=
  match m.get k with
  | some _ => (.held, m)
  | none => (.ok, m ++ [(k, v)])

/-- Update or insert: replaces the value of a held key in place, returning the previous value, and
appends an absent key. -/
def upsert : OMap K V → K → V → Option V × OMap K V
  | [], k, v => (none, [(k, v)])
  | (k', v') :: rest, k, v =>
      if k' = k then
        (some v', (k', v) :: rest)
      else
        let (old, rest') := upsert rest k v
        (old, (k', v') :: rest')

/-! ### Lookup -/

theorem mem_keys_iff_get_isSome : ∀ (m : OMap K V) (k : K),
    k ∈ m.keys ↔ (m.get k).isSome = true
  | [], k => by simp [get]
  | (k', v') :: rest, k => by
      simp only [keys_cons, List.mem_cons, get]
      by_cases h : k' = k
      · subst h
        simp
      · have h' : k ≠ k' := Ne.symm h
        simp only [h, h', false_or, ↓reduceIte]
        exact mem_keys_iff_get_isSome rest k

theorem get_eq_none_iff_not_mem_keys (m : OMap K V) (k : K) :
    m.get k = none ↔ k ∉ m.keys := by
  rw [mem_keys_iff_get_isSome]
  cases m.get k <;> simp

/-- On a well-formed map, lookup reads off exactly the bindings. -/
theorem get_eq_some_iff_mem : ∀ (m : OMap K V), m.WF →
    ∀ (k : K) (v : V), m.get k = some v ↔ (k, v) ∈ m
  | [], _, k, v => by simp [get]
  | (k', v') :: rest, hwf, k, v => by
      obtain ⟨hnot, hwf⟩ := wf_cons.mp hwf
      simp only [get, List.mem_cons]
      by_cases h : k' = k
      · subst h
        simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq, true_and]
        constructor
        · intro hv
          exact Or.inl hv.symm
        · intro hmem
          cases hmem with
          | inl hv => exact hv.symm
          | inr hin => exact absurd (List.mem_map_of_mem (f := Prod.fst) hin) hnot
      · have hne : (k, v) ≠ (k', v') := fun heq => h (Prod.mk.inj heq).1.symm
        simp only [h, ↓reduceIte, hne, false_or]
        exact get_eq_some_iff_mem rest hwf k v

theorem get_append : ∀ (m₁ m₂ : OMap K V) (k : K),
    OMap.get (m₁ ++ m₂) k = match m₁.get k with | some v => some v | none => m₂.get k
  | [], m₂, k => by simp [get]
  | (k', v') :: rest, m₂, k => by
      simp only [List.cons_append, get]
      by_cases h : k' = k
      · simp [h]
      · simp [h, get_append rest m₂ k]

/-! ### Monotone insertion -/

/-- Insertion refuses a held key and leaves the map unchanged. -/
theorem insert_held_refused (m : OMap K V) (k : K) (v v₀ : V) (hHeld : m.get k = some v₀) :
    m.insert k v = (.held, m) := by
  simp [insert, hHeld]

/-- Insertion appends an absent key, which then looks up to the inserted value. -/
theorem insert_absent_appends (m : OMap K V) (k : K) (v : V) (hAbs : m.get k = none) :
    m.insert k v = (.ok, m ++ [(k, v)]) ∧ OMap.get (m ++ [(k, v)]) k = some v := by
  constructor
  · simp [insert, hAbs]
  · rw [get_append, hAbs]
    simp [get]

theorem insert_wf (m : OMap K V) (k : K) (v : V) (hwf : m.WF) : (m.insert k v).2.WF := by
  unfold insert
  cases hg : m.get k with
  | some _ => exact hwf
  | none => exact hwf.append_singleton ((get_eq_none_iff_not_mem_keys m k).mp hg) v

/-! ### Update in place -/

/-- Updating a held key keeps the insertion order of all keys. -/
theorem upsert_preserves_key_order : ∀ (m : OMap K V) (k : K) (v : V),
    k ∈ m.keys → (m.upsert k v).2.keys = m.keys
  | [], _, _, hmem => by simp at hmem
  | (k', v') :: rest, k, v, hmem => by
      simp only [upsert]
      by_cases h : k' = k
      · subst h
        simp
      · simp only [h, ↓reduceIte, keys_cons]
        have hmem' : k ∈ keys rest := by
          simp only [keys_cons, List.mem_cons] at hmem
          exact hmem.resolve_left (Ne.symm h)
        exact congrArg (List.cons k') (upsert_preserves_key_order rest k v hmem')

theorem upsert_absent_appends : ∀ (m : OMap K V) (k : K) (v : V),
    k ∉ m.keys → m.upsert k v = (none, m ++ [(k, v)])
  | [], _, _, _ => rfl
  | (k', v') :: rest, k, v, hnot => by
      simp only [keys_cons, List.mem_cons, not_or] at hnot
      simp only [upsert, Ne.symm hnot.1, ↓reduceIte]
      rw [upsert_absent_appends rest k v hnot.2]
      rfl

theorem upsert_wf (m : OMap K V) (k : K) (v : V) (hwf : m.WF) : (m.upsert k v).2.WF := by
  by_cases hmem : k ∈ m.keys
  · unfold WF
    rw [upsert_preserves_key_order m k v hmem]
    exact hwf
  · rw [upsert_absent_appends m k v hmem]
    exact hwf.append_singleton hmem v

theorem upsert_get_self : ∀ (m : OMap K V) (k : K) (v : V), (m.upsert k v).2.get k = some v
  | [], k, v => by simp [upsert, get]
  | (k', v') :: rest, k, v => by
      simp only [upsert]
      by_cases h : k' = k
      · subst h
        simp [get]
      · simp [h, get, upsert_get_self rest k v]

theorem upsert_get_ne : ∀ (m : OMap K V) (k q : K) (v : V),
    k ≠ q → (m.upsert k v).2.get q = m.get q
  | [], k, q, v, hne => by simp [upsert, get, hne]
  | (k', v') :: rest, k, q, v, hne => by
      simp only [upsert]
      by_cases h : k' = k
      · subst h
        simp [get, hne]
      · simp only [h, ↓reduceIte, get]
        by_cases hq : k' = q
        · simp [hq]
        · simp [hq, upsert_get_ne rest k q v hne]

theorem get_upsert (m : OMap K V) (k q : K) (v : V) :
    (m.upsert k v).2.get q = if k = q then some v else m.get q := by
  by_cases h : k = q
  · subst h
    simp [upsert_get_self]
  · simp [h, upsert_get_ne m k q v h]

/-- The last update of a key wins. -/
theorem upsert_upsert : ∀ (m : OMap K V) (k : K) (a b : V),
    ((m.upsert k a).2.upsert k b).2 = (m.upsert k b).2
  | [], k, a, b => by simp [upsert]
  | (k', v') :: rest, k, a, b => by
      by_cases h : k' = k
      · subst h
        simp [upsert]
      · simp [upsert, h, upsert_upsert rest k a b]

theorem length_upsert_le : ∀ (m : OMap K V) (k : K) (v : V),
    (m.upsert k v).2.length ≤ m.length + 1
  | [], _, _ => by simp [upsert]
  | (k', v') :: rest, k, v => by
      by_cases h : k' = k
      · simp [upsert, h]
      · simpa [upsert, h] using length_upsert_le rest k v

end OMap

/-! ## Functional dependency -/

section FunctionalDependency

variable {K : Type u} {V : Type v}

/-- A finite relation, given by its pairs, satisfies the functional dependency `K → V` when each
key is related to at most one value. -/
def FunctionalRel (R : List (K × V)) : Prop :=
  Relator.RightUnique fun k v => (k, v) ∈ R

theorem FunctionalRel.mono {R₁ R₂ : List (K × V)} (hsub : R₁ ⊆ R₂) (h : FunctionalRel R₂) :
    FunctionalRel R₁ :=
  fun _ _ _ h₁ h₂ => h (hsub h₁) (hsub h₂)

variable [DecidableEq K]

/-- Every relation that a map's lookup represents satisfies the functional dependency. -/
theorem functionalRel_of_get (R : List (K × V)) (m : OMap K V)
    (hrepr : ∀ k v, m.get k = some v ↔ (k, v) ∈ R) : FunctionalRel R := by
  intro k v₁ v₂ h₁ h₂
  have hg₁ := (hrepr k v₁).mpr h₁
  rw [(hrepr k v₂).mpr h₂] at hg₁
  exact Option.some.inj hg₁.symm

/-- The map built by inserting the pairs in list order; insertion refuses a key already bound. -/
def OMap.ofPairs (R : List (K × V)) : OMap K V :=
  R.foldl (fun m kv => (m.insert kv.1 kv.2).2) []

private theorem wf_foldl_insert : ∀ (R : List (K × V)) (acc : OMap K V), acc.WF →
    (R.foldl (fun m kv => (m.insert kv.1 kv.2).2) acc).WF
  | [], _, hacc => hacc
  | (k, v) :: rest, acc, hacc => wf_foldl_insert rest _ (OMap.insert_wf acc k v hacc)

theorem OMap.ofPairs_wf (R : List (K × V)) : (OMap.ofPairs R).WF :=
  wf_foldl_insert R [] OMap.wf_nil

private theorem mem_insert_iff {acc : OMap K V} (hacc : acc.WF) {k : K} {v : V}
    (hfunc : FunctionalRel (acc ++ [(k, v)])) (p : K × V) :
    p ∈ (acc.insert k v).2 ↔ p ∈ acc ∨ p = (k, v) := by
  cases hg : acc.get k with
  | some v₀ =>
      rw [OMap.insert_held_refused acc k v v₀ hg]
      have hmem₀ : (k, v₀) ∈ acc := (OMap.get_eq_some_iff_mem acc hacc k v₀).mp hg
      have hv : v₀ = v := hfunc (List.mem_append_left _ hmem₀) (by simp)
      subst hv
      constructor
      · exact Or.inl
      · rintro (h | rfl)
        · exact h
        · exact hmem₀
  | none =>
      rw [(OMap.insert_absent_appends acc k v hg).1]
      simp

private theorem get_foldl_insert : ∀ (R : List (K × V)) (acc : OMap K V), acc.WF →
    FunctionalRel (acc ++ R) → ∀ k v,
      (R.foldl (fun m kv => (m.insert kv.1 kv.2).2) acc).get k = some v ↔ (k, v) ∈ acc ++ R
  | [], acc, hacc, _, k, v => by
      simpa using OMap.get_eq_some_iff_mem acc hacc k v
  | (k', v') :: rest, acc, hacc, hfunc, k, v => by
      have hsub : ∀ p, p ∈ (acc.insert k' v').2 ++ rest ↔ p ∈ acc ++ (k', v') :: rest := by
        intro p
        have hfunc' : FunctionalRel (acc ++ [(k', v')]) := hfunc.mono fun q hq => by
          rcases List.mem_append.mp hq with hq | hq
          · exact List.mem_append_left _ hq
          · exact List.mem_append_right _ (List.mem_cons.mpr (Or.inl (List.mem_singleton.mp hq)))
        rw [List.mem_append, mem_insert_iff hacc hfunc' p]
        simp only [List.mem_append, List.mem_cons, or_assoc]
      rw [List.foldl_cons, get_foldl_insert rest _ (OMap.insert_wf acc k' v' hacc)
        (hfunc.mono fun p hp => (hsub p).mp hp) k v]
      exact hsub (k, v)

/-- The map built from a relation satisfying the functional dependency represents it. -/
theorem OMap.get_ofPairs (R : List (K × V)) (hfunc : FunctionalRel R) (k : K) (v : V) :
    (OMap.ofPairs R).get k = some v ↔ (k, v) ∈ R :=
  get_foldl_insert R [] OMap.wf_nil hfunc k v

/-- A finite relation is the graph of a well-formed finite map exactly when it satisfies the
functional dependency `K → V`. -/
theorem functionalRel_iff_exists_omap (R : List (K × V)) :
    FunctionalRel R ↔ ∃ m : OMap K V, m.WF ∧ ∀ k v, m.get k = some v ↔ (k, v) ∈ R :=
  ⟨fun hfunc => ⟨OMap.ofPairs R, OMap.ofPairs_wf R, OMap.get_ofPairs R hfunc⟩,
    fun ⟨m, _, hrepr⟩ => functionalRel_of_get R m hrepr⟩

end FunctionalDependency

/-! ## Example: PeTTaChainer's goal cache

PeTTaChainer caches, for each epoch and goal id, the list of live proof ids. The cache satisfies
the functional dependency and is a finite map. Its proof table indexed by goal id alone does not:
one goal has two proofs. -/

section GoalCacheExample

/-- A goal cache: `(epoch, goal id) ↦ live proof ids`. -/
def goalCache : List ((Nat × Nat) × List Nat) :=
  [((1, 10), [101, 102]), ((1, 11), [103])]

theorem goalCache_functional : FunctionalRel goalCache := by
  intro k v₁ v₂ h₁ h₂
  simp only [goalCache, List.mem_cons, List.not_mem_nil, or_false] at h₁ h₂
  rcases h₁ with h1 | h1 <;> rcases h₂ with h2 | h2 <;> cases h1 <;> cases h2 <;> rfl

theorem goalCache_get : (OMap.ofPairs goalCache).get (1, 10) = some [101, 102] := by
  decide

/-- The proof table indexed by goal id: goal `10` has proofs `101` and `102`. -/
def proofsByGoal : List (Nat × Nat) :=
  [(10, 101), (10, 102)]

theorem proofsByGoal_not_functional : ¬ FunctionalRel proofsByGoal := by
  intro hfunc
  have h : (101 : Nat) = 102 := hfunc (a := 10) (by simp [proofsByGoal]) (by simp [proofsByGoal])
  omega

theorem proofsByGoal_no_omap :
    ¬ ∃ m : OMap Nat Nat, m.WF ∧ ∀ k v, m.get k = some v ↔ (k, v) ∈ proofsByGoal := by
  rw [← functionalRel_iff_exists_omap]
  exact proofsByGoal_not_functional

end GoalCacheExample

/-! ## Retrieval on a secondary key -/

namespace OMap

variable {K : Type u} {V : Type v}

/-- Retrieval on a secondary key: the keys whose value satisfies `P`, in insertion order. -/
def keysWhere (m : OMap K V) (P : V → Bool) : List K :=
  (m.filter fun kv => P kv.2).map Prod.fst

/-- For the constant `true` predicate the answer is the key list: no value needs to be read. -/
theorem keysWhere_true (m : OMap K V) : m.keysWhere (fun _ => true) = m.keys := by
  unfold keysWhere keys
  rw [List.filter_eq_self.mpr fun _ _ => rfl]

/-- For the constant `false` predicate the answer is empty: no value needs to be read. -/
theorem keysWhere_false (m : OMap K V) : m.keysWhere (fun _ => false) = [] := by
  induction m with
  | nil => rfl
  | cons _ _ ih => exact ih

variable [DecidableEq K]

theorem mem_keysWhere_iff (m : OMap K V) (hwf : m.WF) (P : V → Bool) (k : K) :
    k ∈ m.keysWhere P ↔ ∃ v, m.get k = some v ∧ P v = true := by
  unfold keysWhere
  rw [List.mem_map]
  constructor
  · rintro ⟨⟨k', v⟩, hfilt, rfl⟩
    rw [List.mem_filter] at hfilt
    exact ⟨v, (get_eq_some_iff_mem m hwf k' v).mpr hfilt.1, hfilt.2⟩
  · rintro ⟨v, hget, hp⟩
    exact ⟨(k, v), List.mem_filter.mpr ⟨(get_eq_some_iff_mem m hwf k v).mp hget, hp⟩, rfl⟩

/-- The adversary: for a nonconstant `P` and a key `k` of a well-formed map `m`, rebinding `k`
gives a well-formed map with the same keys and the same values at every other key, whose
answer differs. -/
theorem exists_keysWhere_ne (P : V → Bool) {v₀ v₁ : V} (h₀ : P v₀ = false) (h₁ : P v₁ = true)
    {m : OMap K V} (hwf : m.WF) {k : K} (hk : k ∈ m.keys) :
    ∃ m' : OMap K V, m'.WF ∧ m'.keys = m.keys ∧ (∀ q, q ≠ k → m'.get q = m.get q) ∧
      m'.keysWhere P ≠ m.keysWhere P := by
  have hSome : (m.get k).isSome = true := (mem_keys_iff_get_isSome m k).mp hk
  cases hcur : m.get k with
  | none => simp [hcur] at hSome
  | some vCur =>
      let vFlip : V := if P vCur then v₀ else v₁
      have hwf' : (m.upsert k vFlip).2.WF := upsert_wf m k vFlip hwf
      refine ⟨(m.upsert k vFlip).2, hwf', upsert_preserves_key_order m k vFlip hk,
        fun q hq => upsert_get_ne m k q vFlip (Ne.symm hq), ?_⟩
      intro hEq
      have hiff := (mem_keysWhere_iff _ hwf' P k).symm.trans
        ((congrArg (k ∈ ·) hEq).to_iff.trans (mem_keysWhere_iff m hwf P k))
      rw [upsert_get_self] at hiff
      simp only [Option.some.injEq, exists_eq_left', hcur] at hiff
      cases hp : P vCur <;> simp [vFlip, hp, h₀, h₁] at hiff

/-- Query lower bound by an adversary argument. Let `query` answer `keysWhere P` exactly on
well-formed maps, for a nonconstant `P`, and let its answer on `m` be determined by the key list
together with the values at the keys `probes m`: any map with the same keys and the same values
there gets the same answer. This holds for adaptive procedures, where the keys read may depend on
the values read before. Then every key of `m` is probed. -/
theorem keys_subset_probes (P : V → Bool) {v₀ v₁ : V} (h₀ : P v₀ = false) (h₁ : P v₁ = true)
    (query probes : OMap K V → List K)
    (determined : ∀ m m' : OMap K V, m'.keys = m.keys →
      (∀ k ∈ probes m, m'.get k = m.get k) → query m' = query m)
    (exact : ∀ m : OMap K V, m.WF → query m = m.keysWhere P)
    {m : OMap K V} (hwf : m.WF) : m.keys ⊆ probes m := by
  intro k hk
  refine Decidable.byContradiction fun hnot => ?_
  obtain ⟨m', hwf', hkeys, hoff, hne⟩ := exists_keysWhere_ne P h₀ h₁ hwf hk
  apply hne
  rw [← exact m' hwf', ← exact m hwf]
  exact determined m m' hkeys fun q hq => hoff q fun h => hnot (h ▸ hq)

/-- An exact procedure for a nonconstant predicate probes at least as many keys as the map has. -/
theorem length_keys_le_probes (P : V → Bool) {v₀ v₁ : V} (h₀ : P v₀ = false) (h₁ : P v₁ = true)
    (query probes : OMap K V → List K)
    (determined : ∀ m m' : OMap K V, m'.keys = m.keys →
      (∀ k ∈ probes m, m'.get k = m.get k) → query m' = query m)
    (exact : ∀ m : OMap K V, m.WF → query m = m.keysWhere P)
    {m : OMap K V} (hwf : m.WF) : m.keys.length ≤ (probes m).length :=
  List.Nodup.length_le_of_subset hwf (keys_subset_probes P h₀ h₁ query probes determined exact hwf)

/-- The full scan: look up every key and keep those whose value satisfies `P`. -/
def scanKeysWhere (m : OMap K V) (P : V → Bool) : List K :=
  m.keys.filter fun k => (m.get k).any P

/-- The full scan is exact on well-formed maps. -/
theorem scanKeysWhere_eq : ∀ (m : OMap K V), m.WF → ∀ P : V → Bool,
    m.scanKeysWhere P = m.keysWhere P
  | [], _, _ => rfl
  | (k', v') :: rest, hwf, P => by
      obtain ⟨hnot, hwf⟩ := wf_cons.mp hwf
      have hrest : ((keys rest).filter fun k => (OMap.get ((k', v') :: rest) k).any P) =
          scanKeysWhere rest P := by
        apply List.filter_congr
        intro k hk
        have hne : k' ≠ k := fun h => hnot (h ▸ hk)
        simp [get, hne]
      have ih := scanKeysWhere_eq rest hwf P
      unfold scanKeysWhere at hrest ih ⊢
      cases hp : P v' <;> simp_all [keysWhere, get]

/-- The full scan is determined by the key list and the values at every key, so it attains the
lower bound with `probes = keys`. -/
theorem scanKeysWhere_determined (P : V → Bool) (m m' : OMap K V) (hkeys : m'.keys = m.keys)
    (hagree : ∀ k ∈ m.keys, m'.get k = m.get k) : m'.scanKeysWhere P = m.scanKeysWhere P := by
  unfold scanKeysWhere
  rw [hkeys]
  exact List.filter_congr fun k hk => by rw [hagree k hk]

end OMap

/-! ## Shared shape

A record over the key list `ks` is determined by its shape `ks` and the values at its positions,
as an element of the extension of a container in the sense of Abbott, Altenkirch and Ghani.
Records with a common key list therefore store that shape once. -/

/-- Records over one shape: the key list is stored once, and each record is a row of values, one
per position of the shape. -/
structure SharedShape (K : Type u) (V : Type v) where
  /-- The common key list. -/
  shape : List K
  /-- One row of values per record. -/
  rows : List (List V)
  length_eq : ∀ row ∈ rows, row.length = shape.length

namespace SharedShape

variable {K : Type u} {V : Type v}

/-- The stored records, each as the map from the shape's keys to its row's values. -/
def records (s : SharedShape K V) : List (OMap K V) :=
  s.rows.map s.shape.zip

/-- Stored cells: the shape once, then every row. -/
def cells (s : SharedShape K V) : Nat :=
  s.shape.length + (s.rows.map List.length).sum

theorem keys_of_mem_records (s : SharedShape K V) {m : OMap K V} (hm : m ∈ s.records) :
    m.keys = s.shape := by
  obtain ⟨row, hrow, rfl⟩ := List.mem_map.mp hm
  exact List.map_fst_zip (Nat.le_of_eq (s.length_eq row hrow).symm)

theorem wf_of_mem_records (s : SharedShape K V) (hs : s.shape.Nodup) {m : OMap K V}
    (hm : m ∈ s.records) : m.WF := by
  unfold OMap.WF
  rw [s.keys_of_mem_records hm]
  exact hs

/-- The factorization is exact: every list of records with a common key list is the records of
a shared shape on that key list. -/
theorem exists_records_eq (shape : List K) (ms : List (OMap K V))
    (h : ∀ m ∈ ms, m.keys = shape) :
    ∃ s : SharedShape K V, s.shape = shape ∧ s.records = ms := by
  refine ⟨⟨shape, ms.map (List.map Prod.snd), ?_⟩, rfl, ?_⟩
  · intro row hrow
    obtain ⟨m, hm, rfl⟩ := List.mem_map.mp hrow
    rw [← h m hm]
    simp [OMap.keys]
  · show List.map shape.zip (List.map (List.map Prod.snd) ms) = ms
    rw [List.map_map]
    refine (List.map_congr_left fun m hm => ?_).trans (List.map_id ms)
    exact (List.zip_of_prod (h m hm) rfl).symm

end SharedShape

/-- Stored cells of maps kept separately: a key and a value per binding. -/
def recordCells {K : Type u} {V : Type v} (ms : List (OMap K V)) : Nat :=
  (ms.map fun m => 2 * m.length).sum

private theorem sum_map_eq_mul {α : Type u} (f : α → Nat) (c : Nat) :
    ∀ l : List α, (∀ a ∈ l, f a = c) → (l.map f).sum = l.length * c
  | [], _ => by simp
  | a :: l, h => by
      rw [List.map_cons, List.sum_cons, h a (by simp),
        sum_map_eq_mul f c l fun b hb => h b (by simp [hb]), List.length_cons, Nat.succ_mul]
      omega

namespace SharedShape

variable {K : Type u} {V : Type v}

/-- Cell count of the factorization. With `N` records over a shape of `k` keys,
`recordCells records + k = cells + N * k`, so for `N ≥ 1` the shared shape stores `(N - 1) * k`
fewer cells. -/
theorem recordCells_records (s : SharedShape K V) :
    recordCells s.records + s.shape.length = s.cells + s.rows.length * s.shape.length := by
  have hzip : ∀ row ∈ s.rows, (fun m : OMap K V => 2 * m.length) (s.shape.zip row) =
      2 * s.shape.length := by
    intro row hrow
    simp [List.length_zip, s.length_eq row hrow]
  have hrec : recordCells s.records = s.rows.length * (2 * s.shape.length) := by
    unfold recordCells records
    rw [List.map_map]
    exact sum_map_eq_mul _ _ s.rows hzip
  have hcells : s.cells = s.shape.length + s.rows.length * s.shape.length := by
    unfold cells
    rw [sum_map_eq_mul List.length s.shape.length s.rows s.length_eq]
  rw [hrec, hcells, Nat.mul_left_comm, Nat.two_mul]
  omega

theorem cells_lt_recordCells (s : SharedShape K V) (hN : 2 ≤ s.rows.length)
    (hk : 0 < s.shape.length) : s.cells < recordCells s.records := by
  have h := s.recordCells_records
  have : 2 * s.shape.length ≤ s.rows.length * s.shape.length := Nat.mul_le_mul_right _ hN
  omega

end SharedShape

/-- Records with different key lists have no shared shape. -/
theorem no_sharedShape_of_keys_ne :
    ¬ ∃ s : SharedShape String Nat, s.records = [[("a", 1)], [("b", 2)]] := by
  rintro ⟨s, hs⟩
  have ha := s.keys_of_mem_records (m := [("a", 1)]) (hs ▸ List.mem_cons_self ..)
  have hb := s.keys_of_mem_records (m := [("b", 2)])
    (hs ▸ List.mem_cons_of_mem _ (List.mem_cons_self ..))
  simp only [OMap.keys_cons, OMap.keys_nil] at ha hb
  rw [← hb] at ha
  exact absurd ha (by decide)

/-! ## Ephemeral and persistent update -/

namespace OMap

variable {K : Type u} {V : Type v} [DecidableEq K]

/-- Ephemeral update forgets the previous value: every well-formed map holding `k` has a different
well-formed map, with the same keys, that `upsert k v` sends to the same result. -/
theorem exists_ne_upsert_eq {m : OMap K V} (hwf : m.WF) {k : K} {w w' : V}
    (hk : m.get k = some w) (hne : w' ≠ w) (v : V) :
    ∃ m' : OMap K V, m'.WF ∧ m'.keys = m.keys ∧ m' ≠ m ∧ (m'.upsert k v).2 = (m.upsert k v).2 := by
  have hmem : k ∈ m.keys := (mem_keys_iff_get_isSome m k).mpr (by simp [hk])
  refine ⟨(m.upsert k w').2, upsert_wf m k w' hwf, upsert_preserves_key_order m k w' hmem,
    fun heq => hne ?_, upsert_upsert m k w' v⟩
  have h := upsert_get_self m k w'
  rw [heq, hk] at h
  exact (Option.some.inj h).symm

/-- No function of the updated map recovers the previous map. -/
theorem no_previous_of_upsert (k : K) {v₁ v₂ : V} (hne : v₁ ≠ v₂) (v : V) :
    ¬ ∃ previous : OMap K V → OMap K V, ∀ m : OMap K V, m.WF → previous (m.upsert k v).2 = m := by
  rintro ⟨previous, hprev⟩
  have hwf : OMap.WF [(k, v₁)] := wf_cons.mpr ⟨by simp, wf_nil⟩
  obtain ⟨m', hwf', -, hne', hupd⟩ :=
    exists_ne_upsert_eq hwf (k := k) (w := v₁) (w' := v₂) (by simp [get]) (Ne.symm hne) v
  exact hne' ((hprev m' hwf').symm.trans (hupd ▸ hprev _ hwf))

end OMap

/-- A persistent version of a map: a shared base and the bindings changed since. -/
structure Overlay (K : Type u) (V : Type v) where
  /-- The shared previous version. -/
  base : OMap K V
  /-- The bindings changed since `base`. -/
  delta : OMap K V

namespace Overlay

variable {K : Type u} {V : Type v} [DecidableEq K]

/-- The version that is its base, with nothing changed. -/
def ofBase (m : OMap K V) : Overlay K V :=
  ⟨m, []⟩

/-- Lookup prefers a changed binding to the base. -/
def get (ov : Overlay K V) (k : K) : Option V :=
  (ov.delta.get k).or (ov.base.get k)

/-- Persistent update: record the binding in the delta and share the base. -/
def upsert (ov : Overlay K V) (k : K) (v : V) : Overlay K V :=
  ⟨ov.base, (ov.delta.upsert k v).2⟩

theorem get_ofBase (m : OMap K V) (k : K) : (ofBase m).get k = m.get k := by
  simp [get, ofBase, OMap.get]

theorem get_upsert (ov : Overlay K V) (k q : K) (v : V) :
    (ov.upsert k v).get q = if k = q then some v else ov.get q := by
  unfold get upsert
  rw [OMap.get_upsert]
  split <;> simp

@[simp] theorem base_upsert (ov : Overlay K V) (k : K) (v : V) : (ov.upsert k v).base = ov.base :=
  rfl

/-- Persistent update represents ephemeral update. If an overlay answers lookups as `m`, its
update answers them as `m.upsert k v`; its base, the previous version, is shared unchanged, and
its delta grows by at most one binding. -/
theorem upsert_represents {ov : Overlay K V} {m : OMap K V} (h : ∀ q, ov.get q = m.get q)
    (k : K) (v : V) :
    (∀ q, (ov.upsert k v).get q = (m.upsert k v).2.get q) ∧ (ov.upsert k v).base = ov.base ∧
      (ov.upsert k v).delta.length ≤ ov.delta.length + 1 :=
  ⟨fun q => by rw [get_upsert, OMap.get_upsert, h q], rfl, OMap.length_upsert_le ov.delta k v⟩

end Overlay

end Mettapedia.Data.KeyedContainers
