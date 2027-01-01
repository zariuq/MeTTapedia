module

public import Mathlib.Logic.Function.Basic
public import Mathlib.Data.Option.Basic
public import Mathlib.Tactic.ByContra
public import Mathlib.Data.List.Basic

/-!
# Memoization is an observer

A memo table serves a consumer `obs : X → O` through a key `key : X → K`.
The table stores, under a key, the observation of an earlier input carrying
that key, and answers later inputs with the same key from the store.  The one
law that makes this correct is descent of the consumer along the key: inputs
with equal keys must have equal observations.  This is the master non-collapse
law specialised to memoization.  The key is the observer, and the consumer
must factor through it.

Two consequences matter for a runtime.

* Eviction is a performance decision.  Restricting a coherent table to any
  subtable cannot change an answer, so a memo cap affects work and the amount
  of reuse, never correctness.  In the guarantee lattice a cap is a resource
  knob, not a soundness knob.
* A key that erases a coordinate some consumer reads is unsound, and the table
  then returns a wrong answer on a concrete two-input sequence.  The canary is
  a compact-syntax key serving a cost-bearing consumer: two inputs with the
  same erased syntax and different elaboration colour have different cost.
  The same compact key is sound for a consumer that reads only the syntax, so
  soundness is a property of the pair `(key, consumer)`, never of the key
  alone.

The law composes in the two directions a runtime needs: a key that refines a
sound key is sound, and a consumer that factors through a served consumer is
served by the same key.
-/

@[expose] public section

namespace Mettapedia.GSLT.Dynamics.MemoizationObserver

universe uX uK uO uK' uO'

variable {X : Type uX} {K : Type uK} {O : Type uO}

/-- The consumer `obs` descends along `key`: equal keys force equal
observations. -/
def SoundKey (key : X → K) (obs : X → O) : Prop :=
  ∀ x y, key x = key y → obs x = obs y

/-- A memo table is a partial map from keys to stored observations. -/
def Table (K : Type uK) (O : Type uO) := K → Option O

/-- The empty table. -/
def Table.empty : Table K O := fun _ => none

/-- A table is coherent for `(key, obs)` when every stored entry equals the
observation of every input carrying that key. -/
def Coherent (key : X → K) (obs : X → O) (table : Table K O) : Prop :=
  ∀ k o, table k = some o → ∀ x, key x = k → obs x = o

/-- `t'` is a subtable of `t`: every entry of `t'` is an entry of `t`.  Eviction
produces subtables. -/
def Subtable (t' t : Table K O) : Prop :=
  ∀ k o, t' k = some o → t k = some o

/-- Answer `x` from the table when its key is present, otherwise compute. -/
def lookupOrCompute (key : X → K) (obs : X → O) (table : Table K O) (x : X) : O :=
  match table (key x) with
  | some o => o
  | none => obs x

/-- The input was answered from the store rather than recomputed. -/
def Reused (key : X → K) (table : Table K O) (x : X) : Prop :=
  (table (key x)).isSome

section Store

variable [DecidableEq K]

/-- Store the observation of `x` under its key. -/
def store (key : X → K) (obs : X → O) (table : Table K O) (x : X) : Table K O :=
  fun k => if k = key x then some (obs x) else table k

theorem store_key (key : X → K) (obs : X → O) (table : Table K O) (x : X) :
    store key obs table x (key x) = some (obs x) := by
  simp [store]

theorem store_other (key : X → K) (obs : X → O) (table : Table K O) (x : X)
    {k : K} (hk : k ≠ key x) :
    store key obs table x k = table k := by
  simp [store, hk]

end Store

/-! ## Coherent tables answer correctly -/

theorem lookupOrCompute_eq_obs {key : X → K} {obs : X → O} {table : Table K O}
    (h : Coherent key obs table) (x : X) :
    lookupOrCompute key obs table x = obs x := by
  unfold lookupOrCompute
  cases htable : table (key x) with
  | none => rfl
  | some o => exact (h (key x) o htable x rfl).symm

theorem coherent_empty (key : X → K) (obs : X → O) :
    Coherent key obs (Table.empty : Table K O) := by
  intro k o h
  cases h

/-- Eviction preserves coherence. -/
theorem coherent_of_subtable {key : X → K} {obs : X → O} {t t' : Table K O}
    (h : Coherent key obs t) (hsub : Subtable t' t) :
    Coherent key obs t' :=
  fun k o hk x hx => h k o (hsub k o hk) x hx

/-- Eviction never changes an answer. -/
theorem lookupOrCompute_evict {key : X → K} {obs : X → O} {t t' : Table K O}
    (h : Coherent key obs t) (hsub : Subtable t' t) (x : X) :
    lookupOrCompute key obs t' x = lookupOrCompute key obs t x := by
  rw [lookupOrCompute_eq_obs (coherent_of_subtable h hsub),
    lookupOrCompute_eq_obs h]

/-- Eviction can only lose reuse: what a subtable answers from the store, the
original table answered from the store. -/
theorem reused_of_subtable {key : X → K} {t t' : Table K O}
    (hsub : Subtable t' t) {x : X} (h : Reused key t' x) :
    Reused key t x := by
  unfold Reused at *
  cases htable : t' (key x) with
  | none => simp [htable] at h
  | some o => simp [hsub (key x) o htable]

/-! ## Soundness of the key is exactly what keeps stores coherent -/

section Store

variable [DecidableEq K]

theorem coherent_store_of_soundKey {key : X → K} {obs : X → O} {table : Table K O}
    (hs : SoundKey key obs) (h : Coherent key obs table) (x : X) :
    Coherent key obs (store key obs table x) := by
  intro k o hk y hy
  by_cases hkx : k = key x
  · subst hkx
    rw [store_key] at hk
    cases hk
    exact hs y x hy
  · rw [store_other key obs table x hkx] at hk
    exact h k o hk y hy

/-- Every table reachable from the empty table by stores is coherent when the
key is sound. -/
theorem coherent_foldl_store_of_soundKey {key : X → K} {obs : X → O}
    (hs : SoundKey key obs) (inputs : List X) :
    Coherent key obs (inputs.foldl (store key obs) Table.empty) := by
  suffices h : ∀ (table : Table K O), Coherent key obs table →
      Coherent key obs (inputs.foldl (store key obs) table) from
    h Table.empty (coherent_empty key obs)
  induction inputs with
  | nil => intro table h; simpa using h
  | cons x rest ih =>
    intro table h
    simpa using ih (store key obs table x) (coherent_store_of_soundKey hs h x)

/-- An unsound key returns a wrong answer on a concrete two-input sequence:
store the first input, then look up the second. -/
theorem exists_wrong_answer_of_not_soundKey {key : X → K} {obs : X → O}
    (h : ¬ SoundKey key obs) :
    ∃ x y, lookupOrCompute key obs (store key obs Table.empty x) y ≠ obs y := by
  by_contra hall
  apply h
  intro x y hxy
  have hcorrect : lookupOrCompute key obs (store key obs Table.empty x) y = obs y := by
    by_contra hne
    exact hall ⟨x, y, hne⟩
  unfold lookupOrCompute at hcorrect
  rw [← hxy, store_key] at hcorrect
  exact hcorrect

/-- Soundness of the key is equivalent to correctness of the single-store
memo on every second input. -/
theorem soundKey_iff_store_correct {key : X → K} {obs : X → O} :
    SoundKey key obs ↔
      ∀ x y, lookupOrCompute key obs (store key obs Table.empty x) y = obs y := by
  constructor
  · intro hs x y
    exact lookupOrCompute_eq_obs
      (coherent_store_of_soundKey hs (coherent_empty key obs) x) y
  · intro hcorrect x y hkey
    have := hcorrect x y
    unfold lookupOrCompute at this
    rw [← hkey, store_key] at this
    exact this

/-- Return one observation per input and record the keys whose observations
were computed. Only the first request for a missing key evaluates its body. -/
def batch (key : X → K) (obs : X → O) (table : Table K O) : List X → List O × List K
  | [] => ([], [])
  | x :: xs =>
    match table (key x) with
    | some v =>
      let tail := batch key obs table xs
      (v :: tail.1, tail.2)
    | none =>
      let v := obs x
      let tail := batch key obs (fun k => if k = key x then some v else table k) xs
      (v :: tail.1, key x :: tail.2)

theorem batch_observations {key : X → K} {obs : X → O} (sound : SoundKey key obs)
    {table : Table K O} (valid : Coherent key obs table) (xs : List X) :
    (batch key obs table xs).1 = xs.map obs := by
  induction xs generalizing table with
  | nil => rfl
  | cons x xs ih =>
    rw [batch, List.map_cons]
    cases h : table (key x) with
    | some v => exact congrArg₂ List.cons (valid _ _ h x rfl).symm (ih valid)
    | none => exact congrArg (List.cons (obs x)) (ih (coherent_store_of_soundKey sound valid x))

/-- The order and multiplicity of all answers survive precisely when the
key distinguishes everything that matters to the observation. -/
theorem batch_iff {key : X → K} {obs : X → O} :
    (∀ xs, (batch key obs Table.empty xs).1 = xs.map obs) ↔ SoundKey key obs := by
  refine ⟨?_, fun sound => batch_observations sound (coherent_empty key obs)⟩
  intro all x y same
  have two := all [x, y]
  simpa [batch, Table.empty, same] using two

/-- Each absent key incurs exactly one computation if requested. This
counts body evaluations, independently of the cost of checking keys. -/
theorem batch_count (key : X → K) (obs : X → O) (table : Table K O) (xs : List X) (k : K) :
    (batch key obs table xs).2.count k =
      if table k = none ∧ k ∈ xs.map key then 1 else 0 := by
  induction xs generalizing table with
  | nil => simp [batch]
  | cons x xs ih =>
    rw [batch]
    cases h : table (key x) with
    | some v =>
      change (batch key obs table xs).2.count k = _
      rw [ih]
      by_cases e : k = key x <;> simp [e, h]
    | none =>
      change (key x :: (batch key obs (store key obs table x) xs).2).count k = _
      rw [List.count_cons, ih]
      by_cases e : k = key x
      · simp [e, h, store_key]
      · simp [e, Ne.symm e, store_other key obs table x e]

end Store

/-! ## The law composes -/

/-- A key that refines a sound key is sound. -/
theorem soundKey_of_refines {K' : Type uK'} {key : X → K} {obs : X → O}
    (hs : SoundKey key obs) (key' : X → K') (g : K' → K)
    (hfactor : ∀ x, key x = g (key' x)) :
    SoundKey key' obs := by
  intro x y hxy
  apply hs
  rw [hfactor x, hfactor y, hxy]

/-- A consumer that factors through a served consumer is served by the same
key. -/
theorem soundKey_comp {O' : Type uO'} {key : X → K} {obs : X → O}
    (hs : SoundKey key obs) (f : O → O') :
    SoundKey key (f ∘ obs) := by
  intro x y hxy
  simp [hs x y hxy]

/-- Two consumers served by one key are jointly served by it. -/
theorem soundKey_pair {O' : Type uO'} {key : X → K} {obs : X → O} {obs' : X → O'}
    (hs : SoundKey key obs) (hs' : SoundKey key obs') :
    SoundKey key (fun x => (obs x, obs' x)) := by
  intro x y hxy
  simp [hs x y hxy, hs' x y hxy]

/-! ## Canary: the compact-syntax key and a cost-bearing consumer -/

namespace Canary

/-- A term with its erased syntactic shape and its elaboration colour. -/
structure Term where
  shape : Nat
  colour : Bool
  deriving DecidableEq

/-- Cost depends on colour: the coloured elaboration is dearer. -/
def cost (t : Term) : Nat := if t.colour then 7 else 1

/-- The compact key forgets colour. -/
def syntaxKey (t : Term) : Nat := t.shape

/-- The provenance-bearing key retains colour. -/
def colourKey (t : Term) : Nat × Bool := (t.shape, t.colour)

/-- The compact key is unsound for the cost consumer. -/
theorem syntaxKey_unsound_for_cost : ¬ SoundKey syntaxKey cost := by
  intro h
  have := h ⟨0, true⟩ ⟨0, false⟩ rfl
  simp [cost] at this

/-- The provenance-bearing key is sound for the cost consumer. -/
theorem colourKey_sound_for_cost : SoundKey colourKey cost := by
  intro x y hxy
  simp only [colourKey, Prod.mk.injEq] at hxy
  simp [cost, hxy.2]

/-- The compact key is sound for a consumer that reads only the shape. -/
theorem syntaxKey_sound_for_shape : SoundKey syntaxKey Term.shape :=
  fun _ _ h => h

/-- The concrete wrong answer: store the coloured term, look up the plain one,
receive the coloured cost. -/
theorem syntax_memo_returns_wrong_cost :
    lookupOrCompute syntaxKey cost
        (store syntaxKey cost Table.empty ⟨0, true⟩) ⟨0, false⟩ = 7 ∧
      cost ⟨0, false⟩ = 1 := by
  refine ⟨?_, rfl⟩
  unfold lookupOrCompute
  rw [show syntaxKey ⟨0, false⟩ = syntaxKey ⟨0, true⟩ from rfl, store_key]
  rfl

/-- The provenance-bearing memo answers correctly on the same sequence, and
its eviction to the empty table answers the same. -/
theorem colour_memo_correct_and_evictable :
    lookupOrCompute colourKey cost
        (store colourKey cost Table.empty ⟨0, true⟩) ⟨0, false⟩ = 1 ∧
      lookupOrCompute colourKey cost Table.empty ⟨0, false⟩ = 1 := by
  constructor
  · exact lookupOrCompute_eq_obs
      (coherent_store_of_soundKey colourKey_sound_for_cost
        (coherent_empty colourKey cost) _) _
  · rfl

end Canary

/-! ## Finite retention: per-group counts and a global charge limit

The input list is in the retention policy's priority order. Charges can count
term words rather than physical memory; the bound below concerns exactly that
declared charge. Selecting entries preserves their order and never invents an
entry. Policy ordering and native storage accounting are separate obligations.
-/

namespace Retention

variable {G : Type uK'} [DecidableEq G]

def charge (weight : K → Nat) : List K → Nat
  | [] => 0
  | k :: ks => weight k + charge weight ks

def groupCount (group : K → G) (g : G) : List K → Nat
  | [] => 0
  | k :: ks => (if group k = g then 1 else 0) + groupCount group g ks

/-- Keep the next entry if both its group and its charge fit. An oversized
entry is skipped, so a later affordable entry can still be retained. -/
def select (group : K → G) (weight : K → Nat) (quota : G → Nat)
    (budget : Nat) : List K → List K
  | [] => []
  | k :: ks =>
    if 0 < quota (group k) ∧ weight k ≤ budget then
      k :: select group weight
        (fun g => if g = group k then quota g - 1 else quota g)
        (budget - weight k) ks
    else select group weight quota budget ks

theorem select_sublist (group : K → G) (weight : K → Nat) (quota : G → Nat)
    (budget : Nat) (keys : List K) :
    List.Sublist (select group weight quota budget keys) keys := by
  induction keys generalizing quota budget with
  | nil => exact List.Sublist.refl _
  | cons k ks ih =>
    by_cases h : 0 < quota (group k) ∧ weight k ≤ budget
    · simpa [select, h] using (ih _ _).cons_cons k
    · simpa [select, h] using (ih quota budget).cons k

theorem select_charge_le (group : K → G) (weight : K → Nat) (quota : G → Nat)
    (budget : Nat) (keys : List K) :
    charge weight (select group weight quota budget keys) ≤ budget := by
  induction keys generalizing quota budget with
  | nil => simp [select, charge]
  | cons k ks ih =>
    by_cases h : 0 < quota (group k) ∧ weight k ≤ budget
    · simp only [select, ite_eq_left h, charge]
      have tail := ih (fun g => if g = group k then quota g - 1 else quota g)
        (budget - weight k)
      omega
    · simpa [select, h] using ih quota budget

theorem select_groupCount_le (group : K → G) (weight : K → Nat) (quota : G → Nat)
    (budget : Nat) (keys : List K) (g : G) :
    groupCount group g (select group weight quota budget keys) ≤ quota g := by
  induction keys generalizing quota budget with
  | nil => simp [select, groupCount]
  | cons k ks ih =>
    by_cases h : 0 < quota (group k) ∧ weight k ≤ budget
    · simp only [select, ite_eq_left h, groupCount]
      have tail := ih (fun g => if g = group k then quota g - 1 else quota g)
        (budget - weight k)
      by_cases hg : group k = g
      · simp only [hg, ite_true] at *
        omega
      · simp only [ite_eq_right hg, ite_eq_right (Ne.symm hg)] at *
        omega
    · simpa [select, h] using ih quota budget

section Table

variable [DecidableEq K]

/-- Evict entries outside the selected keys; a retained value is left intact. -/
def restrict (keys : List K) (table : Table K O) : Table K O :=
  fun k => if k ∈ keys then table k else none

theorem restrict_subtable (keys : List K) (table : Table K O) :
    Subtable (restrict keys table) table := by
  intro k o h
  by_cases hk : k ∈ keys
  · simpa [restrict, hk] using h
  · simp [restrict, hk] at h

/-- The bounded selector is a real eviction operation. It may lose reuse but
serves precisely the same consumer observation on a coherent table. -/
theorem bounded_lookup_eq {key : X → K} {obs : X → O} {table : Table K O}
    (coherent : Coherent key obs table) (group : K → G) (weight : K → Nat)
    (quota : G → Nat) (budget : Nat) (keys : List K) (x : X) :
    lookupOrCompute key obs
      (restrict (select group weight quota budget keys) table) x =
      lookupOrCompute key obs table x :=
  lookupOrCompute_evict coherent (restrict_subtable _ _) x

end Table

/-- A tightened charge limit can force every retained entry out. -/
theorem select_eq_nil_of_overweight (group : K → G) (weight : K → Nat)
    (quota : G → Nat) (budget : Nat) (keys : List K)
    (overweight : ∀ k ∈ keys, budget < weight k) :
    select group weight quota budget keys = [] := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    have large : budget < weight k := overweight k (by simp)
    have skip : ¬ (0 < quota (group k) ∧ weight k ≤ budget) := by omega
    simp only [select, ite_eq_right skip]
    exact ih (fun x hx => overweight x (by simp [hx]))

/-- Separate occurrences stay separate if both fit; the selector is not a
set conversion. -/
theorem equal_occurrences_retained :
    select (fun (_ : Nat) => ()) (fun _ => 1) (fun _ => 3) 3 [7, 7] = [7, 7] := by
  decide

/-- Keeping a table unchanged merely because no new entry was inserted is
invalid when its charge limit changes. Re-running selection restores the bound. -/
theorem stale_limit_control :
    charge (fun (_ : Nat) => 4) [7, 7] ≤ 8 ∧
    ¬ charge (fun (_ : Nat) => 4) [7, 7] ≤ 1 ∧
    select (fun (_ : Nat) => ()) (fun _ => 4) (fun _ => 3) 1 [7, 7] = [] := by
  decide

end Retention

/-! ## Demand identity is not syntax

Two demands can share their source syntax while being different choice
instances.  A memo keyed by the source alone then answers the second demand
with the choice the first one made.  A key that also carries the demand's
origin and whether its input is already evaluated is sound: this is the key
under which a completed shared demand may be reused. -/

namespace DemandIdentity

/-- A demand: its source syntax, the origin of its choice instance, and
whether its input is already evaluated. -/
structure Demand where
  source : Nat
  origin : Nat
  ready : Bool
  deriving DecidableEq

/-- The observed result of a demand: the choice made by its origin (two
origins, two independent choices) together with its readiness. -/
def result (demand : Demand) : Bool × Bool := (demand.origin % 2 == 0, demand.ready)

/-- The syntax-only key. -/
def sourceKey (demand : Demand) : Nat := demand.source

/-- The key of source, demand origin and ready role. -/
def demandKey (demand : Demand) : Nat × Nat × Bool := (demand.source, demand.origin, demand.ready)

/-- Equal syntax does not determine the result of a choice. -/
theorem sourceKey_unsound : ¬ SoundKey sourceKey result := by
  intro sound
  have same := sound ⟨1, 0, true⟩ ⟨1, 1, true⟩ rfl
  simp [result] at same

/-- The demand key is sound. -/
theorem demandKey_sound : SoundKey demandKey result := by
  intro first second equal
  simp only [demandKey, Prod.mk.injEq] at equal
  simp [result, equal.2.1, equal.2.2]

/-- The concrete wrong answer: a memo keyed by syntax returns the first
demand's choice for the second demand. -/
theorem source_memo_returns_other_choice :
    lookupOrCompute sourceKey result (store sourceKey result Table.empty ⟨1, 0, true⟩)
        ⟨1, 1, true⟩ ≠ result ⟨1, 1, true⟩ := by
  decide

/-- The demand-keyed memo answers both demands correctly. -/
theorem demand_memo_correct :
    lookupOrCompute demandKey result (store demandKey result Table.empty ⟨1, 0, true⟩)
        ⟨1, 1, true⟩ = result ⟨1, 1, true⟩ := by
  decide

end DemandIdentity

end Mettapedia.GSLT.Dynamics.MemoizationObserver
