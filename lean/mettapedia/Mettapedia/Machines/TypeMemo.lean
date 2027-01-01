module

public import Mettapedia.Machines.ReadOnlyQuery

/-!
# Omission of unobserved values during type inference

The caller can request a type, additional checking and a value.
Only a successful check can discharge a later checked request.
Choosing which results to intern is independent of these three
requirements. A cache entry stands for a successful observation
at its exact key, including any environment and edition in use.

Work, memory exhaustion and the names of newly allocated locations
are outside this observation. A failure returned by the underlying
type procedure, on the other hand, is preserved exactly.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.TypeMemo

open ReadOnlyQuery

structure Query (K : Type) where
  key : K
  check : Bool
  value : Bool

/-- A miss runs the selected mode once. The two algorithms can have
different failure modes. A success with checking must have the same
type in the mode which omits checks. -/
structure Procedure (K T V E : Type) where
  infer : K → Bool → Except E T
  close : K → V
  forget : ∀ {k t}, infer k true = .ok t → infer k false = .ok t

variable {K T V E A : Type}

abbrev Reply (E T V : Type) := Except E (T × Option V)

def compute (a : Procedure K T V E) (k : K) (checked : Bool) : Except E T :=
  a.infer k checked

/-- A special case for a shared inference followed by an optional test. -/
def afterInference (raw : K → Except E T) (validate : K → T → Option E)
    (close : K → V) : Procedure K T V E where
  infer k check :=
    match raw k with
    | .error e => .error e
    | .ok t =>
      if check then
        match validate k t with
        | none => .ok t
        | some e => .error e
      else .ok t
  close := close
  forget := by
    intro k t
    cases h : raw k with
    | error => simp
    | ok ty => cases test : validate k ty <;> simp [test]

/-- The order on the two requests is the largest uniform rule for
reusing a successful call, over all procedures. It uses no information
about which checks succeed for a particular input. -/
theorem reuse_iff (stored asked : Bool) :
    (!asked || stored) = true ↔
      ∀ {K T V E : Type} (a : Procedure K T V E) (k : K) (t : T),
        compute a k stored = .ok t → compute a k asked = .ok t := by
  constructor
  · intro order K T V E a k t yes
    cases stored <;> cases asked
    · exact yes
    · cases order
    · exact a.forget yes
    · exact yes
  · intro allowed
    cases stored <;> cases asked <;> try rfl
    let bad := afterInference (fun n : Nat => Except.ok n) (fun _ _ => some true) (fun n => n * 2)
    have h := allowed bad 1 1 rfl
    cases h

def answer (a : Procedure K T V E) (q : Query K) : Reply E T V :=
  match compute a q.key q.check with
  | .error e => .error e
  | .ok t => .ok (t, if q.value then some (a.close q.key) else none)

structure Cell (T V : Type) where
  checked : Bool
  type : T
  self : V

abbrev Table (K T V : Type) := K → Option (Cell T V)

def Valid (a : Procedure K T V E) (cache : Table K T V) :=
  ∀ k c, cache k = some c →
    compute a k c.checked = .ok c.type ∧ c.self = a.close k

def use (q : Query K) (c : Cell T V) := !q.check || c.checked

/-- Creating the key's value and publishing its type are separate
decisions. A request for the value does not force publication. -/
structure Step (K T V E : Type) where
  reply : Reply E T V
  table : Table K T V
  closes : Nat
  searches : Nat

def resolve [DecidableEq K] (a : Procedure K T V E) (cache : Table K T V)
    (q : Query K) (save : Bool) : Step K T V E :=
  match (cache q.key).filter (use q) with
  | some c => ⟨.ok (c.type, if q.value then some c.self else none), cache, 0, 0⟩
  | none =>
    match compute a q.key q.check with
    | .error e => ⟨.error e, cache, 0, 1⟩
    | .ok t =>
      if save || q.value then
        let v := a.close q.key
        let next := if save then Function.update cache q.key (some ⟨q.check,t,v⟩) else cache
        ⟨.ok (t, if q.value then some v else none), next, 1, 1⟩
      else ⟨.ok (t, none), cache, 0, 1⟩

variable {a : Procedure K T V E} {cache : Table K T V} {q : Query K} {c : Cell T V}

theorem usable (good : Valid a cache) (here : cache q.key = some c) (allowed : use q c) :
    compute a q.key q.check = .ok c.type := by
  have prior := (good _ _ here).1
  cases flag : c.checked <;> cases asks : q.check <;> rw [flag] at prior
  · exact prior
  · simp [use, flag, asks] at allowed
  · exact a.forget prior
  · exact prior

variable [DecidableEq K]

theorem record (good : Valid a cache) {t : T}
    (ok : compute a q.key q.check = .ok t) :
    Valid a (Function.update cache q.key (some ⟨q.check,t,a.close q.key⟩)) := by
  intro k c found
  by_cases same : k = q.key
  · subst k
    rw [Function.update_self] at found
    cases found
    exact ⟨ok, rfl⟩
  · rw [Function.update_of_ne same] at found
    exact good _ _ found

theorem resolve_spec (good : Valid a cache) (q : Query K) (save : Bool) :
    let r := resolve a cache q save
    r.reply = answer a q ∧ Valid a r.table ∧
      (r.closes = 1 ↔ r.searches = 1 ∧ (save || q.value) ∧ ∃ t, compute a q.key q.check = .ok t) := by
  simp only [resolve, answer]
  cases found : (cache q.key).filter (use q) with
  | some c =>
    obtain ⟨hit, right⟩ := Option.filter_eq_some_iff.mp found
    rw [usable good hit right]
    simp [(good _ _ hit).2, good]
  | none =>
    cases h : compute a q.key q.check with
    | error e => simp [good]
    | ok t =>
      have stored := record (q := q) good h
      cases save <;> cases cost : q.value <;> simp [good, stored]

/-- Every hint, including one based on approximate static use counts,
may omit the closure on a type-only miss. -/
theorem type_only (a : Procedure K T V E) (cache : Table K T V) (q : Query K)
    (unused : q.value = false) : (resolve a cache q false).closes = 0 := by
  unfold resolve
  split
  · rfl
  · split <;> simp [unused]

end Mettapedia.Machines.TypeMemo
