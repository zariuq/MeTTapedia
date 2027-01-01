module

public import Mettapedia.Machines.ReadOnlyQuerySupport
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Pi

/-!
# What a pure inspection of free variables has to remember

A read reports whether a resolved variable is free. Instantiation can change
a positive answer to a negative one at a specified set of writable identities.
The observer keeps the ordered read path as well as the final answer. A query
can choose its next read from earlier replies.

We price two different interfaces. When the writable set is given, testing a
free identity needs a single permission bit. When it will be supplied later,
a summary must distinguish all possible sets of free identities reached.
The number of probes into an externally held write mask is a separate cost.
The estimates concern a fixed observation interval without unbinding.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.BorrowedTests

open ReadOnlyQuery

variable {X A : Type*}

/-- Within a branch, a free identity in the write set may become bound. -/
def Instantiates (initial writes later : X → Bool) : Prop :=
  ∀ x, later x = initial x ∨ (writes x = true ∧ later x = false)

def Stable (initial : X → Bool) (p : Program X Bool A) (writes : X → Bool) : Prop :=
  ∀ later, Instantiates initial writes later → run later p = run initial p

variable [DecidableEq X]

/-- Exactly the identities observed free along this run. -/
def support (initial : X → Bool) (p : Program X Bool A) : List X :=
  (((run initial p).reads.filter Prod.snd).map Prod.fst).dedup

theorem mem_support (initial : X → Bool) (p : Program X Bool A) (x : X) :
    x ∈ support initial p ↔ (x, true) ∈ (run initial p).reads := by
  simp [support, List.mem_map, List.mem_filter]

/-- An allowed write to one observed free identity distinguishes two runs. -/
theorem separate (initial writes : X → Bool) (p : Program X Bool A)
    (x : X) (seen : x ∈ support initial p) (may : writes x = true) :
    ∃ later, Instantiates initial writes later ∧ run later p ≠ run initial p := by
  let later := Function.update initial x false
  refine ⟨later, ?_, ?_⟩
  · intro y
    by_cases h : y = x
    · exact Or.inr ⟨h.symm ▸ may, by simp [later, h]⟩
    · exact Or.inl (by simp [later, h])
  · intro same
    have read := (mem_support initial p x).mp seen
    rw [← same] at read
    have value := run_agrees later p (x, true) read
    simp [later] at value

theorem stable_iff (initial writes : X → Bool) (p : Program X Bool A) :
    Stable initial p writes ↔ ∀ x ∈ support initial p, writes x = false := by
  constructor
  · intro stable x seen
    cases h : writes x with
    | false => rfl
    | true =>
      obtain ⟨later, legal, different⟩ := separate initial writes p x seen h
      exact False.elim (different (stable later legal))
  · intro safe later legal
    apply run_eq_of_agrees
    rintro ⟨x, b⟩ mem
    have old : initial x = b := run_agrees initial p _ mem
    rcases legal x with same | ⟨write, bound⟩
    · exact same.trans old
    cases b with
    | false => exact bound
    | true => exact False.elim (Bool.noConfusion (write.symm.trans (safe x
        ((mem_support initial p x).mpr mem))))

/-- Query the mask until it forbids reuse. -/
def check : List X → Program X Bool Bool
  | [] => .pure true
  | x :: xs => .read x fun allowed => if allowed then .pure false else check xs

omit [DecidableEq X] in
theorem check_iff (writes : X → Bool) (xs : List X) :
    (run writes (check xs)).answer = true ↔ ∀ x ∈ xs, writes x = false := by
  induction xs with
  | nil => simp [check, run]
  | cons x xs ih =>
    cases h : writes x <;> simp [check, run, h, ih]

theorem check_correct (initial writes : X → Bool) (p : Program X Bool A) :
    (run writes (check (support initial p))).answer = true ↔ Stable initial p writes :=
  (check_iff writes _).trans (stable_iff initial writes p).symm

omit [DecidableEq X] in
theorem check_reads (writes : X → Bool) (xs : List X) (safe : ∀ x ∈ xs, writes x = false) :
    (run writes (check xs)).reads.map Prod.fst = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have off := safe x (by simp)
    simp [check, run, off, ih (fun y mem => safe y (by simp [mem]))]

/-- Even an adaptive test must query every distinct reached free identity
on a successful validation. Switching exactly that bit defeats a shorter path. -/
theorem required (initial : X → Bool) (p : Program X Bool A)
    (validator : Program X Bool Bool)
    (right : ∀ m, (run m validator).answer = true ↔ Stable initial p m)
    (writes : X → Bool) (safe : Stable initial p writes)
    (x : X) (seen : x ∈ support initial p) :
    x ∈ (run writes validator).reads.map Prod.fst := by
  apply must_read_changed (fun m => (run m validator).answer) validator (fun _ => rfl)
    writes x true
  intro same
  have wrong := (right (Function.update writes x true)).mp (same.trans ((right writes).mpr safe))
  have off := (stable_iff initial _ p).mp wrong x seen
  simp at off

theorem minimum (initial : X → Bool) (p : Program X Bool A)
    (validator : Program X Bool Bool)
    (right : ∀ m, (run m validator).answer = true ↔ Stable initial p m)
    (writes : X → Bool) (safe : Stable initial p writes) :
    (run writes (check (support initial p))).reads.length ≤
      (run writes validator).reads.length := by
  have sub : support initial p ⊆ (run writes validator).reads.map Prod.fst :=
    fun {x} seen => required initial p validator right writes safe x seen
  have len := (List.nodup_dedup _).length_le_of_subset sub
  have reads := check_reads writes _ ((stable_iff initial writes p).mp safe)
  rw [← List.length_map (f := Prod.fst) (as := (run writes (check (support initial p))).reads), reads]
  simpa only [support, List.length_map] using len

/-- A single possible binding suffices to tell exactly which positive
observations are in the support. -/
def one (x : X) (y : X) := decide (y = x)

theorem one_iff (initial : X → Bool) (p : Program X Bool A) (x : X) :
    Stable initial p (one x) ↔ x ∉ support initial p := by
  rw [stable_iff]
  constructor
  · intro valid mem
    simpa [one] using valid x mem
  · intro absent y seen
    have ne : y ≠ x := fun h => absent (h ▸ seen)
    simp [one, ne]

/-- The order and multiplicity of the inspection still matter to its
client. For the narrower question of stability under *all* write masks,
equality of supports is the exact quotient. -/
theorem same_profile {B : Type*} (i j : X → Bool) (p : Program X Bool A)
    (q : Program X Bool B) :
    (∀ m, Stable i p m ↔ Stable j q m) ↔
      (support i p).toFinset = (support j q).toFinset := by
  constructor
  · intro profile
    ext x
    simpa [one_iff] using not_congr (profile (one x))
  · intro eq m
    have mem (x : X) : x ∈ support i p ↔ x ∈ support j q := by
      simpa using (show x ∈ (support i p).toFinset ↔ x ∈ (support j q).toFinset by rw [eq])
    simp only [stable_iff, mem]

/-- Every subset occurs, even among programs with the same final answer. -/
def visit : List X → Program X Bool Unit
  | [] => .pure ()
  | x :: xs => .read x fun _ => visit xs

theorem visit_support (xs : List X) (x : X) :
    x ∈ support (fun _ => true) (visit xs) ↔ x ∈ xs := by
  simp only [mem_support]
  induction xs with
  | nil => simp [run, visit]
  | cons y ys ih => simp [run, visit, ih]

/-- A summary for arbitrary future masks can be exactly the set of
identities observed free. -/
theorem encode (initial writes : X → Bool) (p : Program X Bool A) :
    (run writes (check (support initial p).toFinset.toList)).answer = true ↔
      Stable initial p writes := by
  rw [check_iff, stable_iff]
  simp

/-- At least 2^n different summaries are necessary if every read set
over n identities is possible and the write mask arrives after encoding. -/
theorem minimum_codes {Code : Type*} [Fintype Code] [Fintype X]
    (save : Program X Bool Unit → Code) (valid : Code → (X → Bool) → Bool)
    (right : ∀ p w, valid (save p) w = true ↔ Stable (fun _ => true) p w) :
    2 ^ Fintype.card X ≤ Fintype.card Code := by
  let code (xs : Finset X) := save (visit xs.toList)
  have injective : Function.Injective code := by
    intro xs ys eq
    change save (visit xs.toList) = save (visit ys.toList) at eq
    ext x
    have same : Stable (fun _ => true) (visit xs.toList) (one x) ↔
        Stable (fun _ => true) (visit ys.toList) (one x) := by
      rw [← right, ← right, eq]
    simpa [one_iff, visit_support] using (not_congr same)
  simpa only [Fintype.card_finset] using Fintype.card_le_of_injective code injective

def withhold (sensitive : Bool) (x : A) : Option A :=
  if sensitive then none else some x

/-- A permission bit can be supplied before running the query. A positive
answer that could disappear must be handed back to the owner. -/
def readFree (initial writes : X → Bool) (x : X) : Option Bool :=
  withhold (initial x && writes x) (initial x)

/-- Refusal occurs only if execution reaches a sensitive question. -/
def inspect (initial writes : X → Bool) : Program X Bool A → Option (Observation X Bool A)
  | .pure a => some ⟨a, []⟩
  | .read x k =>
    match readFree initial writes x with
    | none => none
    | some v => (inspect initial writes (k v)).map (fun tail => ⟨tail.answer, (x,v) :: tail.reads⟩)

omit [DecidableEq X] in
theorem inspect_eq (initial writes : X → Bool) (p : Program X Bool A) :
    inspect initial writes p =
      withhold ((run initial p).reads.any fun r => r.2 && writes r.1) (run initial p) := by
  induction p with
  | pure a => rfl
  | read x k ih =>
    rw [inspect, readFree, run]
    simp only [List.any_cons]
    cases h : (initial x && writes x) with
    | true => rfl
    | false =>
      change (inspect initial writes (k (initial x))).map _ = _
      rw [ih]
      generalize ((run initial (k (initial x))).reads.any fun r => r.2 && writes r.1) = hit
      cases hit <;> rfl

theorem inspect_exact (initial writes : X → Bool) (p : Program X Bool A) :
    inspect initial writes p = some (run initial p) ↔ Stable initial p writes := by
  rw [inspect_eq, withhold, stable_iff]
  simp [List.any_eq_true, mem_support]

theorem inspect_sound (initial writes later : X → Bool) (p : Program X Bool A)
    (legal : Instantiates initial writes later) (answer : Observation X Bool A)
    (accepted : inspect initial writes p = some answer) :
    run later p = answer := by
  have eq := accepted
  rw [inspect_eq, withhold] at eq
  split at eq
  · contradiction
  · have same := Option.some.inj eq
    rw [← same] at accepted ⊢
    exact (inspect_exact initial writes p).mp accepted later legal

/-- With one fixed identity already known free, its future writers need
only one bit of distinction. No constant permission can be exact. -/
theorem one_bit {Code : Type*} [Fintype Code] (x : X)
    (save : (X → Bool) → Code) (allow : Code → Bool)
    (right : ∀ w, allow (save w) = true ↔
      Stable (fun _ => true) (.read x fun b => .pure b) w) :
    2 ≤ Fintype.card Code := by
  have at_x (w : X → Bool) : allow (save w) = true ↔ w x = false := by
    simp [right, stable_iff, support, run]
  let code (b : Bool) := save (fun _ => b)
  have inj : Function.Injective code := by
    intro a b eq
    have same := (at_x (fun _ => a)).symm.trans
      ((iff_of_eq (congrArg (fun c => allow c = true) eq)).trans (at_x (fun _ => b)))
    cases a <;> cases b <;> simp at same ⊢
  simpa using Fintype.card_le_of_injective code inj

/-- Two possible continuations, only one of which reaches the writer. -/
def branch : Program Bool Bool Bool :=
  .read false fun free => if free then .pure true else .read true Program.pure

theorem unvisited_safe :
    Stable (fun _ => true) branch (one true) := by
  rw [one_iff]
  simp [branch, support, run]

theorem reached_declines :
    inspect id (one true) branch = none ∧
    (run id branch).answer ≠ (run (fun _ => false) branch).answer := by
  decide +kernel

/-- If only the final answer is kept, a redundant test need not be
protected. This distinguishes the two observation problems. -/
theorem answer_alone (x : X) :
    let p : Program X Bool Unit := .read x fun _ => .pure ()
    (∀ i j, (run i p).answer = (run j p).answer) ∧
    ¬ Stable (fun _ => true) p (one x) := by
  simp [one_iff, support, run]

end Mettapedia.Machines.BorrowedTests
