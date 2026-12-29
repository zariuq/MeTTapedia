module

public import Mathlib.Data.List.Basic

/-!
# Indexing a constructor prefix on demand

The observer can disclose a field and a tail or decline. The client
may retain a prefix in the order of the constructor occurrences. A
later demand reads from that prefix or continues at its last tail.
A miss supplies no equation about the current tail. Input states can be
shared or cyclic, since the requested position bounds every traversal.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Places.ConstructorPrefix

variable {S A : Type*}

abbrev View (S A : Type*) := S → Option (A × S)

def read (view : View S A) : Nat → S → Option A
  | 0, root => (view root).map Prod.fst
  | n+1, root => (view root).bind (fun pair => read view n pair.2)

structure Cursor (S A : Type*) where
  items : List A
  tail : S

def start (s : S) : Cursor S A := ⟨[],s⟩

/-- Each slot denotes an occurrence reached from this root. -/
inductive Chain (view : View S A) : S → List A → S → Prop
  | nil (s : S) : Chain view s [] s
  | cons {s t u : S} {x : A} {xs : List A} :
      view s = some (x,t) → Chain view t xs u → Chain view s (x::xs) u

variable {view other : View S A} {s t u : S} {xs ys : List A} {p : Cursor S A}

theorem Chain.append (a : Chain view s xs t) (b : Chain view t ys u) :
    Chain view s (xs ++ ys) u := by
  induction a with
  | nil => exact b
  | cons head _ ih => exact .cons head (ih b)

theorem Chain.cached (seen : Chain view s xs t) {i : Nat} (within : i < xs.length) :
    read view i s = xs[i]? := by
  induction seen generalizing i with
  | nil => simp at within
  | cons head _ ih =>
    cases i with
    | zero => simp [read,head]
    | succ i =>
      simp only [List.length_cons,Nat.succ_lt_succ_iff] at within
      simpa only [read,head,Option.bind_some,List.getElem?_cons_succ] using ih within

theorem Chain.after (seen : Chain view s xs t) (n : Nat) :
    read view (xs.length+n) s = read view n t := by
  induction seen with
  | nil => simp
  | cons head _ ih => simp [List.length_cons,Nat.succ_add,read,head,ih]

/-- Pull at most n more cells. The unknown tail stays as a potential
source of a later computation. -/
def take (view : View S A) : Nat → S → Cursor S A
  | 0, s => start s
  | n+1, s =>
    match view s with
    | none => start s
    | some (x,t) =>
      let suffix := take view n t
      ⟨x :: suffix.items,suffix.tail⟩

theorem take_chain (view : View S A) (n : Nat) (s : S) :
    Chain view s (take view n s).items (take view n s).tail := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    rw [take]
    cases h : view s with
    | none => exact .nil _
    | some pair =>
      obtain ⟨x,t⟩ := pair
      exact .cons h (ih t)

theorem take_length (view : View S A) (n : Nat) (s : S) :
    (take view n s).items.length ≤ n ∧
    ((take view n s).items.length < n → view (take view n s).tail = none) := by
  induction n generalizing s with
  | zero => simp [take,start]
  | succ n ih =>
    rw [take]
    cases h : view s with
    | none => simp [start,h]
    | some pair =>
      obtain ⟨x,t⟩ := pair
      simpa using ih t

def extend (view : View S A) (n : Nat) (p : Cursor S A) : Cursor S A :=
  let extra := take view (n-p.items.length) p.tail
  ⟨p.items ++ extra.items, extra.tail⟩

theorem Chain.extended (seen : Chain view s p.items p.tail) (n : Nat) :
    Chain view s (extend view n p).items (extend view n p).tail :=
  seen.append (take_chain view _ _)

theorem grow (view : View S A) (n : Nat) (p : Cursor S A) :
    p.items.length ≤ (extend view n p).items.length ∧
    (extend view n p).items.length ≤ max p.items.length n ∧
    ((extend view n p).items.length < n → view (extend view n p).tail = none) := by
  obtain ⟨bound,stop⟩ := take_length view (n-p.items.length) p.tail
  simp only [extend,List.length_append]
  exact ⟨by omega,by omega, fun h => stop (by omega)⟩

theorem warm (view : View S A) (n : Nat) (p : Cursor S A) (past : n ≤ p.items.length) :
    extend view n p = p := by
  simp [extend,Nat.sub_eq_zero_of_le past,take,start]

theorem beyond (seen : Chain view s xs t) (stop : view t = none)
    {i : Nat} (out : xs.length ≤ i) : read view i s = none := by
  have eq := seen.after (i-xs.length)
  rw [Nat.add_sub_of_le out] at eq
  rw [eq]
  cases i-xs.length <;> simp [read,stop]

theorem exact_answer (seen : Chain view s p.items p.tail) (i : Nat) :
    (extend view (i+1) p).items[i]? = read view i s := by
  have closed := seen.extended (i+1)
  by_cases hit : i < (extend view (i+1) p).items.length
  · exact (closed.cached hit).symm
  · rw [List.getElem?_eq_none (by omega)]
    exact (beyond closed ((grow _ _ _).2.2 (by omega)) (by omega)).symm

/-- On a hit the cursor grows by exactly the uncovered distance. -/
theorem hit_length (seen : Chain view s p.items p.tail) {i : Nat} {x : A}
    (hit : read view i s = some x) :
    (extend view (i+1) p).items.length = max p.items.length (i+1) := by
  obtain ⟨lower,upper,_⟩ := grow view (i+1) p
  have atSlot := (exact_answer seen i).trans hit
  obtain ⟨bound,_⟩ := List.getElem?_eq_some_iff.mp atSlot
  omega

/-- A query stream pays once for each retained cell, independent of
the order of demands. Failed probes at an unknown tail are separate. -/
def charge (view : View S A) : Cursor S A → List Nat → Nat
  | _, [] => 0
  | p, i :: is =>
    let q := extend view (i+1) p
    (q.items.length - p.items.length) + charge view q is

def height : List Nat → Nat
  | [] => 0
  | i :: is => max (i+1) (height is)

theorem charge_exact (seen : Chain view s p.items p.tail) (requests : List Nat)
    (hits : ∀ i ∈ requests, ∃ x, read view i s = some x) :
    charge view p requests = height requests - p.items.length := by
  induction requests generalizing p with
  | nil => simp [height,charge]
  | cons i is ih =>
    obtain ⟨x,hit⟩ := hits i List.mem_cons_self
    rw [charge,height,ih (seen.extended (i+1)) (fun j hj => hits j (List.mem_cons_of_mem _ hj))]
    rw [hit_length seen hit]
    omega

/-- The state and the stored field can be interpreted in a fresh
environment. The only required law concerns successful reads. In
particular, the target can expose a longer tail. -/
def Carries {T B : Type*} (view : View S A) (target : View T B)
    (state : S → T) (field : A → B) : Prop :=
  ∀ {s x t}, view s = some (x,t) → target (state s) = some (field x,state t)

theorem Chain.map {T B : Type*} {target : View T B} {state : S → T} {field : A → B}
    (seen : Chain view s xs t) (h : Carries view target state field) :
    Chain target (state s) (xs.map field) (state t) := by
  induction seen with
  | nil => exact .nil _
  | cons head _ ih => exact .cons (h head) ih

theorem read_map {T B : Type*} {target : View T B} {state : S → T} {field : A → B}
    (h : Carries view target state field) {n : Nat} {x : A}
    (hit : read view n s = some x) : read target n (state s) = some (field x) := by
  induction n generalizing s with
  | zero =>
    cases seen : view s with
    | none => simp [read,seen] at hit
    | some pair =>
      obtain ⟨y,t⟩ := pair
      simp only [read,seen,Option.map_some,Option.some.injEq] at hit
      simp only [read,h seen,Option.map_some,hit]
  | succ n ih =>
    cases seen : view s with
    | none => simp [read,seen] at hit
    | some pair =>
      obtain ⟨y,t⟩ := pair
      simp only [read,seen,Option.bind_some] at hit
      simpa only [read,h seen,Option.bind_some] using ih hit

/-- Count actual calls to the observer, including the first one that
declines. An already retained field needs none. -/
def probes (view : View S A) : Nat → S → Nat
  | 0, _ => 0
  | n+1, s =>
    match view s with
    | none => 1
    | some (_,t) => probes view n t + 1

theorem take_probes (view : View S A) (n : Nat) (s : S) :
    probes view n s = (take view n s).items.length +
      if (take view n s).items.length < n then 1 else 0 := by
  induction n generalizing s with
  | zero => simp [probes,take,start]
  | succ n ih =>
    cases seen : view s with
    | none => simp [probes,take,seen,start]
    | some pair =>
      obtain ⟨y,t⟩ := pair
      simp only [probes,take,seen,List.length_cons,Nat.succ_lt_succ_iff,ih]
      omega

def work (view : View S A) : Cursor S A → List Nat → Nat
  | _, [] => 0
  | p, i :: is =>
    probes view (i+1-p.items.length) p.tail + work view (extend view (i+1) p) is

theorem work_exact (seen : Chain view s p.items p.tail) (requests : List Nat) :
    work view p requests = charge view p requests +
      (requests.countP fun n => (read view n s).isNone) := by
  induction requests generalizing p with
  | nil => simp [work,charge]
  | cons i is ih =>
    rw [work,charge,List.countP_cons,ih (seen.extended (i+1)),take_probes,← exact_answer seen i]
    have hn : ((extend view (i+1) p).items[i]?).isNone = true ↔
        (extend view (i+1) p).items.length ≤ i := by simp
    simp only [hn]
    simp only [extend,List.length_append]
    split_ifs <;> omega

/-- With successful reads only, the number of calls depends on the
largest request and the incoming prefix, including for cyclic input. -/
theorem hits_exact (seen : Chain view s p.items p.tail) (requests : List Nat)
    (hits : ∀ i ∈ requests, ∃ x, read view i s = some x) :
    work view p requests = height requests - p.items.length := by
  rw [work_exact seen,charge_exact seen requests hits]
  have zero : (requests.countP fun n => (read view n s).isNone) = 0 := by
    refine List.countP_eq_zero.mpr ?_
    intro i hi
    obtain ⟨_,eq⟩ := hits i hi
    simp [eq]
  rw [zero,Nat.add_zero]

namespace Controls

def cycle (i : Nat) : Option (Nat × Nat) := some (i,1-i)

theorem repeated :
    (extend cycle 5 (start 0)).items = [0,1,0,1,0] ∧
    charge cycle (start 0) [4,1,3,4,0] = 5 := by decide

theorem changed_root :
    read cycle 1 1 ≠ (extend cycle 3 (start 0)).items[1]? := by decide

theorem unknown_tail : read (fun n => if n = 0 then some (7,1) else none) 1 0 = none := by
  decide

def short (i : Nat) : Option (Nat × Nat) :=
  if i < 2 then some (i,i+1) else none

/-- Two successful constructor observations, then two failed probes.
A request inside the prefix after the miss remains free. -/
theorem resumed :
    charge short (start 0) [0,5,1,2] = 2 ∧
    work short (start 0) [0,5,1,2] = 4 := by decide

/-- A new environment changes the value of every exposed field. The
shape of the prefix survives the change. It would be incorrect to
serve the earlier values unchanged. -/
theorem reinterpret :
    Carries cycle (fun n => some (n+17,1-n)) id (· + 17) ∧
    read cycle 1 0 ≠ read (fun n => some (n+17,1-n)) 1 0 := by
  constructor
  · intro s x t h
    simp only [cycle,Option.some.injEq,Prod.mk.injEq] at h
    rw [← h.1,← h.2]
    rfl
  · decide

/-- One tested default can hide a recursive call with the wrong
parameter. Agreement on that sample does not justify the open rule. -/
def replaceDefault (xs : List Nat) (i d : Nat) : Nat :=
  match xs, i with
  | [], _ => d
  | x :: _, 0 => x
  | _ :: tail, i+1 => replaceDefault tail i 0

theorem bad_default :
    (∀ x xs i, replaceDefault (x :: xs) (i+1) 0 = replaceDefault xs i 0) ∧
    ¬ (∀ x xs i d, replaceDefault (x :: xs) (i+1) d = replaceDefault xs i d) := by
  refine ⟨fun _ _ _ => rfl,fun h => ?_⟩
  have wrong := h 3 [] 0 7
  exact Nat.zero_ne_add_one _ wrong

end Controls
end Mettapedia.Machines.Places.ConstructorPrefix
