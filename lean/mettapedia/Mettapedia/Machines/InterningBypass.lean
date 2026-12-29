module

public import Mettapedia.Machines.StripeInvalidation
public import Mettapedia.Machines.FrozenTermReuse

/-!
# Optional tuple probes before canonical interning

A small direct table may remember any subset of the constructor results.
The permanent store assigns the first position of a complete key. A
probe may be skipped on any hint, including an inaccurate one. A hit,
in contrast, requires the entire key and the current generation.

The observation includes the returned address, all permanent entries
and failure at capacity. Allocation identity for equal keys, cache
contents, probe counts and timing are separate observations.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.InterningBypass

open StripeInvalidation
open FrozenTermReuse (Closed Older)

variable {Key Stripe Offset : Type} [Fintype Stripe]
variable {limit capacity : Nat} {xs ys : List Key} {k : Key} {i : Nat}

abbrev Cache (Stripe Offset Key : Type) := State Stripe Offset (Key × Nat)

/-- Only projected cells carry obligations. An invalid stripe may
contain arbitrary old addresses. -/
structure Sound (limit : Nat) (xs : List Key) (s : Cache Stripe Offset Key)
    [DecidableEq Key] : Prop where
  valid : Valid limit s
  exactKey : ∀ slot k i, project s slot = some (k,i) → k ∈ xs ∧ xs.idxOf k = i

variable [DecidableEq Key] {s : Cache Stripe Offset Key}

theorem initial_sound (xs : List Key) (h : 0 < limit) :
    Sound limit xs (initial : Cache Stripe Offset Key) := by
  refine ⟨initial_valid h,?_⟩
  intro slot k i hit
  rw [initial_empty] at hit
  cases hit

/-- After invalidation even the permanent address space may change. -/
theorem forgotten (ok : Sound limit xs s) (new : List Key) :
    Sound limit new (invalidate limit s) := by
  refine ⟨invalidate_valid ok.valid,?_⟩
  intro slot k i hit
  rw [invalidate_empty ok.valid] at hit
  cases hit

theorem extended (ok : Sound limit xs s) (more : List Key) :
    Sound limit (xs ++ more) s := by
  refine ⟨ok.valid,?_⟩
  intro slot k i hit
  obtain ⟨mem,atKey⟩ := ok.exactKey slot k i hit
  exact ⟨List.mem_append_left _ mem,(List.idxOf_append_of_mem mem).trans atKey⟩

def intern (capacity : Nat) (xs : List Key) (k : Key) : Option (List Key × Nat) :=
  if k ∈ xs then some (xs,xs.idxOf k)
  else if xs.length < capacity then some (xs ++ [k],xs.length)
  else none

theorem installed (ok : Sound limit xs s) (got : intern capacity xs k = some (ys,i)) :
    Sound limit ys s ∧ k ∈ ys ∧ ys.idxOf k = i := by
  unfold intern at got
  split at got
  · next present =>
    cases got
    exact ⟨ok,present,rfl⟩
  · next missing =>
    split at got
    · cases got
      exact ⟨extended ok _,List.mem_append_right _ List.mem_cons_self,
        by simp [List.idxOf_append_of_notMem missing]⟩
    · cases got

/-- Absence of a slot is a request to skip the probe and its fill. -/
def probe (s : Cache Stripe Offset Key) (k : Key) : Option (Stripe × Offset) → Option Nat
  | none => none
  | some slot =>
    match project s slot with
    | none => none
    | some (actual,j) => if actual = k then some j else none

theorem found (ok : Sound limit xs s) {slot : Option (Stripe × Offset)}
    (hit : probe s k slot = some i) : k ∈ xs ∧ xs.idxOf k = i := by
  cases slot with
  | none => cases hit
  | some q =>
    rw [probe] at hit
    cases h : project s q with
    | none => rw [h] at hit; cases hit
    | some pair =>
      obtain ⟨a,j⟩ := pair
      rw [h] at hit
      by_cases same : a = k
      · subst a
        simp only [↓reduceIte,Option.some.injEq] at hit
        exact hit ▸ ok.exactKey q k j h
      · simp [same] at hit

variable [DecidableEq Stripe] [DecidableEq Offset]

def fill (s : Cache Stripe Offset Key) (k : Key) (i : Nat) :
    Option (Stripe × Offset) → Cache Stripe Offset Key
  | none => s
  | some slot => publish s slot (k,i)

theorem fill_sound (ok : Sound limit xs s) (mem : k ∈ xs) (pos : xs.idxOf k = i)
    (slot : Option (Stripe × Offset)) :
    Sound limit xs (fill s k i slot) := by
  cases slot with
  | none => exact ok
  | some q =>
    refine ⟨publish_valid ok.valid _ _,?_⟩
    intro j y n hit
    rw [fill,publish_project ok.valid] at hit
    by_cases same : j = q
    · subst j
      rw [Function.update_self] at hit
      cases hit
      exact ⟨mem,pos⟩
    · rw [Function.update_of_ne same] at hit
      exact ok.exactKey j y n hit

def request (capacity : Nat) (xs : List Key) (s : Cache Stripe Offset Key)
    (k : Key) (slot : Option (Stripe × Offset)) :
    Option ((List Key × Nat) × Cache Stripe Offset Key) :=
  match probe s k slot with
  | some i => some ((xs,i),s)
  | none => (intern capacity xs k).map fun out => (out,fill s k out.2 slot)

theorem result (ok : Sound limit xs s) (k : Key) (slot : Option (Stripe × Offset)) :
    (request capacity xs s k slot).map Prod.fst = intern capacity xs k := by
  unfold request
  cases hit : probe s k slot with
  | some j =>
    obtain ⟨mem,pos⟩ := found ok hit
    simp [intern,mem,pos]
  | none => cases intern capacity xs k <;> rfl

theorem preserved (ok : Sound limit xs s) {slot : Option (Stripe × Offset)}
    {s' : Cache Stripe Offset Key}
    (got : request capacity xs s k slot = some ((ys,i),s')) :
    Sound limit ys s' := by
  unfold request at got
  cases hit : probe s k slot with
  | some j => rw [hit] at got; cases got; exact ok
  | none =>
    rw [hit] at got
    cases read : intern capacity xs k with
    | none => rw [read] at got; cases got
    | some pair =>
      obtain ⟨zs,j⟩ := pair
      rw [read] at got
      cases got
      obtain ⟨current,mem,pos⟩ := installed ok read
      exact fill_sound current mem pos slot


/-- Later tuple requests may depend on all returned identifiers. A reset
is an explicit switch of the authority supplying those identifiers. -/
inductive Program (Key Answer : Type)
  | done (value : Answer)
  | use (key : Key) (next : Nat → Program Key Answer)
  | reset (store : List Key) (next : Program Key Answer)

variable {Answer : Type}

def direct (capacity : Nat) (xs : List Key) : Program Key Answer → Option (List Key × Answer)
  | .done a => some (xs,a)
  | .reset base next => direct capacity base next
  | .use key next =>
    match intern capacity xs key with
    | none => none
    | some (store,n) => direct capacity store (next n)

abbrev Hint (Stripe Offset Key : Type) :=
  List Key → Cache Stripe Offset Key → Key → Option (Stripe × Offset)

def run (limit capacity : Nat) (choose : Hint Stripe Offset Key) (xs : List Key)
    (s : Cache Stripe Offset Key) : Program Key Answer → Option (List Key × Answer)
  | .done a => some (xs,a)
  | .reset base next => run limit capacity choose base (invalidate limit s) next
  | .use key next =>
    match request capacity xs s key (choose xs s key) with
    | none => none
    | some ((store,n),new) => run limit capacity choose store new (next n)

/-- A bypass may miss a real cache hit. Even then the returned address
is canonical. The proof covers all continuations and each generation
rollover, including a failed allocation in an adaptive computation. -/
theorem transparent (ok : Sound limit xs s) (choose : Hint Stripe Offset Key)
    (capacity : Nat) (program : Program Key Answer) :
    run limit capacity choose xs s program = direct capacity xs program := by
  induction program generalizing xs s with
  | done => rfl
  | reset base _ ih => exact ih (forgotten ok base)
  | use key next ih =>
    rw [direct,run,← result ok key (choose xs s key)]
    cases got : request capacity xs s key (choose xs s key) with
    | none => rfl
    | some entry =>
      obtain ⟨⟨ys,j⟩,s'⟩ := entry
      exact ih j (preserved ok got)

theorem independent {Left Right : Type} [Fintype Left] [DecidableEq Left] [DecidableEq Right]
    {other : Cache Left Right Key} {epoch : Nat}
    (a : Sound limit xs s) (b : Sound epoch xs other)
    (first : Hint Stripe Offset Key) (second : Hint Left Right Key)
    (capacity : Nat) (program : Program Key Answer) :
    run limit capacity first xs s program = run epoch capacity second xs other program :=
  (transparent a _ _ program).trans (transparent b _ _ program).symm

section
omit [DecidableEq Stripe] [DecidableEq Offset]

variable {children : Key → List Nat} {child : Nat}

omit [DecidableEq Key] in
/-- A newly issued identifier rules out an exact key in a previous
closed store. This is a statement about one particular snapshot. -/
theorem cold (closed : Closed children xs) (new : xs.length ≤ child)
    (used : child ∈ children k) : k ∉ xs := by
  intro mem
  obtain ⟨j,hit⟩ := List.getElem?_of_mem mem
  exact (Nat.not_lt.mpr new) (closed j k hit child used)

theorem miss (ok : Sound limit xs s) (closed : Closed children xs)
    (new : xs.length ≤ child) (used : child ∈ children k) (slot : Option (Stripe × Offset)) :
    probe s k slot = none := by
  cases h : probe s k slot with
  | none => rfl
  | some _ => exact (cold closed new used (found ok h).1).elim

omit [DecidableEq Key] in
/-- Acyclic, issuance-ordered allocation gives this condition at
every cut. Arbitrary cycles require a closed cut. -/
theorem cut {store : List Key} (ordered : Older children store) (n : Nat)
    (new : n ≤ child) (used : child ∈ children k) : k ∉ store.take n :=
  cold (ordered.initial n).closed ((List.length_take_le _ _).trans new) used

end


section Controls

abbrev Cell := Cache Bool Bool (List Nat)
abbrev oneSlot : Option (Bool × Bool) := some (false,true)
abbrev empty : Cell := initial

def reuse : Program (List Nat) (Nat × Nat) :=
  .use [0] fun new => .use [new] fun first => .use [new] fun second => .done (first,second)

def prefer : Hint Bool Bool (List Nat) := fun _ _ _ => oneSlot
def avoid : Hint Bool Bool (List Nat) := fun _ _ _ => none

/-- Child 1 was absent when the walk began. Its parent can be hit by
the end of the same walk, even with a one-slot directory. -/
theorem later_hit :
    probe empty [1] oneSlot = none ∧
    probe (fill (fill empty [0] 1 oneSlot) [1] 2 oneSlot) [1] oneSlot = some 2 ∧
    run 1 3 prefer [[]] empty reuse = some ([[],[0],[1]],(2,2)) ∧
    run 1 3 avoid [[]] empty reuse = some ([[],[0],[1]],(2,2)) := by
  refine ⟨?_,?_,?_,?_⟩
  · rw [oneSlot,probe,initial_empty]
  · rw [oneSlot,fill,fill,empty,probe,publish_project (limit := 1)
      (publish_valid (initial_valid (by decide)) _ _),Function.update_self]
    simp
  all_goals rw [transparent (initial_sound _ (by decide : 0 < 1))]; decide

/-- The different parent at the same slot cannot be substituted for an
allocation, even at capacity. -/
theorem collision :
    run 1 2 prefer [[]] empty reuse = none ∧
    run 1 2 avoid [[]] empty reuse = none := by
  constructor <;> rw [transparent (initial_sound _ (by decide : 0 < 1))] <;> decide

def relocated : Program (List Nat) (Nat × Nat) :=
  .use [0] fun old => .reset [[],[0,0]] (.use [0] fun new => .done (old,new))

theorem relocation :
    run 1 3 prefer [[]] empty relocated = some ([[],[0,0],[0]],(1,2)) := by
  rw [transparent (initial_sound _ (by decide : 0 < 1))]
  decide

/-- A cyclic component may be closed as a whole even though one of
its initial segments mentions a child beyond the cut. -/
theorem partial_cycle :
    Closed id ([[1],[0]] : List (List Nat)) ∧ ¬ Closed id ([[1]] : List (List Nat)) ∧
    ([1] : List Nat) ∈ [[1]] ∧ (1 : Nat) ∈ id [1] := by
  refine ⟨?_,fun h => (Nat.lt_irrefl 1) (h 0 [1] rfl 1 (by decide)),by decide,by decide⟩
  intro i item hit child used
  rcases List.mem_cons.mp (List.mem_of_getElem? hit) with rfl | rest
  · have eq : child = 1 := List.mem_singleton.mp used
    subst child; decide
  · obtain rfl := List.mem_singleton.mp rest
    have eq : child = 0 := List.mem_singleton.mp used
    subst child; decide

end Controls

end Mettapedia.Machines.InterningBypass
