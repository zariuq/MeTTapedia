module

public import Mettapedia.Logic.TierZero.QDag.Storage
public import Mettapedia.Logic.DerivationGraph

/-!
# Replaying the same proof graph after slot reuse

A layout places occurrence numbers on the stacks and in the banks. It
can be chosen without knowing the truth of any inference. On each record,
the numbers fetched must be exactly the source premise list, including
its order and repetitions. Physical instructions contain no source IDs.

The simulation relates a growing array to the compact store after each
prefix. The old array is only a specification. No table of past values
is required by the compact execution. Slot reuse cannot turn a reference
to an old occurrence into a reference to a new one.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Layout
open DerivationGraph

variable {S J W O : Type}

structure Row (S J W : Type) where
  args : List (Port S)
  out : Target S
  op : W
  claim : J

def next {n : Nat} [DecidableEq S] (m : Store S (Fin n)) (t : Target S) :
    Store S (Fin (n+1)) :=
  (m.map Fin.castSucc).write t (Fin.last n)

variable [DecidableEq S]

/-- The order on the input ports is the order in which the source
receives its values. Any physical stack permutation is already undone. -/
inductive Routes : {n : Nat} → Store S (Fin n) → List (Node J W O) →
    List (Row S J W) → {k : Nat} → Store S (Fin k) → Prop
  | nil {n} (m : Store S (Fin n)) : Routes m [] [] m
  | cons {n k} {m u : Store S (Fin n)} {z : Store S (Fin k)}
      {args out xs nodes rows op claim origin}
      (read : m.fetch args = some (xs,u))
      (rest : Routes (next u out) nodes rows z) :
      Routes m (⟨claim, op, xs.map Fin.val, origin⟩ :: nodes)
        (⟨args,out,op,claim⟩ :: rows) z

variable {rules : List J → J → Prop} (w : RuleWitness.{0,0} rules)

/-- Execution reads the premises only at their current locations. -/
def run (m : Store S J) : List (Row S J w.W) → Option (Store S J)
  | [] => some m
  | r :: rs => do
    let (xs,u) ← m.fetch r.args
    if w.isInstance r.op xs r.claim then run (u.write r.out r.claim) rs
    else none

def atIndex {n : Nat} (cache : Array J) (size : cache.size = n) (i : Fin n) : J :=
  cache[i.val]'(by rw [size]; exact i.isLt)

theorem lookup {n : Nat} (cache : Array J) (size : cache.size = n) (xs : List (Fin n)) :
    lookupPremises cache (xs.map Fin.val) = some (xs.map (atIndex cache size)) := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    have inside : i.val < cache.size := by rw [size]; exact i.isLt
    simp [lookupPremises, Array.getElem?_eq_getElem inside, ih, atIndex]

theorem extend {n : Nat} (m : Store S (Fin n)) (out : Target S)
    (cache : Array J) (size : cache.size = n) (a : J)
    (after : (cache.push a).size = n + 1) :
    (next m out).map (atIndex (cache.push a) after) =
      (m.map (atIndex cache size)).write out a := by
  have old : atIndex (cache.push a) after ∘ Fin.castSucc = atIndex cache size := by
    funext i
    have inside : i.val < cache.size := by rw [size]; exact i.isLt
    exact Array.getElem_push_lt inside
  have last : atIndex (cache.push a) after (Fin.last n) = a := by
    subst n
    exact Array.getElem_push_eq
  have comp : (m.map Fin.castSucc).map (atIndex (cache.push a) after) =
      m.map (atIndex cache size) := by
    simp only [Store.map, Bank.map, List.map_map, old]
    have h : Option.map (atIndex (cache.push a) after) ∘ Option.map Fin.castSucc =
        Option.map (atIndex cache size) := by
      funext i
      cases i with
      | none => rfl
      | some x => exact congrArg some (congrFun old x)
    rw [h]
  rw [next, ← Store.write_map, last, comp]

/-- Both computations fail, or both succeed and every live cell reads
the exact entry of the reference cache named by the output layout. -/
theorem simulation {n k : Nat} {m : Store S (Fin n)} {z : Store S (Fin k)}
    {nodes : List (Node J w.W O)} {rows}
    (layout : Routes m nodes rows z) (cache : Array J) (size : cache.size = n) :
    (replayFrom w cache nodes = none ∧ run w (m.map (atIndex cache size)) rows = none) ∨
    ∃ (final : Array J) (sz : final.size = k),
      replayFrom w cache nodes = some final ∧
      run w (m.map (atIndex cache size)) rows = some (z.map (atIndex final sz)) := by
  induction layout generalizing cache with
  | nil => exact .inr ⟨cache, size, rfl, rfl⟩
  | @cons n k m u z args out xs nodes rows op claim origin read _ ih =>
    have after : (cache.push claim).size = n + 1 := by simp [size]
    have premise := lookup cache size xs
    simp only [run, Store.fetch_map, read, Option.map_some, replayFrom,
      Node.replay, premise]
    by_cases valid : w.isInstance op (xs.map (atIndex cache size)) claim = true
    · have h := ih (cache.push claim) after
      rw [extend u out cache size claim after] at h
      simpa [valid] using h
    · left
      simp [valid]

/-- A symbolic layout is sufficient for preservation and reflection of
rejection. It cannot certify any application by itself. -/
theorem refusal_iff {n k : Nat} {m : Store S (Fin n)} {z : Store S (Fin k)}
    {nodes : List (Node J w.W O)} {rows}
    (layout : Routes m nodes rows z) (cache : Array J) (size : cache.size = n) :
    run w (m.map (atIndex cache size)) rows = none ↔ replayFrom w cache nodes = none := by
  rcases simulation w layout cache size with ⟨a,b⟩ | ⟨_,_,a,b⟩ <;> simp [a,b]

/-- Read the designated result while it is still live. The theorem
compares one and the same graph, including the exact root occurrence. -/
theorem root_iff {k : Nat} {z : Store S (Fin k)} {nodes : List (Node J w.W O)} {rows}
    (layout : Routes (Store.empty : Store S (Fin 0)) nodes rows z)
    {p : Port S} {i : Fin k} {rest : Store S (Fin k)}
    (root : z.read p = some (i,rest)) (j : J) :
    (∃ m u, run w Store.empty rows = some m ∧ m.read p = some (j,u)) ↔
      ∃ cache, replay w nodes = some cache ∧ cache[i.val]? = some j := by
  rcases simulation w layout #[] rfl with ⟨bad, stop⟩ | ⟨cache, size, good, ok⟩
  · change run w Store.empty rows = none at stop
    simp [replay, bad, stop]
  · change run w Store.empty rows = some (z.map (atIndex cache size)) at ok
    have inside : i.val < cache.size := by rw [size]; exact i.isLt
    simp [replay, good, ok, Store.read_map, root, Array.getElem?_eq_getElem inside,
      atIndex]

end Mettapedia.Logic.TierZero.QDag.Layout
