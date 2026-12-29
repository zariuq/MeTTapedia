module

public import Mettapedia.Machines.CommittedGrammarScan

/-!
# Reading a word without a temporary list of its codes

A committed scan supplies a maximal word and the original remaining input.
The only local uses of the word are a nonempty test, a branch selected by
the first code and a left fold. The compiled reader can feed the fold as
it advances. The fold is pure. An effect such as interning the spelling
is confined to the final action, which also receives the exact suffix.

The exceptional branch is arbitrary. It is never executed as a probe.
Unsupported input or exhaustion of the local allowance re-enters the
entire reader on its original arguments.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.GrammarWordFusion

open CommittedGrammarScan MaximalPrefix

variable {α Acc Out : Type}

structure Reader (α Acc Out : Type) where
  guards : List (α → Bool)
  initial : Acc
  step : Acc → α → Acc
  nonempty : Bool
  special : α → Bool
  reject : Out
  other : List α → List α → Out
  finish : Acc → List α → Out

def emit (r : Reader α Acc Out) (word rest : List α) : Out :=
  if r.nonempty && word.isEmpty then r.reject
  else if word.head?.any r.special then r.other word rest
  else r.finish (word.foldl r.step r.initial) rest

def source (r : Reader α Acc Out) (xs : List α) : Out :=
  let accept := accepts r.guards
  emit r (xs.takeWhile accept) (xs.dropWhile accept)

theorem read_source (r : Reader α Acc Out) {xs word rest : List α}
    (read : Reads (accepts r.guards) xs word rest) : source r xs = emit r word rest := by
  obtain ⟨first, last⟩ := read_exact read
  rw [first, last]
  rfl

/-- After accepting the first code, keep only the accumulator and a
position. Reaching the bound exactly still allows a separator. -/
def foldSpan (table : α → Option Bool) (step : Acc → α → Acc) :
    Nat → Acc → List α → Option (Acc × List α)
  | _, acc, [] => some (acc, [])
  | left, acc, x :: xs =>
    match table x with
    | none => none
    | some false => some (acc, x :: xs)
    | some true =>
      match left with
      | 0 => none
      | n + 1 => foldSpan table step n (step acc x) xs

variable {tests : List (α → Bool)} {table : α → Option Bool}

theorem foldSpan_exact (agree : Agrees tests table) (step : Acc → α → Acc)
    {left : Nat} {acc final : Acc} {xs rest : List α}
    (found : foldSpan table step left acc xs = some (final, rest)) :
    final = (xs.takeWhile (accepts tests)).foldl step acc ∧
    rest = xs.dropWhile (accepts tests) ∧ (xs.takeWhile (accepts tests)).length ≤ left := by
  induction xs generalizing left acc with
  | nil =>
    simp [foldSpan] at found
    simp [← found.1, found.2]
  | cons x xs ih =>
    cases seen : table x with
    | none => cases left <;> simp [foldSpan, seen] at found
    | some b =>
      have hit := agree x b seen
      cases b with
      | false =>
        cases left <;> simp [foldSpan, seen] at found <;>
          simp [List.takeWhile, List.dropWhile, hit, ← found.1, found.2]
      | true =>
        cases left with
        | zero => simp [foldSpan, seen] at found
        | succ n =>
          have next := ih (left := n) (acc := step acc x) (by simpa [foldSpan, seen] using found)
          simpa [List.takeWhile, List.dropWhile, hit] using next

def tryRead (r : Reader α Acc Out) (table : α → Option Bool) (limit : Nat) :
    List α → Option Out
  | [] => some (if r.nonempty then r.reject else r.finish r.initial [])
  | x :: xs =>
    match table x with
    | none => none
    | some false => some (if r.nonempty then r.reject else r.finish r.initial (x :: xs))
    | some true =>
      if r.special x then none
      else match limit with
      | 0 => none
      | n + 1 =>
        (foldSpan table r.step n (r.step r.initial x) xs).map fun pair =>
          r.finish pair.1 pair.2

theorem tryRead_exact {r : Reader α Acc Out} (agree : Agrees r.guards table)
    {limit : Nat} {xs : List α} {out : Out}
    (found : tryRead r table limit xs = some out) :
    source r xs = out := by
  cases xs with
  | nil => simpa [source, emit, tryRead] using found
  | cons x xs =>
    cases h : table x with
    | none => simp [tryRead, h] at found
    | some b =>
      have hit := agree x b h
      cases b with
      | false => simpa [source, emit, tryRead, h, List.takeWhile, List.dropWhile, hit] using found
      | true =>
        cases guard : r.special x with
        | true => simp [tryRead, h, guard] at found
        | false =>
          cases limit with
          | zero => simp [tryRead, h, guard] at found
          | succ n =>
            simp only [tryRead, h, guard, Bool.false_eq_true, ite_false, Option.map_eq_some_iff] at found
            obtain ⟨⟨final, rest⟩, got, rfl⟩ := found
            obtain ⟨result, tail, _⟩ := foldSpan_exact agree r.step got
            simp [source, emit, List.takeWhile, List.dropWhile, hit, guard, result, tail]

def run (r : Reader α Acc Out) (table : α → Option Bool) (limit : Nat) (xs : List α) :=
  match tryRead r table limit xs with
  | none => source r xs
  | some out => out

theorem fusion {r : Reader α Acc Out} (agree : Agrees r.guards table) (limit : Nat) (xs : List α) :
    run r table limit xs = source r xs := by
  unfold run
  cases h : tryRead r table limit xs with
  | none => rfl
  | some out => exact (tryRead_exact agree h).symm

/-- Ordered equality tests on a fresh name keep the first matching arm. -/
def rename [DecidableEq α] (x : α) : List (α × α) → α
  | [] => x
  | (key, value) :: later => if x = key then value else rename x later

theorem rename_exact [DecidableEq α] (x : α) (rows : List (α × α)) :
    rename x rows = ((rows.find? fun row => x == row.1).map Prod.snd).getD x := by
  induction rows with
  | nil => rfl
  | cons pair rows ih =>
    obtain ⟨key, value⟩ := pair
    by_cases same : x = key
    · simp [rename, List.find?, same]
    · have diff : (x == key) = false := by simpa using same
      simp [rename, List.find?, same, diff, ih]

def digits : Reader Nat Nat (Option (Nat × List Nat)) where
  guards := [(· < 10)]
  initial := 0
  step n d := n * 10 + d
  nonempty := true
  special x := x == 9
  reject := none
  other word rest := some (word.length, rest)
  finish n rest := some (n, rest)

theorem from_one_pass :
    tryRead digits (restrict digits.guards (· < 128)) 3 [2,3,7,44,9] = some (some (237,[44,9])) := by
  decide

theorem special_keeps_its_action :
    tryRead digits (restrict digits.guards (· < 128)) 3 [9,1,44] = none ∧
    source digits [9,1,44] = some (2,[44]) ∧ (9 * 10 + 1 : Nat) ≠ 2 := by decide

theorem unsupported_interior :
    tryRead digits (restrict digits.guards (· < 128)) 3 [2,3,955] = none ∧
    run digits (restrict digits.guards (· < 128)) 3 [2,3,955] = some (23,[955]) := by decide

theorem repeated_key : rename 2 [(2,5),(2,7)] = 5 ∧ rename 2 [(2,7),(2,5)] = 7 := by decide

end Mettapedia.Machines.GrammarWordFusion
