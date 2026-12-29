module

public import Mettapedia.GSLT.Parsing.GrammarSearch

/-!
# A private scan of delimited grammar categories

Work over a token alphabet after the preceding clauses have been
excluded. A word has a single reading. A right delimiter has no reading
as a child. Without either fact the token is opaque and private inspection
stops. The ordinary sequence offers a shorter prefix on retry at every
child. The enclosing production tests the delimiter and commits.

A scanner records words and arities in postorder. It can decline without
publishing names. Only a completed scan assembles groups. The proof
relates every successful scan to the entire ordered answer list, with
the same suffix, and establishes the required stack discipline.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DelimitedGrammarScan

open Mettapedia.GSLT.Parsing.CanonicalGrammar (inOrder)

variable {α : Type}

inductive Token (α : Type) where
  | left
  | right
  | word (x : α)
  | opaqueToken
  deriving DecidableEq

inductive Value (α : Type) where
  | atom (x : α)
  | group (items : List (Value α))

abbrev Result (α : Type) := Value α × List (Token α)
abbrev Row (α : Type) := List (Value α) × List (Token α)

def close : Row α → Option (Result α)
  | (items, .right :: tail) => some (.group items, tail)
  | _ => none

def extend (x : Value α) (row : Row α) : Row α := (x :: row.1, row.2)

/-- The last clause of a sequence offers the original input. The first
clause tries one child and then all continuations of that child. -/
def choices (children : List (Token α) → Option (List (Result α)))
    (more : List (Token α) → Option (List (Row α))) (xs : List (Token α)) : Option (List (Row α)) :=
  match xs with
  | .right :: _ => some [([], xs)]
  | _ => do
    let current ← children xs
    let longer ← inOrder (fun child => (more child.2).map (List.map (extend child.1))) current
    return longer ++ [([], xs)]

mutual
  def search : Nat → List (Token α) → Option (List (Result α))
    | 0, _ => none
    | _ + 1, [] | _ + 1, .right :: _ => some []
    | _ + 1, .opaqueToken :: _ => none
    | _ + 1, .word x :: xs => some [(.atom x, xs)]
    | n + 1, .left :: xs => (series n xs).map fun rows => (rows.filterMap close).take 1

  def series : Nat → List (Token α) → Option (List (Row α))
    | 0, _ => none
    | n + 1, xs => choices (search n) (series n) xs
end

inductive Op (α : Type) where
  | emit (x : α)
  | reduce (count : Nat)
  deriving DecidableEq

abbrev Program (α : Type) := List (Op α)
abbrev Span (α : Type) := Program α × Nat × List (Token α)

mutual
  def scan : Nat → List (Token α) → Option (Program α × List (Token α))
    | _ + 1, .word x :: rest => some ([.emit x], rest)
    | n + 1, .left :: xs => do
      let (code, size, rest) ← scanSeries n xs
      return (code ++ [.reduce size], rest)
    | _, _ => none

  def scanSeries : Nat → List (Token α) → Option (Span α)
    | 0, _ => none
    | _ + 1, .right :: rest => some ([], 0, rest)
    | n + 1, xs => do
      let (first, tail) ← scan n xs
      let (later, size, rest) ← scanSeries n tail
      return (first ++ later, size + 1, rest)
end

def assemble : Program α → List (Value α) → Option (List (Value α))
  | [], stack => some stack
  | .emit x :: code, stack => assemble code (.atom x :: stack)
  | .reduce n :: code, stack =>
    if n ≤ stack.length then
      assemble code (.group (stack.take n).reverse :: stack.drop n)
    else none

theorem append_code (a b : Program α) (stack : List (Value α)) :
    assemble (a ++ b) stack = (assemble a stack).bind (assemble b) := by
  induction a generalizing stack with
  | nil => rfl
  | cons op a ih =>
    cases op with
    | emit x => exact ih _
    | reduce n =>
      simp only [List.cons_append, assemble]
      split
      · exact ih _
      · rfl

theorem reduce_children (children stack : List (Value α)) :
    assemble [.reduce children.length] (children.reverse ++ stack) =
      some (.group children :: stack) := by
  have enough : children.length ≤ (children.reverse ++ stack).length := by simp
  rw [assemble, ite_eq_left enough, ← List.length_reverse (as := children)]
  simp [assemble]

def One (α : Type) (n : Nat) : Prop :=
  ∀ {xs : List (Token α)} {code tail}, scan n xs = some (code, tail) →
    ∃ value, search n xs = some [(value, tail)] ∧
      ∀ stack, assemble code stack = some (value :: stack)

def Many (α : Type) (n : Nat) : Prop :=
  ∀ {xs : List (Token α)} {code count tail}, scanSeries n xs = some (code, count, tail) →
    ∃ items later, series n xs = some ((items, .right :: tail) :: later) ∧
      items.length = count ∧ ∀ stack, assemble code stack = some (items.reverse ++ stack)

theorem one_step {n : Nat} (many : Many α n) : One α (n + 1) := by
  intro xs code tail found
  cases xs with
  | nil => simp [scan] at found
  | cons head xs =>
    cases head with
    | right | opaqueToken => simp [scan] at found
    | word x =>
      simp [scan] at found
      obtain ⟨rfl, rfl⟩ := found
      exact ⟨.atom x, by rw [search], fun _ => rfl⟩
    | left =>
      cases h : scanSeries n xs with
      | none => simp [scan, h] at found
      | some span =>
        obtain ⟨first, size, rest⟩ := span
        simp [scan, h] at found
        obtain ⟨rfl, rfl⟩ := found
        obtain ⟨children, other, rows, length, machine⟩ := many h
        refine ⟨.group children, ?_, ?_⟩
        · rw [search, rows]
          simp [close]
        · intro stack
          rw [append_code, machine, ← length]
          exact reduce_children children stack

private theorem next_siblings {n : Nat} (one : One α n) (many : Many α n)
    {xs : List (Token α)} {code count tail}
    (all : choices (search n) (series n) xs = do
      let children ← search n xs
      let longer ← inOrder (fun child => (series n child.2).map (List.map (extend child.1))) children
      return longer ++ [([], xs)])
    (scanHere : scanSeries (n + 1) xs = (do
      let (first, rest) ← scan n xs
      let (later, size, after) ← scanSeries n rest
      return (first ++ later, size + 1, after)))
    (found : scanSeries (n + 1) xs = some (code, count, tail)) :
    ∃ items later, series (n + 1) xs = some ((items, .right :: tail) :: later) ∧
      items.length = count ∧ ∀ stack, assemble code stack = some (items.reverse ++ stack) := by
  rw [scanHere] at found
  cases front : scan n xs with
  | none => simp [front] at found
  | some pair =>
    obtain ⟨first, rest⟩ := pair
    cases back : scanSeries n rest with
    | none => simp [front, back] at found
    | some span =>
      obtain ⟨later, size, after⟩ := span
      simp [front, back] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      obtain ⟨value, read, first_ok⟩ := one front
      obtain ⟨items, retry, reads, length, later_ok⟩ := many back
      refine ⟨value :: items, retry.map (extend value) ++ [([],xs)], ?_, ?_, ?_⟩
      · rw [series, all, read]
        simp [inOrder, reads, extend]
      · simp [length]
      · intro stack
        simp [append_code, first_ok, later_ok, List.reverse_cons]

theorem many_step {n : Nat} (one : One α n) (many : Many α n) : Many α (n + 1) := by
  intro xs code count tail found
  cases xs with
  | nil => exact next_siblings one many rfl rfl found
  | cons head xs =>
    cases head with
    | right =>
      simp [scanSeries] at found
      obtain ⟨rfl, rfl, rfl⟩ := found
      exact ⟨[], [], by rw [series]; rfl, rfl, fun _ => rfl⟩
    | word | left | opaqueToken => exact next_siblings one many rfl rfl found

theorem correct (n : Nat) : One α n ∧ Many α n := by
  induction n with
  | zero =>
    constructor
    · intro xs a b h
      cases xs <;> simp [scan] at h
    · intro xs a b c h
      simp [scanSeries] at h
  | succ n ih => exact ⟨one_step ih.2, many_step ih.1 ih.2⟩

/-- Only a fully assembled category can replace ordered search. The
destination still receives all answers, in order, and the same tail. -/
def compiled (n : Nat) (xs : List (Token α)) : Option (List (Result α)) :=
  match scan n xs with
  | none => search n xs
  | some (code, tail) => (assemble code []).map (List.map fun t => (t, tail))

theorem compiled_eq (n : Nat) (xs : List (Token α)) : compiled n xs = search n xs := by
  unfold compiled
  cases h : scan n xs with
  | none => rfl
  | some pair =>
    obtain ⟨code, tail⟩ := pair
    obtain ⟨v, one, ready⟩ := (correct n).1 h
    simp [one, ready]

theorem nested_with_suffix :
    scan 12 [.left, .word 2, .left, .word 1, .word 2, .right, .right, .word 5] =
      some ([.emit 2, .emit 1, .emit 2, .reduce 2, .reduce 2], [.word 5]) := by decide

/-- Taking only one answer from the sequence itself loses two
solutions. Commitment belongs to the enclosing production. -/
theorem shorter_answers :
    (series 8 [.word 2, .word 3, .right]).map (List.map fun row => row.2.length) =
      some [1,2,3] := by decide

theorem unknown_after_word :
    scan 8 [.left, .word 2, .opaqueToken, .right] = none := by decide

theorem unfinished :
    scan 8 [.left, .word 2, .left, .right] = none := by decide

theorem missing_child :
    assemble [.emit 1, .reduce 2] [] = none := by rfl

end Mettapedia.Machines.DelimitedGrammarScan
