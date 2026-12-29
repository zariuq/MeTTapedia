module

public import Mettapedia.Machines.ParameterizedBodyEntry
public import Mettapedia.Machines.ConstraintPropagation.OrderedAnswers

/-!
# Counting the matches of a lexically scoped producer

The ordinary observer enters the producer with its named parameters,
keeps every occurrence, then reads the size of the resolved collection.
The streaming observer has positional slots. It opens the producer in
that frame, visits the rows once and adds the multiplicity of each
visible row's results. The match can itself have conditional answers.

Queries and rows have arbitrary types. In particular this requires
neither first-order syntax nor an equality relation on values.
A consumer that inspects the actual payloads cannot use this law.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.LexicalMatchCount

open Classical ParameterizedBodyEntry ConstraintPropagation.OrderedAnswers

noncomputable section

variable {W Row Answer Query : Type*} {Name Value : Type} [DecidableEq Name]

def tally (w : W) (rows : Rows W Answer) (start : Nat) : Nat :=
  rows.foldl (fun n item => if w ∈ item.2 then n + 1 else n) start

theorem tally_exact (w : W) (rows : Rows W Answer) (start : Nat) :
    tally w rows start = start + (resolve w rows).length := by
  induction rows generalizing start with
  | nil => simp [tally]
  | cons row rest ih =>
    rw [resolve_cons]
    unfold tally at ih ⊢
    rw [List.foldl_cons, ih]
    by_cases ok : w ∈ row.2 <;> simp [ok]
    omega

def scan (w : W) (produce : Row → Rows W Answer) (rows : Rows W Row) (start : Nat) :=
  rows.foldl (fun n row => if w ∈ row.2 then tally w (produce row.1) n else n) start

theorem scan_exact (w : W) (produce : Row → Rows W Answer) (rows : Rows W Row) (start : Nat) :
    scan w produce rows start = start + (resolve w (follow rows produce)).length := by
  rw [resolve_follow]
  induction rows generalizing start with
  | nil => simp [scan]
  | cons row rest ih =>
    rw [resolve_cons]
    unfold scan at ih ⊢
    rw [List.foldl_cons, ih]
    by_cases ok : w ∈ row.2 <;> simp [ok, tally_exact, Nat.add_assoc]

/-- The caller may supply a separate substitution. Apply it in the
same order in which the ordinary evaluator supplies the producer to
its lexical frame. Every scope-sensitive part belongs to the query,
including the choice of space and the result template. -/
theorem lexical_count (w : W) (names : List Name) (values : List Value) (locals : Nat)
    (aligned : names.length = values.length)
    (openQuery : Environment Name Value → Query)
    (rows : Query → Rows W Row) (emit : Query → Row → Rows W Answer) :
    let q := openQuery (target names values locals)
    let original := openQuery (source names values)
    scan w (emit q) (rows q) 0 =
      (resolve w (follow (rows original) (emit original))).length := by
  dsimp only
  rw [environments_refine names values locals aligned, scan_exact, Nat.zero_add]

def hits (key : Option Nat) (x : Nat) : Rows Bool Nat :=
  if key = none ∨ key = some x then [(x, Set.univ)] else []

/-- A missing local must stay a query variable. A local bound to
one value must restrict the scan, including duplicate occurrences. -/
theorem binding_matters :
    let rows : Rows Bool Nat := [(2,Set.univ),(3,Set.univ),(2,{true})]
    let key := (target ["n"] [2] 4) "n"
    scan true (hits key) rows 0 = 2 ∧ scan false (hits key) rows 0 = 1 ∧
    scan true (hits none) rows 0 = 3 ∧ scan true (hits (some 4)) rows 0 = 0 := by
  simp [target, locate, slots, scan, hits, tally]

theorem size_is_not_the_payload :
    let a : Rows Bool Nat := [(2,Set.univ)]
    let b : Rows Bool Nat := [(3,Set.univ)]
    tally true a 0 = tally true b 0 ∧ resolve true a ≠ resolve true b := by
  simp [tally, resolve]

end

end Mettapedia.Machines.LexicalMatchCount
