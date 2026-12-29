module

public import Mettapedia.GSLT.Compilation.EvaluationLocalWordPayload
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.SetStoreClosure

/-!
# What a program text says, when its rules only read, check and make

A program for the transform step is a text: rules `(transform name (read ...) (check ...) (make ...))` beside plain atoms. Its
rules take nothing away, so on a set of atoms they have a least closed store (`store`): the store a run approaches, in any
fair order of the firings.

* A rule fires under one value for each of its variables, when the atoms it reads are there and its checks hold
  (`store_fires`).
* Nothing else is there: a property of the first atoms that every rule keeps holds of every atom of the store
  (`store_within`).

A text with a rule of any other kind is refused (`program`).
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ProgramText

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open Mettapedia.GSLT.OpenEnded
open EvaluationLocalWords.Frames (substitute)
open EvaluationLocalWords.Publication (form)

/-! ## Rules -/

/-- **A rule**: the atoms it reads, its checks, and the atoms it makes. -/
structure Rule where
  /-- What it reads. -/
  reads : List Atom
  /-- What it checks. -/
  checks : List Atom
  /-- What it makes. -/
  makes : List Atom
  deriving DecidableEq

/-- Adds one part of a rule, when it is a read, a check or a make. -/
def Rule.part : Atom → Rule → Option Rule
  | .expression (.symbol "read" :: atoms), r => some { r with reads := atoms ++ r.reads }
  | .expression (.symbol "check" :: atoms), r => some { r with checks := atoms ++ r.checks }
  | .expression (.symbol "make" :: atoms), r => some { r with makes := atoms ++ r.makes }
  | _, _ => none

/-- What an atom of a text states. -/
inductive Item where
  /-- A rule. -/
  | rule (r : Rule)
  /-- An atom of the store. -/
  | fact (a : Atom)
  /-- How to run the program: on a set of atoms, every rule at each step. -/
  | setting

/-- The item an atom of a text states, if it is of these kinds. -/
def item : Atom → Option Item
  | .expression (.symbol "transform" :: .symbol _ :: parts) =>
      (parts.foldrM (fun part r => Rule.part part r) ⟨[], [], []⟩).map .rule
  | .expression [.symbol "space", .symbol "set"] => some .setting
  | .expression [.symbol "step", .symbol "every"] => some .setting
  | .expression (.symbol head :: fields) =>
      if head ∈ ["transform", "space", "step", "halt", "budget", "tcalc", "await", "whenever"] then none else some (.fact (.expression (.symbol head :: fields)))
  | _ => none

/-- **A program**: its rules and its atoms. -/
structure Program where
  /-- The rules. -/
  rules : List Rule
  /-- The atoms it starts with. -/
  facts : List Atom
  deriving DecidableEq

/-- **The program the atoms of a text state.** -/
def program (atoms : List Atom) : Option Program := do
  let items ← atoms.mapM item
  return ⟨items.filterMap fun | .rule r => some r | _ => none, items.filterMap fun | .fact a => some a | _ => none⟩

/-! ## Its store -/

/-- **A check holds** of two atoms that differ, or of two numbers in order. -/
inductive Holds : Atom → Prop
  /-- Two different atoms. -/
  | apart {x y : Atom} : x ≠ y → Holds (form "/=" [x, y])
  /-- A number below another. -/
  | below {m n : Int} : m < n → Holds (form "<" [.grounded (.int m), .grounded (.int n)])

/-- A firing: a rule of the program, under one value for each variable, whose checks hold. -/
structure Firing (rules : List Rule) where
  /-- The rule. -/
  rule : Rule
  /-- It is one of the program's. -/
  inProgram : rule ∈ rules
  /-- The values of its variables. -/
  value : String → Atom
  /-- Its checks hold. -/
  checked : ∀ check ∈ rule.checks, Holds (substitute value check)

/-- What a firing reads and makes. -/
def consequence {rules : List Rule} (f : Firing rules) : SetStoreClosure.Instance Atom :=
  ⟨(f.rule.reads.map (substitute f.value)).toFinset, (f.rule.makes.map (substitute f.value)).toFinset⟩

/-- **The store of a program** from some atoms: the least one its rules keep. -/
def store (rules : List Rule) (start : Finset Atom) : Set Atom :=
  SetStoreClosure.closure (consequence (rules := rules)) start

variable {rules : List Rule} {start : Finset Atom}

/-- It holds the atoms it started with. -/
theorem store_start {a : Atom} (member : a ∈ start) : a ∈ store rules start :=
  SetStoreClosure.seed_subset_closure _ _ member

/-- **A rule fires** when what it reads is there and its checks hold. -/
theorem store_fires {r : Rule} (inProgram : r ∈ rules) (value : String → Atom)
    (checked : ∀ check ∈ r.checks, Holds (substitute value check))
    (reads : ∀ a ∈ r.reads, substitute value a ∈ store rules start) :
    ∀ a ∈ r.makes, substitute value a ∈ store rules start := by
  intro a member
  refine SetStoreClosure.closure_closed (consequence (rules := rules)) start ⟨r, inProgram, value, checked⟩ ⟨?_, ?_⟩
  · intro x inside
    simp only [consequence, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq] at inside
    obtain ⟨y, read, rfl⟩ := inside
    exact reads y read
  · simp only [consequence, List.mem_toFinset, List.mem_map]
    exact ⟨a, member, rfl⟩

/-- **Nothing else is there**: what holds of the first atoms and is kept by every rule holds of every atom. -/
theorem store_within {Kept : Atom → Prop} (first : ∀ a ∈ start, Kept a)
    (keeps : ∀ r ∈ rules, ∀ value : String → Atom, (∀ check ∈ r.checks, Holds (substitute value check)) →
      (∀ a ∈ r.reads, Kept (substitute value a)) → ∀ a ∈ r.makes, Kept (substitute value a)) :
    ∀ a ∈ store rules start, Kept a := by
  intro a member
  refine (ChaoticIteration.isLeast_target (fun f : Firing rules => SetStoreClosure.action (consequence f))
    (start : Set Atom)).2 ⟨fun x inside => first x inside, ?_⟩ member
  rintro f x ⟨reads, made⟩
  simp only [consequence, List.mem_toFinset, List.mem_map] at made
  obtain ⟨y, inside, rfl⟩ := made
  refine keeps f.rule f.inProgram f.value f.checked (fun z read => reads ?_) y inside
  simp only [consequence, List.coe_toFinset, List.mem_map, Set.mem_ofPred_eq]
  exact ⟨z, read, rfl⟩

end Mettapedia.GSLT.Compilation.ProgramText
