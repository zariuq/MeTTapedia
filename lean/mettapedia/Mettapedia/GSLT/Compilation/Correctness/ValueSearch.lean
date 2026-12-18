module

public import Mettapedia.GSLT.Compilation.Correctness.FilteredJudgments
public import Mettapedia.GSLT.Compilation.Correctness.IncomingNames

/-!
# Judgment search from a language of values

A semantic value may have several syntactic representatives. It suffices
to read ranked terms onto the values. The search needs no encoding
function from values back to syntax, and the proof checker need never
consult a search direction. A finite table mentions only the names used
in a particular inference. A formal's argument count and the depth of
its proposed term are recorded separately.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ValueSearch

open _root_.CategoryTheory
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments (Declaration Inference)
open Mettapedia.GSLT.LanguageDef.ModuleSource.Judgments.Meaning (Model)
open InferenceSearch (Propose Tests Goal)
open ScopedValues (Heads Generated value)
open IncomingNames (abstractOver bodyAt body_iff close_iff)
open FiniteAssignments (Table Finitary read)
open Mettapedia.OSLF.MeTTaIL.PatternEnumeration (initial covered)
open scoped Mettapedia.OSLF.MeTTaIL.PatternEnumeration

variable {V : Type}

/-- The depth is the number of available object variables. The reading
may reject an ill-sorted proposal or identify many spellings. -/
structure Reading (V : Type) where
  ops : Heads
  interpret : Nat → Pattern → Option V

variable (R : Reading V)

def Covers : Prop :=
  ∀ v, ∃ d t, Generated R.ops d t ∧ R.interpret d t = some v

abbrev Code := Nat × Nat

/-- Only closed proposals are enumerated. The first coordinate is the
number of incoming names, the second the rank of the closure. -/
def decode (c : Code) :=
  (bodyAt c.1 (value R.ops 0 c.2)).bind (R.interpret c.1)

/-- Enumerating closed syntax loses no interpretation at any depth. -/
theorem decode_iff (d : Nat) (v : V) :
    (∃ k, decode R (d,k) = some v) ↔
      ∃ t, Generated R.ops d t ∧ R.interpret d t = some v := by
  constructor
  · rintro ⟨k,h⟩
    obtain ⟨t,shape,reads⟩ := Option.bind_eq_some_iff.mp h
    have hgen := ScopedValues.sound R.ops 0 k
    have e : value R.ops 0 k = abstractOver d t := (body_iff ..).mp shape
    rw [e,close_iff,Nat.zero_add] at hgen
    exact ⟨t,hgen,reads⟩
  · rintro ⟨t,hgen,reads⟩
    have h : Generated R.ops 0 (abstractOver d t) := by
      rw [close_iff,Nat.zero_add]
      exact hgen
    obtain ⟨k,eq⟩ := ScopedValues.complete R.ops h
    exact ⟨k,Option.bind_eq_some_iff.mpr ⟨t,(body_iff ..).mpr eq,reads⟩⟩

theorem represents (onto : Covers R) (v : V) : ∃ c, decode R c = some v := by
  obtain ⟨d,seen⟩ := onto v
  obtain ⟨k,h⟩ := (decode_iff R d v).mpr seen
  exact ⟨(d,k),h⟩

def entry (w : Option (Nat × Code)) : Option (Nat × V) :=
  w.bind fun (arity,c) => (decode R c).map (arity, ·)

def table (codes : Table Code) : Table V :=
  codes.map fun (name,w) => (name, entry R w)

theorem table_covers (onto : Covers R) (xs : Table V) : ∃ ys, table R ys = xs := by
  induction xs with
  | nil => exact ⟨[],rfl⟩
  | cons pair xs ih =>
    obtain ⟨ys,rfl⟩ := ih
    rcases pair with ⟨name,_|⟨arity,v⟩⟩
    · exact ⟨(name,none) :: ys,rfl⟩
    · obtain ⟨c,h⟩ := represents R onto v
      exact ⟨(name,some (arity,c)) :: ys,by simp [table,entry,h]⟩

variable {M : Model} (ds : List Declaration) (rules : List Inference)

def proposals (reading : Reading M.Val) : Propose M ds :=
  fun n _ _ => (initial (Table Code) n).map fun t => read (table reading t)

theorem supplies (reading : Reading M.Val) (onto : Covers reading) (finite : Finitary M) :
    InferenceSearch.Supplies ds rules (proposals ds reading) := by
  intro p i u
  obtain ⟨keys,support⟩ := FiniteAssignments.finite_reads finite ds (rules.get i) u.assign
  obtain ⟨codes,atKeys⟩ := table_covers reading onto (FiniteAssignments.onKeys u.assign keys)
  have same := support _ (FiniteAssignments.agrees u.assign keys)
  refine ⟨FiniteAssignments.replace u same,⟨Encodable.encode codes,fun b le => ?_⟩,
    FiniteAssignments.same_questions rules p i u same⟩
  exact List.mem_map.mpr ⟨codes,covered codes le,congrArg read atKeys⟩

open FilteredJudgments.Authored (Maps)
open Control.FilteredEvaluationSearch (Probe Cofinal)

variable {J : Type} [SmallCategory J] [IsFilteredOrEmpty J]
  {model : J → Model} {decl : J → List Declaration} {sites : J → List Inference}

/-- At each visit, use only ranked syntax, local interpretation and the
tests belonging to that stage. Each finite proof in the colimit has a
visit at which the whole proof can be found. -/
def discover [∀ k, DecidableEq (model k).Val] (maps : Maps model decl sites)
    (readings : ∀ k, Reading (model k).Val) (onto : ∀ k, Covers (readings k))
    (finite : ∀ k, Finitary (model k)) (tests : ∀ k, Tests (model k))
    {i : J} {visits : Nat → Option (Probe i i)} (listed : Cofinal visits)
    (x : Goal (model i) (decl i)) :
    OpenTypingSearch.Test (maps.diagram.Derives (maps.diagram.inject i x)) :=
  maps.diagram.discover listed (fun k =>
    InferenceSearch.derive (tests k) (decl k) (sites k) _
      (supplies (decl k) (sites k) (readings k) (onto k) (finite k))) x

#print axioms decode_iff
#print axioms table_covers
#print axioms supplies
#print axioms discover

namespace Numerals

/-- Two lambdas bind a function and its initial value, in that order. -/
def body : Nat → Pattern
  | 0 => .bvar 0
  | n+1 => .apply Pattern.evalHead [.bvar 1, body n]

def numeral (n : Nat) : Pattern := .lambda none (.lambda none (body n))

def count : Pattern → Option Nat
  | .bvar 0 => some 0
  | .apply op [.bvar 1,t] =>
    if op = Pattern.evalHead then (count t).map Nat.succ else none
  | _ => none

/-- The reader also accepts named lambdas over locally bound indices. -/
def natural : Reading Nat where
  ops := []
  interpret
    | 0, .lambda _ (.lambda _ t) => count t
    | _, _ => none

theorem counted (n : Nat) : count (body n) = some n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [body,count,ih]

theorem generated (n : Nat) : Generated [] 2 (body n) := by
  induction n with
  | zero => exact .var (by decide)
  | succ n ih =>
    rw [body]
    refine .app (.inr (.inr rfl)) ?_
    intro t h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl
    · exact .var (by decide)
    · exact ih

theorem covers : Covers natural :=
  fun n => ⟨0,numeral n,.lam (.lam (generated n)),counted n⟩

/-- Reversing the application gives a closed term but no numeral. -/
def reversed := Pattern.lambda none (.lambda none (.apply Pattern.evalHead [.bvar 0,.bvar 1]))

theorem wrong_order : Generated [] 0 reversed ∧ natural.interpret 0 reversed = none := by
  refine ⟨.lam (.lam (.app (.inr (.inr rfl)) ?_)),rfl⟩
  intro t h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl <;> exact .var (by decide)

#print axioms covers
#print axioms wrong_order

end Numerals

end Mettapedia.GSLT.Compilation.Correctness.ValueSearch
