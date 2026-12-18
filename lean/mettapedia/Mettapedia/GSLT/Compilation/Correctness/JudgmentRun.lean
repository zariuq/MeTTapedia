module

public import Mettapedia.Logic.Relation.Certificates
public import Mettapedia.GSLT.Compilation.Correctness.RealizedEvents
public import Mettapedia.GSLT.Core.OperationalColimitGraphs

/-!
# Executable observations of open reductions

A conversion path records each intermediate, orientation, selected
judgment and proof graph. A reduction records two such paths and a
central firing. Each of the five observations has its own witness type.
Even the empty path checks its endpoint. The observation decides which
conversions are permitted.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction

open ContextualPresentation
open Mettapedia.Logic.Relation (Certificates)
open Mettapedia.OSLF.Binding.ContextualFamily (signature Operator)
open IndexedOperational.OperationalColimits (Test)
open PresentationSearch (Code)
open ListedRepresentatives (ranks ranks_onto)

variable (R : JudgmentReduction)

abbrev Citation (roles : List R.Query) := Fin roles.length × Code
abbrev Chain := List (R.State × Bool × R.Citation R.equations)
abbrev Firing := R.State × R.Chain × R.State × R.Citation R.steps × R.Chain
abbrev Path := List (R.State × R.Firing)

def Receipt : Test → Type
  | .same => Unit
  | .equivalent => R.Chain
  | .contraction => R.Firing
  | .reach => R.Path
  | .modulo => R.State × R.Path × R.Chain

structure Reader where
  plan : Enumeration R.language
  same : DecidableEq R.State
  states : Encodable R.State
  suggest : (q : Test) → R.State → R.State → Nat → Option (R.Receipt q) := fun _ _ _ _ => none

def canonical [∀ t, Encodable (R.language.binding.Op t)] [DecidableEq R.language.binding.Srt]
    [Encodable R.language.frame.Names] [Encodable R.language.rules.Site] [DecidableEq R.language.Head]
    [∀ t, DecidableEq (R.language.binding.Op t)] [DecidableEq R.language.frame.Names]
    (order : ∀ i, ContextualEnumeration.Slots (R.language.rules.rule i).frame) : R.Reader := by
  let A := R.language
  letI : ∀ t, Encodable ((signature A.binding A.frame.arity).Op t) := fun t => by
    letI := ContextualEnumeration.parameter A.frame t
    exact inferInstanceAs (Encodable (A.binding.Op t ⊕ Operator A.frame.arity t))
  letI : ∀ t, DecidableEq ((signature A.binding A.frame.arity).Op t) := fun t =>
    inferInstanceAs (DecidableEq (A.binding.Op t ⊕ Operator A.frame.arity t))
  letI : DecidableEq (signature A.binding A.frame.arity).Srt :=
    inferInstanceAs (DecidableEq A.binding.Srt)
  exact
    { plan := Enumeration.canonical A order
      same := inferInstance
      states := ContextualEnumeration.terms }

namespace Reader

variable {R} (p : R.Reader)

def root (roles : List R.Query) : Certificates (R.selected R.answer roles) (R.Citation roles) where
  check x y c := p.plan.check R.assumptions ((roles.get c.1).claim x y) c.2
  accepts x y := by
    constructor
    · rintro ⟨⟨idx,code⟩,ok⟩
      exact ⟨idx,(R.answer_iff _).mpr ((R.graphs p.plan _).mp ⟨code,ok⟩)⟩
    · rintro ⟨idx,yes⟩
      obtain ⟨code,ok⟩ := (R.graphs p.plan _).mpr ((R.answer_iff _).mp yes)
      exact ⟨(idx,code),ok⟩

def convert : Certificates R.program.Equiv R.Chain :=
  letI := p.same
  (p.root R.equations).equivalence

def fire : Certificates R.program.Step R.Firing :=
  (p.convert.compose ((p.root R.steps).compose p.convert)).via fun x y => by
    change (∃ a, R.program.Equiv x a ∧ ∃ b, R.selected R.answer R.steps a b ∧ R.program.Equiv b y) ↔
      ∃ a b, R.program.Equiv x a ∧ R.selected R.answer R.steps a b ∧ R.program.Equiv b y
    simp only [exists_and_left]

def path : Certificates R.program.MultiStep R.Path := by
  letI : DecidableEq R.program.Term := p.same
  refine p.fire.paths.via fun x y => ?_
  constructor
  · intro h
    induction h using Relation.ReflTransGen.head_induction_on with
    | refl => exact .refl _
    | head edge _ ih => exact .step edge ih
  · intro h
    induction h with
    | refl => exact .refl
    | step edge _ ih => exact ih.head edge

def test (q : Test) : Certificates (fun x y => q.holds R.program x y) (R.Receipt q) := by
  letI : DecidableEq R.program.Term := p.same
  cases q with
  | same => exact Certificates.refl
  | equivalent => exact p.convert
  | contraction => exact p.fire
  | reach => exact p.path
  | modulo => exact p.path.compose p.convert

@[instance_reducible] def numbering (q : Test) : Encodable (R.Receipt q) := by
  letI := p.states
  cases q <;> simp only [Receipt] <;> infer_instance

/-- A guide proposes arbitrary graphs. Alternate with the complete
numbering so an unhelpful guide cannot hide any valid receipt. -/
def read (q : Test) (x y : R.State) (n : Nat) : Option (R.Receipt q) :=
  if n % 2 = 0 then p.suggest q x y (n / 2)
  else (p.numbering q).decode (n / 2)

theorem listed (q : Test) (x y : R.State) (d : R.Receipt q) :
    ∃ n, p.read q x y n = some d := by
  let k := (p.numbering q).encode d
  exact ⟨2*k+1, by
    rw [read,ite_eq_right (by omega),show (2*k+1)/2 = k by omega]
    exact (p.numbering q).encodek d⟩

variable {m : Nat} (first last : Fin m → R.State) (query : Fin m → Test)

def trial (n : Nat) (i : Fin m) :=
  (p.read (query i) (first i) (last i) (ranks m n i)).any
    ((p.test (query i)).check (first i) (last i))

def batch (n : Nat) := (List.finRange m).all (p.trial first last query n)

theorem batch_ok (n : Nat) :
    p.batch first last query n = true ↔ ∀ i, ∃ code,
      p.read (query i) (first i) (last i) (ranks m n i) = some code ∧
      (p.test (query i)).check (first i) (last i) code = true := by
  simp [batch,trial]
  refine forall_congr' fun i => ?_
  cases p.read (query i) (first i) (last i) (ranks m n i) <;> simp

theorem batch_iff :
    (∃ n, p.batch first last query n = true) ↔
      ∀ i, (query i).holds R.program (first i) (last i) := by
  constructor
  · rintro ⟨n,ok⟩ i
    obtain ⟨code,_,yes⟩ := (p.batch_ok _ _ _ n).mp ok i
    exact ((p.test _).accepts _ _).mp ⟨code,yes⟩
  · intro valid
    choose proof yes using fun i => ((p.test (query i)).accepts _ _).mpr (valid i)
    choose rank listed using fun i => p.listed _ (first i) (last i) (proof i)
    obtain ⟨n,values⟩ := ranks_onto m rank
    refine ⟨n,(p.batch_ok _ _ _ _).mpr ?_⟩
    exact fun i => ⟨proof i,by rw [values]; exact listed i,yes i⟩

theorem batch_source :
    (∃ n, p.batch first last query n = true) ↔
      ∀ i, (query i).holds R.source (first i) (last i) := by
  rw [p.batch_iff]
  exact forall_congr' fun i =>
    ⟨Test.carry R.comparison.inv (query i), Test.carry R.comparison.hom (query i)⟩

#print axioms canonical
#print axioms test
#print axioms batch_source

end Reader
end Mettapedia.GSLT.Compilation.Correctness.JudgmentReduction
