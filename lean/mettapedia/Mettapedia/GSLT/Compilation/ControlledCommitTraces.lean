module

public import Mettapedia.GSLT.Compilation.DemandCommitTraces
public import Mettapedia.GSLT.Core.HistoryResolver
public import Mathlib.Combinatorics.Quiver.SingleObj

/-!
# Running a controller in lockstep with the commits of an emitted program

A controller may refuse an individual commit or update its memory
nondeterministically. Its memory is threaded through the entire execution.
Internal Transform firings preserve it. The physical run projects to the
same committed word as the controlled row transitions.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ControlledCommitTraces

open ComputationQuotient (Split)
variable {A M X : Type*}

def gated (source : Option A → X → X → Prop) (advance : A → M → M → Prop)
    (tag : Option A) (before after : X × M) : Prop :=
  source tag before.1 after.1 ∧ match tag with
    | none => before.2 = after.2
    | some a => advance a before.2 after.2

theorem product_trace (source : Option A → X → X → Prop) (advance : A → M → M → Prop)
    (tags : List (Option A)) (x y : X) (m n : M) :
    Split.Trace (gated source advance) (x,m) tags (y,n) ↔
      Split.Trace source x tags y ∧ Split.Trace advance m (tags.filterMap id) n := by
  induction tags generalizing x y m n with
  | nil =>
      constructor
      · intro p; cases p; exact ⟨.nil _, .nil _⟩
      · rintro ⟨p,q⟩; cases p; cases q; exact .nil _
  | cons tag tags ih =>
      constructor
      · intro p
        cases p with
        | @cons _ mid _ _ _ head tail =>
          obtain ⟨s,v⟩ := mid
          obtain ⟨p,q⟩ := (ih _ _ _ _).mp tail
          refine ⟨.cons head.1 p, ?_⟩
          cases tag with
          | none => exact (show m = v from head.2).symm ▸ q
          | some a => exact .cons head.2 q
      · rintro ⟨p,q⟩
        cases p with
        | @cons _ mid _ _ _ step tail =>
          cases tag with
          | none => exact .cons (y := (mid,m)) ⟨step,rfl⟩ ((ih _ _ _ _).mpr ⟨tail,q⟩)
          | some a =>
            cases q with
            | @cons _ v _ _ _ chosen rest =>
              exact .cons (y := (mid,v)) ⟨step,chosen⟩ ((ih _ _ _ _).mpr ⟨tail,rest⟩)

open Quiver.SingleObj (star listToPath)
open HistoryResolver (Policy)

/-- Store the visible history newest-first. A successful commit extends it
by one accepted proposal. Internal firings cannot extend this memory. -/
def follow {O : Type*} (p : Policy (star A) O) (a : A) (before after : List A) : Prop :=
  p.permit (t := star A) (listToPath before) a ∧ after = a :: before

theorem follow_trace {O : Type*} (p : Policy (star A) O) (word before after : List A) :
    (p.Live (listToPath before) ∧ Split.Trace (follow p) before word after) ↔
      after = word.reverse ++ before ∧ p.Live (listToPath after) := by
  induction word generalizing before after with
  | nil =>
    simp only [List.reverse_nil, List.nil_append]
    constructor
    · rintro ⟨live,run⟩
      cases run
      exact ⟨rfl,live⟩
    · rintro ⟨rfl,live⟩
      exact ⟨live,.nil _⟩
  | cons a word ih =>
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    constructor
    · rintro ⟨live,run⟩
      cases run with
      | cons commit rest =>
        obtain ⟨allowed,rfl⟩ := commit
        exact (ih _ _).mp ⟨⟨live,allowed⟩,rest⟩
    · intro final
      obtain ⟨live,rest⟩ := (ih _ _).mpr final
      exact ⟨live.1,.cons (y := a :: before) ⟨live.2,rfl⟩ rest⟩

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation (Clause Moded AtRow)

theorem physical_word {O : Type} [DecidableEq O] [Infinite O]
    {R : Relations} {program : List Clause} {moves : List Nat}
    (moded : ∀ c ∈ program, Moded c) {start : SState O} {initial : Multiset Expr} {x : Expr}
    (loaded : ReadsBag start initial) (row : AtRow R program x initial)
    (advance : Expr → M → M → Prop) (m n : M) (word : List Expr) (out : Expr) :
    (∃ (finish : SState O) (bag : Multiset Expr) (tags : List (Option Expr)),
      Split.Trace (gated (DemandCommitTraces.Occurrences.Occurs R program moves) advance)
        (start,m) tags (finish,n) ∧ tags.filterMap id = word ∧ ReadsBag finish bag ∧
        AtRow R program out bag) ↔
    DemandCommitTraces.RowPath R program moves x word out ∧ Split.Trace advance m word n := by
  rw [DemandCommitTraces.Occurrences.trace_iff moded loaded row]
  constructor
  · rintro ⟨finish, bag, tags, run, rfl, read, atEnd⟩
    obtain ⟨physicalRun, allowed⟩ := (product_trace ..).mp run
    exact ⟨⟨finish,bag,⟨tags,physicalRun,rfl⟩,read,atEnd⟩,allowed⟩
  · rintro ⟨⟨finish,bag,⟨tags,physicalRun,rfl⟩,read,atEnd⟩,allowed⟩
    exact ⟨finish,bag,tags,(product_trace ..).mpr ⟨physicalRun,allowed⟩,rfl,read,atEnd⟩

end Mettapedia.GSLT.Compilation.ControlledCommitTraces
