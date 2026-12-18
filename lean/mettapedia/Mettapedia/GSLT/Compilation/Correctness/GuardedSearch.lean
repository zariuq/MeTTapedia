module

public import Mettapedia.GSLT.Compilation.Correctness.FamilyEnumeration
public import Mettapedia.GSLT.Compilation.Correctness.GuardedFamilies
public import Mettapedia.GSLT.Compilation.Correctness.DirectedEventually

/-!
# Every finite guarded inference uses finitely many formations

The stage search enumerates the solutions of the sort constraints.
Each finite execution is available at every sufficiently large stage,
with exactly the same citations, tests and scoped returns. The theorem
does not bound the number of term assignments at an available site.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open ParametricDecode (Declarations)
open ParametricSource (objects constructors relations arities frame)
open HypotheticalJudgments (Sequent JudgmentAt)
open GuardedPremises (Query Facts Test Code Requires Holds)
open SortInstantiation (atContext under)
open Hosting.Premises
open DirectedEventually (Eventually)

variable {H : Sorts} {V : Type}

open CallReturn (Evaluation)

variable {d : Declarations H} {B : Frame (objects d V)}
  [DecidableEq V] {C : GuardedPremises.Interpretation B}

theorem include_sites {p q : Site d → List (Ty H V) → Prop}
    (subset : ∀ s Ω, p s Ω → q s Ω)
    {focus result log} (e : Evaluation (selected d B C p) focus result log) :
    Evaluation (selected d B C q) focus result log := by
  induction e with
  | enter entry _ ih =>
    refine .enter ?_ ih
    cases entry with
    | hypothesis Γ hs i => exact .hypothesis Γ hs i
    | rule site Ω allowed σ θ hs _ ready =>
      exact .rule site Ω (subset site Ω allowed) σ θ hs _ ready
  | check h _ ih => exact .check h ih
  | invoke _ _ f r => exact .invoke f r
  | fresh no => cases no
  | yield => exact .yield _
  | returned => exact .returned _

theorem finite_support (stage : Nat → Site d → List (Ty H V) → Prop)
    (eventually : ∀ s Ω, Eventually (fun m => stage m s Ω))
    {focus result log} (e : Evaluation (program d B C) focus result log) :
    Eventually (fun m => Evaluation (selected d B C (stage m)) focus result log) := by
  induction e with
  | enter entry _ ih =>
    cases entry with
    | hypothesis Γ hs i => exact ih.mono fun _ => .enter (.hypothesis Γ hs i)
    | rule site Ω _ σ θ hs _ ready =>
      exact ((eventually site Ω).and ih).mono fun _ ⟨seen, tail⟩ =>
        .enter (.rule site Ω seen σ θ hs _ ready) tail
  | check valid _ ih => exact ih.mono fun _ => .check valid
  | invoke _ _ f r => exact (f.and r).mono fun _ ⟨left, right⟩ => .invoke left right
  | fresh no => cases no
  | yield => exact (Eventually.of_const trivial).mono fun _ _ => .yield _
  | returned => exact (Eventually.of_const trivial).mono fun _ _ => .returned _

open ParametricDecode (heads Family)
open SortEnumeration (sites issued)

variable (fs : List Family) (decl : Declarations (heads fs))
  (F : Frame (objects decl V)) (guards : GuardedPremises.Interpretation F)

def atStage (level : Nat) :=
  selected decl F guards (fun s _ => s ∈ sites fs decl s.position level)

theorem trace_iff {focus result log} :
    Evaluation (program decl F guards) focus result log ↔
      ∃ n, ∀ m ≥ n, Evaluation (atStage fs decl F guards m) focus result log :=
  Eventually.colimit_iff (Obs := fun P => Evaluation P focus result log)
    (fun _ => include_sites (fun _ _ _ => trivial))
    (finite_support _ (fun s _ => issued fs decl s))

theorem search_iff (s : Request decl F) :
    Derives decl F guards s ↔
      ∃ n log, Evaluation (atStage fs decl F guards n) (.call s) () log := by
  rw [← execution_iff]
  exact (exists_congr fun log =>
    Eventually.exists_iff (Obs := fun P => Evaluation P (.call s) () log)
      (fun _ => include_sites (fun _ _ _ => trivial))
      (finite_support _ (fun s _ => issued fs decl s))).trans exists_comm

end Mettapedia.GSLT.Compilation.Correctness.FamilyFormation

#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.trace_iff
#print axioms Mettapedia.GSLT.Compilation.Correctness.FamilyFormation.search_iff
