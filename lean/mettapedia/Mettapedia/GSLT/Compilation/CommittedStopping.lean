module

public import Mettapedia.GSLT.Compilation.CompiledMoveObservations
public import Mettapedia.GSLT.Compilation.DemandCommitTraces

/-! # Stopping observers for the commits of the uniform GSLT compiler

The initial current row and the destinations of actual commits are the
observations. Seed and demand firings are silent. Accepting a finite word
then has the same existential meaning as stopping the sorted object's
monitor at an accepting prefix. Observing whole search tables is a
different readout.
-/


@[expose] public section

namespace Mettapedia.GSLT.Compilation.CommittedStopping

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.ComputedConditions (Relations)
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis (equalityGSLT)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Clause AtRow Moves current runRules)
open CompiledMoveObservations (reading path_readback map_letters)
open StoppingMonitor (letters)
variable {X A Q : Type*}

/-- A finite accepted trace of the actual compiled bag rules. -/
def accepts (R : Relations) (program : List Clause) (moves : List Nat) (bag : Multiset Expr) (initial : Expr)
    (read : Expr → A) (m : DFA A Q) : Prop :=
  ∃ word final, DemandCommitTraces.Word R program moves bag word final ∧ (read initial :: word.map read) ∈ m.accepts

/-- Success along one execution of a monitor started on an original object. -/
def sourceAccepts (step : X → X → Prop) (observe : X → A) (m : DFA A Q) (s : X) : Prop :=
  let r := reading step observe
  ∃ last, (StopAtObservation.stopped (StoppingMonitor.goal r m)).MultiStep (s,m.step m.start (observe s)) last ∧
    last.2 ∈ m.accept

theorem monitor_iff {R : Relations} {program : List Clause} {moves : List Nat} (step : X → X → Prop)
    (encode : X → Expr) (exactMoves : ∀ s out, Moves R program moves (encode s) out ↔
      ∃ t, out = encode t ∧ step s t) (read : Expr → A) (m : DFA A Q) (s : X) (bag : Multiset Expr)
    (atStart : AtRow R program (encode s) bag) :
    accepts R program moves bag (encode s) read m ↔ sourceAccepts step (read ∘ encode) m s := by
  refine Iff.trans ?_ (StoppingMonitor.stopped_iff (reading step (read ∘ encode)) m s).symm
  constructor
  · rintro ⟨word,final,run,yes⟩
    obtain ⟨out,trace,_⟩ := DemandCommitTraces.read_word atStart run
    obtain ⟨t,p,rfl,_⟩ := (path_readback step _ encode exactMoves s word out).mp trace
    refine ⟨t,p,?_⟩
    change read (encode s) :: letters (reading step (read ∘ encode)) p ∈ m.accepts
    rw [← map_letters step encode read p]
    exact yes
  · rintro ⟨t,p,yes⟩
    let word := letters (reading step encode) p
    have trace := (path_readback step _ encode exactMoves s word (encode t)).mpr ⟨t,p,rfl,rfl⟩
    obtain ⟨final,run,_⟩ := (DemandCommitTraces.trace_iff atStart word (encode t)).mp trace
    refine ⟨word,final,run,?_⟩
    change read (encode s) :: (letters (reading step encode) p).map read ∈ m.accepts
    rw [map_letters step encode read p]
    exact yes

theorem initialized (R : Relations) (program : List Clause) (x : Expr) : AtRow R program x {current x} := by
  refine ⟨0,rfl,by simp,?_⟩
  intro row member
  obtain rfl := Multiset.mem_singleton.mp member
  exact DemandTransformation.rowSound_current _

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (FreeTypeContext)
open Mettapedia.GSLT.LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open CompiledMoveObservations.Language (row)

/-- On the public compiler's output, every deterministic finite-word observer
of committed rows can be run equivalently on the sorted object moves.
The observer state type itself can be infinite. -/
theorem compiled {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (s : ObjectTerm canonical bound type) (read : Expr → A) (m : DFA A Q),
        let initial := row canonical bound type s
        accepts (DemandRules.premiseRelations env canonical) program EquationRules.moves {current initial} initial read m ↔
          sourceAccepts (TypedEquations.ObjectMove env canonical bound type) (read ∘ row canonical bound type) m s := by
  obtain ⟨program,clauses,output,semantics⟩ := verified
  refine ⟨program,clauses,output,?_⟩
  intro bound legal s read m
  exact monitor_iff _ (row canonical bound type) (semantics legal).1 read m s _ (initialized _ _ _)

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Presentation.Schematic (SState)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Machines (ReadsBag)

/-- Read the output row of each consuming firing of the installed occurrence
program. Rule identity distinguishes self-commits from silent firings. -/
def physicalAccepts {O : Type} [DecidableEq O] (R : Relations) (program : List Clause) (moves : List Nat)
    (start : SState O) (initial : Expr) (read : Expr → A) (m : DFA A Q) : Prop :=
  ∃ word finish, DemandCommitTraces.Occurrences.Observed R program moves start word finish ∧
    (read initial :: word.map read) ∈ m.accepts

theorem physical_iff {O : Type} [DecidableEq O] [Infinite O] {R : Relations} {program : List Clause}
    {moves : List Nat} (moded : ∀ c ∈ program, DemandTransformation.Moded c)
    {start : SState O} {b : Multiset Expr} {initial : Expr} (represented : ReadsBag start b)
    (atStart : AtRow R program initial b) (read : Expr → A) (m : DFA A Q) :
    physicalAccepts R program moves start initial read m ↔ accepts R program moves b initial read m := by
  constructor
  · rintro ⟨w,finish,observed,accepted⟩
    obtain ⟨out,trace,_⟩ := DemandCommitTraces.Occurrences.read_observed moded represented atStart observed
    exact ⟨w,out,trace,accepted⟩
  · rintro ⟨w,bag,trace,accepted⟩
    obtain ⟨out,observed,_⟩ := DemandCommitTraces.Occurrences.lift_word moded represented atStart trace
    exact ⟨w,out,observed,accepted⟩

theorem compiled_occurrences {env : RelationEnv} {authored canonical : LanguageDef.Source} {type : TypeExpr} {supply : List String}
    (verified : CompiledGSLT.RunsAsSortedGSLT env authored canonical type supply) :
    ∃ program, EquationRules.clausesOf canonical supply = .ok program ∧
      EquationRules.compile authored supply = .ok (runRules program EquationRules.moves) ∧
      ∀ (bound : List TypeExpr), bound ∈ collectionFreeContexts FreeTypeContext.empty →
      ∀ (s : ObjectTerm canonical bound type) (O : Type) [DecidableEq O] [Infinite O] (start : SState O),
        ReadsBag start {current (row canonical bound type s)} → ∀ (read : Expr → A) (m : DFA A Q),
        physicalAccepts (DemandRules.premiseRelations env canonical) program EquationRules.moves start
          (row canonical bound type s) read m ↔
          sourceAccepts (TypedEquations.ObjectMove env canonical bound type) (read ∘ row canonical bound type) m s := by
  obtain ⟨p,clauses,output,agrees⟩ := compiled (A := A) (Q := Q) verified
  refine ⟨p,clauses,output,?_⟩
  intro bound legal s O dec inf start readStart read m
  exact (physical_iff (EquationRules.clausesOf_spec clauses).2.2.2 readStart (initialized _ p _) read m).trans
    (agrees bound legal s read m)

end Mettapedia.GSLT.Compilation.CommittedStopping
