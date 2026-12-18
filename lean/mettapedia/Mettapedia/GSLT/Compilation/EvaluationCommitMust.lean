module

public import Mettapedia.GSLT.Compilation.EvaluationCompiledMust
public import Mettapedia.GSLT.Compilation.MaximalCommitExecutions

/-! # Universal eventual values on visible firings of the installed Transform program

A finite maximal observation ends when no continuation can commit another
row; internal work may still be enabled. An infinite observation follows
one actual firing run with infinitely many commits. The initial row and
the last row of a finite run both count.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationCommitMust
open FiniteTemporalEnds (Execution)
open Mettapedia.GSLT.InevitableObservation (Inevitable before maximal_runs_iff)
open _root_.Relation (ReflTransGen)
variable {X : Type}

def Hits (goal : X → Prop) : Execution X → Prop
  | .finite _ p => ∃ i, goal (p i)
  | .infinite p => ∃ n, goal (p n)

private theorem finite_bad {e : X → X → Prop} {g : X → Prop} {s z : X}
    (path : ReflTransGen (before e g) s z) (miss : ¬g z) :
    ∃ (n : Nat) (p : Fin (n+1) → X), p 0 = s ∧ p (Fin.last n) = z ∧
      (∀ i : Fin n, e (p i.castSucc) (p i.succ)) ∧ ∀ i, ¬g (p i) := by
  induction path using ReflTransGen.head_induction_on with
  | refl => exact ⟨0,fun _ => z,rfl,rfl,fun i => i.elim0,fun _ => miss⟩
  | @head a b first _ ih =>
    obtain ⟨n,p,init,last,legal,avoiding⟩ := ih
    refine ⟨n+1,Fin.cons a p,rfl,last,?_,?_⟩
    · exact Fin.cases (by change e a (p 0); rw [init]; exact first.2) (fun i => legal i)
    · exact Fin.cases first.1 avoiding

theorem maximal_iff (e : X → X → Prop) (g : X → Prop) (s : X) :
    Inevitable e g s ↔ ∀ w, MaximalCommitExecutions.Source e s w → Hits g w := by
  classical
  rw [maximal_runs_iff]
  constructor
  · rintro ⟨noInf,noEnd⟩ (_ | _) maximal
    · rename_i n p
      obtain ⟨initial,legal,dead⟩ := maximal
      by_contra misses
      change ¬ ∃ i, g (p i) at misses
      have reach (i : Fin (n+1)) : ReflTransGen (before e g) s (p i) := by
        induction i using Fin.induction with
        | zero => rw [initial]
        | succ i ih => exact ih.tail ⟨fun h => misses ⟨_,h⟩,legal i⟩
      exact noEnd ⟨_,reach (Fin.last n),fun h => misses ⟨_,h⟩,dead⟩
    · rename_i p
      obtain ⟨start,legal⟩ := maximal
      by_contra misses
      exact noInf ⟨p,start,fun n => ⟨fun h => misses ⟨n,h⟩,legal n⟩⟩
  · intro all
    constructor
    · rintro ⟨p,start,avoid⟩
      obtain ⟨n,met⟩ := all (.infinite p) ⟨start,fun n => (avoid n).2⟩
      exact (avoid n).1 met
    · rintro ⟨z,path,miss,dead⟩
      obtain ⟨n,p,init,last,legal,avoids⟩ := finite_bad path miss
      obtain ⟨i,met⟩ := all (.finite n p) ⟨init,legal,last ▸ dead⟩
      exact avoids i met

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open RuleSyntax.ComputedConditions (Relations)
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open Uniform.DemandTransformation (Clause Moves Moded AtRow current)
open EvaluationMachineLowering
open RootExecution (doneValue valueReport Ground alphabet)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (collectionFreeContexts)
open Uniform.EquationRules (placeRow moves)

variable {O : Type} [DecidableEq O] [Infinite O]

theorem committed_iff (R : Relations) (clauses : List Clause) (rels : List Nat)
    (moded : ∀ c ∈ clauses, Moded c) (initial : SState O) {b : Multiset Expr} {x : Expr}
    (reads : ReadsBag initial b) (row : AtRow R clauses x b) (g : Expr → Prop) :
    (∀ w, MaximalCommitExecutions.Physical R clauses rels initial x w → Hits g w) ↔
      Inevitable (Moves R clauses rels) g x := by
  let e := Moves R clauses rels
  have edges (s z : Expr) : e s z ↔ ∃ t, z = id t ∧ e s t := by simp
  have words (w : Execution Expr) : MaximalCommitExecutions.Physical R clauses rels initial x w ↔
      MaximalCommitExecutions.Source e x w := by
    have classified := MaximalCommitExecutions.executions_iff moded e id edges x initial reads row w
    have same (u : Execution Expr) : MaximalCommitExecutions.image id u = u := by cases u <;> rfl
    exact classified.trans (by simp [same])
  rw [maximal_iff]
  exact forall_congr' fun w => imp_congr_left (words w)

/-- A successful public query for a different endpoint witnesses both a
possible commitment and an actual infinite schedule that never commits.
At every finite prefix of that schedule the same first move remains
available through a finite block of firings. -/
theorem scheduler_separation (out : DerivedEvaluator.Output) (env : RelationEnv) (bound : List TypeExpr)
    {start goal : Pattern} (different : start ≠ goal) {fuel depth : Nat}
    (found : out.target.reach env bound start goal fuel depth = .yes)
    (initial : SState O) (reads : ReadsBag initial {current (placeRow bound (.base out.code.sort) start)}) :
    let R := Uniform.DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata
    let x := placeRow bound (.base out.code.sort) start
    (¬ MaximalCommitExecutions.Physical R out.target.clauses moves initial x (.finite 0 (fun _ => x))) ∧
    ∃ (y : Expr) (path : Nat → SState O), path 0 = initial ∧
      (∀ n, DemandCommitTraces.Occurrences.Occurs R out.target.clauses moves none (path n) (path (n+1))) ∧
      ∀ n, ∃ t, DemandCommitTraces.Occurrences.Observed R out.target.clauses moves (path n) [y] t := by
  let l := out.entry.language.eraseBinderMetadata
  let encode := placeRow bound (.base out.code.sort)
  have seen := (CompiledObjectRunner.classify_reached_iff_mem env l out.target.clauses (encode start) (encode goal) fuel depth).mp found
  have reaches := DemandReachability.explore_sound (DemandPremises.source env l) out.moded moves fuel
    (encode start) depth (encode goal) seen
  rcases reaches.cases_head with eq | ⟨y,step,_⟩
  · exact (different (Uniform.EquationRules.placeRow_inj eq).2.2).elim
  · obtain ⟨maximal,run,first,steps,options⟩ := MaximalCommitExecutions.starvation_at_live_row
      out.moded reads (CommittedStopping.initialized ..) step
    exact ⟨maximal,y,run,first,steps,options⟩

/-- Every equation-free public output can observe a predicate at maximal
visible commits. The initial physical state contains the selected input
row. The predicate is interpreted at that row and its subsequent commits. -/
theorem equationFree (out : DerivedEvaluator.Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (hit : Pattern → Prop) (start : Pattern)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort) start)
    (initial : SState O) (reads : ReadsBag initial {current (placeRow bound (.base out.code.sort) start)}) :
    (∀ w, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
      out.target.clauses moves initial (placeRow bound (.base out.code.sort) start) w →
      Hits (fun row => ∃ u, row = placeRow bound (.base out.code.sort) u ∧ hit u) w) ↔
      Inevitable (Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed.Step env out.entry.language.eraseBinderMetadata) hit start :=
  (committed_iff _ _ _ out.moded initial reads (CommittedStopping.initialized ..) _).trans
    (DerivedEvaluator.equationFree_must out env provider free bound legal hit typed)

/-- The selected backend's actual occurrence-identity-aware commit runs
and the generated evaluation machine answer the same eventual-value
question. Silent administrative divergence does not constitute a further
visible move or a completed finite failure. -/
theorem compiled (out : DerivedEvaluator.Output) (m : Machine) (sort : String)
    (checked : RootExecution.check m out.code.layout out.entry.language.eraseBinderMetadata sort = true)
    (guestEnv targetEnv : RelationEnv) (provider : out.Provider targetEnv)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (accept : Pattern → Bool) (start : Pattern) (ground : Ground (alphabet m.language sort) start)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound
      (.base out.code.sort) (load out.code.layout sort start)) (initial : SState O)
    (reads : ReadsBag initial {current (placeRow bound (.base out.code.sort) (load out.code.layout sort start))}) :
    (∀ w, MaximalCommitExecutions.Physical (Uniform.DemandRules.premiseRelations targetEnv out.entry.language.eraseBinderMetadata)
      out.target.clauses moves initial (placeRow bound (.base out.code.sort) (load out.code.layout sort start)) w →
      Hits (fun row => ∃ u, row = placeRow bound (.base out.code.sort) u ∧ doneValue out.code.layout sort accept u) w) ↔
    Mettapedia.GSLT.Control.AuthoredEvaluation.Must.EveryRun m guestEnv (valueReport accept) start := by
  exact (committed_iff _ _ _ out.moded initial reads (CommittedStopping.initialized ..) _).trans
    (RootExecution.compiled_value_must out m sort checked guestEnv targetEnv provider free bound legal accept start ground typed)

end Mettapedia.GSLT.Compilation.EvaluationCommitMust
