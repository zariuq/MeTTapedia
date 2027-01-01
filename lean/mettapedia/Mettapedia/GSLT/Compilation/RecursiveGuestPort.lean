module

public import Mettapedia.GSLT.Compilation.RecursiveGuestIsolation
public import Mettapedia.GSLT.Compilation.EvaluationCompiledMust
public import Mettapedia.GSLT.Compilation.ModuleMoveQuery

/-! # Observing recursive guest steps on the installed Transform program

A uniform evaluator has one installed clause inventory. Selecting a guest sort
qualifies the same inventory for a demand on a guest term. At this port a
recursive premise observes guest reductions even when the evaluation strategy
would return immediately at the outer evaluation port.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open EvaluationMachineLowering.RootExecution (Alphabet Ground)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open NamesOnTheStep (Expr)
open LanguageDef.WellSorted (FreeTypeContext)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts)
open Mettapedia.GSLT.Compilation.Uniform
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open DemandTransformation
open EquationRules (placeRow moves)

/-- The selected sort changes the query row. It does not change the clauses. -/
def atSort (out : DerivedEvaluator.Output) (type : TypeExpr) : ModuleProgram.Output type := ⟨out.entry,out.target.clauses⟩

theorem at_state (out : DerivedEvaluator.Output) (backend : out.installed.backend = .uniform) :
    ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
  rw [ModuleProgram.compileAt,out.read]
  simpa [DerivedEvaluator.Certifies,backend] using DerivedEvaluator.compiled_target out

theorem qualified {out : DerivedEvaluator.Output} (backend : out.installed.backend = .uniform) (type : TypeExpr)
    (ok : CompiledGSLT.sortChecks out.entry.signatures out.entry.language.eraseBinderMetadata type = true) :
    ModuleProgram.compileAt [] out.code.module_ type out.names = .ok (atSort out type) := by
  have atState := at_state out backend
  obtain ⟨read,checks,rules⟩ := (ModuleProgram.compileAt_iff ..).mp atState
  have same := Except.ok.inj (read.symm.trans out.read)
  rw [same] at checks rules
  apply (ModuleProgram.compileAt_iff ..).mpr
  exact ⟨out.read,Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp checks).1,ok⟩,rules⟩

/-- Relate a single observed physical commit to its demand-level move even
when it takes several silent firings to construct the recursive answer. -/
theorem one_commit {O : Type} [DecidableEq O] [Infinite O] (R : RuleSyntax.ComputedConditions.Relations)
    (clauses : List Clause) (moded : ∀ c ∈ clauses, Moded c) (initial : SState O) {x : Expr}
    (read : ReadsBag initial {current x}) (w : Expr) :
    (∃ finish table, DemandCommitTraces.Occurrences.Observed R clauses moves initial [w] finish ∧
      ReadsBag finish table ∧ AtRow R clauses w table) ↔ Moves R clauses moves x w := by
  refine (DemandCommitTraces.Occurrences.trace_iff (R := R) (moves := moves) moded read
    (CommittedStopping.initialized ..) [w] w).symm.trans ?_
  constructor
  · intro h
    cases h with
    | cons hd tl => cases tl; exact hd.1
  · intro h
    exact .cons ⟨h,rfl⟩ (.nil _)

variable {out : DerivedEvaluator.Output} {ty : TypeExpr} {guest : LanguageDef.Source} {a : Alphabet}
variable (backend : out.installed.backend = .uniform)
  (ok : CompiledGSLT.sortChecks out.entry.signatures out.entry.language.eraseBinderMetadata ty = true)
  (isolated : check a guest out.entry.language.eraseBinderMetadata = true)
  (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
  (rows : out.entry.SortedRows env) (data : QueryPremises.DataRows env out.entry.language)
  (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)

include backend ok isolated free rows data legal

/-- Every returned row is a typed guest reduct, and each guest reduct supplies a move. -/
theorem move_rows (s : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) (ground : Ground a s.val) (w : Expr) :
    Moves (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses moves (placeRow bound ty s.val) w ↔
    ∃ t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty, w = placeRow bound ty t.val ∧ Step env guest s.val t.val := by
  exact (ModuleProgram.equationFree_move_rows (qualified backend _ ok) free env rows data bound legal s w).trans
    (exists_congr fun _ => and_congr_right' (move isolated env ground))

/-- The ordinary finite reach query may stay pending. A positive answer is
complete in the limit; an exhausted negative excludes every guest path. -/
theorem reach (s t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) (ground : Ground a s.val) :
    ((∃ depth fuel, (atSort out ty).reach env bound s.val t.val fuel depth = .yes) ↔
      Relation.ReflTransGen (Step env guest) s.val t.val) ∧
    (∀ fuel depth, (atSort out ty).reach env bound s.val t.val fuel depth = .no →
      ¬ Relation.ReflTransGen (Step env guest) s.val t.val) := by
  obtain ⟨hit,miss⟩ := ModuleProgram.equationFree_reach_exact (qualified backend _ ok) free env rows data bound legal s t
  exact ⟨hit.trans (paths isolated env ground),fun f d h g => miss f d h ((paths isolated env ground).mpr g)⟩

/-- A singleton visible observation allows all silent demand firings needed
for a recursive proof. Its unique commit may return the input row itself. -/
theorem physical {O : Type} [DecidableEq O] [Infinite O]
    (s : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) (ground : Ground a s.val) (w : Expr)
    (initial : SState O) (read : ReadsBag initial {current (placeRow bound ty s.val)}) :
    (∃ finish table, DemandCommitTraces.Occurrences.Observed
        (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses moves initial [w] finish ∧
      ReadsBag finish table ∧ AtRow (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
        out.target.clauses w table) ↔
    ∃ t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty, w = placeRow bound ty t.val ∧ Step env guest s.val t.val := by
  have actual := ((ModuleProgram.compileAt_iff ..).mp (qualified backend _ ok)).2.2
  have moded := (EquationRules.clausesOf_spec actual).2.2.2
  exact (one_commit _ _ moded initial read w).trans (move_rows backend ok isolated free env rows data bound legal s ground w)

/-- A guest object registered in the source alphabet and admitted at the query's sort. -/
abbrev GuestObject (a : Alphabet) (installed : LanguageDef.Source) (bound : List TypeExpr) (ty : TypeExpr) :=
  {s : ObjectTerm installed bound ty // Ground a s.val}

/-- The entire word of visible physical commits decodes along one guest path.
Every destination, including a self-step, occupies one position in this word. -/
theorem physical_words {O : Type} [DecidableEq O] [Infinite O]
    (s : GuestObject a out.entry.language.eraseBinderMetadata bound ty) (initial : SState O)
    (read : ReadsBag initial {current (placeRow bound ty s.val.val)}) (word : List Expr) (last : Expr) :
    let encode := fun z : GuestObject a out.entry.language.eraseBinderMetadata bound ty => placeRow bound ty z.val.val
    (∃ finish table, DemandCommitTraces.Occurrences.Observed (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
        out.target.clauses moves initial word finish ∧ ReadsBag finish table ∧
        AtRow (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses last table) ↔
    ∃ t, ComputationQuotient.Split.Trace (fun w (p q : GuestObject a out.entry.language.eraseBinderMetadata bound ty) => Step env guest p.val.val q.val.val ∧ encode q = w) s word t ∧ encode t = last := by
  let X := GuestObject a out.entry.language.eraseBinderMetadata bound ty
  let encode := fun z : X => placeRow bound ty z.val.val
  let rel := fun p q : X => Step env guest p.val.val q.val.val
  let target := Moves (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses moves
  have exactMoves (p : X) (w : Expr) : target (encode p) w ↔ ∃ q, w = encode q ∧ rel p q := by
    refine (move_rows backend ok isolated free env rows data bound legal p.val p.property w).trans ?_
    constructor
    · rintro ⟨t,wire,step⟩
      exact ⟨⟨t,preserves isolated env p.property step⟩,wire,step⟩
    · rintro ⟨q,wire,step⟩
      exact ⟨q.val,wire,step⟩
  have emitted := ((ModuleProgram.compileAt_iff ..).mp (qualified backend _ ok)).2.2
  exact (DemandCommitTraces.Occurrences.trace_iff (R := DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
    (moves := moves) (EquationRules.clausesOf_spec emitted).2.2.2 read (CommittedStopping.initialized ..) word last).symm.trans
    (CompiledMoveObservations.readback rel target encode exactMoves s word last)

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation
