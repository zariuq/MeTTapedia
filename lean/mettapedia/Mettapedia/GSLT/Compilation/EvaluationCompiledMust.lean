module

public import Mettapedia.GSLT.Compilation.EvaluationRootMust
public import Mettapedia.GSLT.Compilation.EquationFreeModuleReach

/-! # Universal eventual observations on the returned Transform move relation

For the uniform backend each successor of a typed state is a typed state.
The directional declared-binding backend preserves data. These invariants
allow an entire all-path observation to be transported through the place-row
encoding, including the absence of a move at a terminal.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep.Fixed (Step)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.GSLT.InevitableObservation (Inevitable)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Machine)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts sortedStep_preserves)
open Mettapedia.GSLT.Compilation.Uniform
open Uniform.DemandRules (premiseRelations)
open Uniform.EquationRules (placeRow moves)
open DemandTransformation (Moves)
open Mettapedia.GSLT.Control.AuthoredEvaluation.Must (carry)

private theorem universalRows {reference : Pattern → Pattern → Prop} {move : Expr → Expr → Prop}
    {safe : Pattern → Prop} (encode : Pattern → Expr) (injective : Function.Injective encode)
    (forth : ∀ {s t}, safe s → reference s t → safe t ∧ move (encode s) (encode t))
    (back : ∀ {s w}, safe s → move (encode s) w → ∃ t, w = encode t ∧ reference s t ∧ safe t)
    (hit : Pattern → Prop) {s} (allowed : safe s) :
    Inevitable move (fun w => ∃ t, w = encode t ∧ hit t) (encode s) ↔ Inevitable reference hit s := by
  let rel := fun p w => safe p ∧ w = encode p
  have yes : ∀ s w, rel s w → ∀ t, reference s t → ∃ z, move w z ∧ rel t z := by
    rintro s _ ⟨ok,rfl⟩ t e
    obtain ⟨ok',edge⟩ := forth ok e
    exact ⟨encode t,edge,ok',rfl⟩
  have no : ∀ s w, rel s w → ∀ z, move w z → ∃ t, reference s t ∧ rel t z := by
    rintro s _ ⟨ok,rfl⟩ z e
    obtain ⟨t,rfl,edge,ok'⟩ := back ok e
    exact ⟨t,edge,ok',rfl⟩
  constructor
  · intro win
    apply carry (rel := fun w p => rel p w) (a := move) (b := reference) _ (fun _ _ h => no _ _ h)
      (fun _ _ h => yes _ _ h) win s ⟨allowed,rfl⟩
    rintro _ p ⟨_,rfl⟩ ⟨t,e,ht⟩
    exact injective e ▸ ht
  · intro win
    exact carry (rel := rel) (fun p w h found => ⟨p,h.2,found⟩) yes no win _ ⟨allowed,rfl⟩

namespace ModuleProgram

/-- Arbitrary answer rows of the actual uniform clauses. A completed
reference firing supplies its target typing, and every returned row decodes. -/
theorem equationFree_move_rows {pol : LanguageDef.ModuleSource.ApplicationPolicy} {lib : Library}
    {module_ : LanguageDef.ModuleSource.Module} {ty : TypeExpr} {names : List String} {out : Output ty}
    (compiled : compileAt lib module_ ty names pol = .ok out)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (env : RelationEnv)
    (rows : out.entry.SortedRows env) (data : QueryPremises.DataRows env out.entry.language)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (s : ObjectTerm out.entry.language.eraseBinderMetadata bound ty) (w : Expr) :
    Moves (premiseRelations env out.entry.language.eraseBinderMetadata) out.clauses moves (placeRow bound ty s.val) w ↔
      ∃ t : ObjectTerm out.entry.language.eraseBinderMetadata bound ty,
        w = placeRow bound ty t.val ∧ Step env out.entry.language.eraseBinderMetadata s.val t.val := by
  obtain ⟨proved,_⟩ := correct compiled env rows data
  obtain ⟨program,code,_,semantics⟩ := proved
  have actual := ((compileAt_iff (policy := pol) ..).mp compiled).2.2
  obtain rfl : program = out.clauses := Except.ok.inj (code.symm.trans actual)
  rw [(semantics legal).1 s w]
  apply exists_congr
  intro t
  apply and_congr_right'
  have one := @referenceStep_iff_sorted _ _ _ _ _ _ compiled env rows bound legal s.val t.val s.property
  constructor
  · rintro (step | forward | reverse)
    · exact one.mpr step
    · exact (no_equation_at free forward).elim
    · exact (no_equation_at free reverse).elim
  · exact fun step => .inl (one.mp step)

end ModuleProgram

namespace DerivedEvaluator

/-- Observable macro-moves of the cached Transform clauses selected by compile. -/
def Output.emittedMoves (out : Output) (env : RelationEnv) :=
  Moves (premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses moves

theorem equationFree_must (out : Output) (env : RelationEnv) (provider : out.Provider env)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (hit : Pattern → Prop) {s : Pattern}
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort) s) :
    Inevitable (out.emittedMoves env) (fun w => ∃ t, w = placeRow bound (.base out.code.sort) t ∧ hit t)
      (placeRow bound (.base out.code.sort) s) ↔ Inevitable (Step env out.entry.language.eraseBinderMetadata) hit s := by
  let row := placeRow bound (.base out.code.sort)
  have injective : Function.Injective row := fun _ _ e => (EquationRules.placeRow_inj e).2.2
  have original := compiled_target out
  cases b : out.installed.backend with
  | uniform =>
    have standard : ModuleProgram.compileAt [] out.code.module_ (.base out.code.sort) out.names = .ok out.target := by
      simpa only [ModuleProgram.compileAt,out.read,b,Certifies] using original
    have selected := ((ModuleProgram.compileAt_iff ..).mp standard).1
    have same := Except.ok.inj (selected.symm.trans out.read)
    have envRows : out.target.entry.SortedRows env := same ▸ (provider b).1
    have envData : QueryPremises.DataRows env out.target.entry.language := same ▸ (provider b).2
    have noE : out.target.entry.language.eraseBinderMetadata.isEquationFree = true := same ▸ free
    unfold Output.emittedMoves
    rw [← same]
    let safe := OpenPatternWellSorted out.target.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort)
    apply universalRows (safe := safe) row injective _ _ hit (by simpa only [safe,same] using typed)
    · intro p t allowed step
      have sorted := (ModuleProgram.referenceStep_iff_sorted standard env envRows bound (legal b) allowed).mp step
      have targetOK := sortedStep_preserves sorted
      exact ⟨targetOK,(ModuleProgram.equationFree_move_rows standard noE env envRows envData bound (legal b) ⟨p,allowed⟩ _).mpr
        ⟨⟨t,targetOK⟩,rfl,step⟩⟩
    · intro p w allowed move
      obtain ⟨t,e,step⟩ := (ModuleProgram.equationFree_move_rows standard noE env envRows envData bound (legal b) ⟨p,allowed⟩ w).mp move
      exact ⟨t.val,e,step,t.property⟩
  | forwardDeclarations =>
    have directional : DeclaredRewriteRules.compileAt? out.entry (.base out.code.sort) = some out.target := by
      simpa only [b,Certifies] using original
    have compiled := (DeclaredRewriteRules.compileAt_spec directional).2
    apply universalRows (safe := fun p => OrderedMatching.isData p = true) row injective _ _ hit
      (TypedCorrespondence.isData_of_wellSorted typed)
    · intro p t allowed step
      exact ⟨DeclaredRewriteRules.step_preserves_data compiled allowed step,EquationRules.moveRelation,
        List.mem_cons_self,(DeclaredRewriteRules.move_iff compiled bound _ allowed).mpr step⟩
    · intro p w allowed move
      obtain ⟨t,e,step⟩ := DeclaredRewriteRules.move_decodes compiled bound (.base out.code.sort) move
      exact ⟨t,e,step,DeclaredRewriteRules.step_preserves_data compiled allowed step⟩

end DerivedEvaluator

namespace EvaluationMachineLowering.RootExecution

/-- In the actual backend's macro-moves, universal eventual delivery of a
matching final wrapper agrees with the settled source. Administrative
firings inside demand-table evaluation are outside this observation. -/
theorem compiled_value_must (out : DerivedEvaluator.Output) (m : Machine) (sort : String)
    (checked : check m out.code.layout out.entry.language.eraseBinderMetadata sort = true)
    (guestEnv targetEnv : RelationEnv) (provider : out.Provider targetEnv)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true) (bound : List TypeExpr)
    (legal : out.installed.backend = .uniform → bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (accept : Pattern → Bool) (start : Pattern) (ground : Ground (alphabet m.language sort) start)
    (typed : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound
      (.base out.code.sort) (load out.code.layout sort start)) :
    Inevitable (out.emittedMoves targetEnv)
      (fun row => ∃ w, row = placeRow bound (.base out.code.sort) w ∧ doneValue out.code.layout sort accept w)
      (placeRow bound (.base out.code.sort) (load out.code.layout sort start)) ↔
        Mettapedia.GSLT.Control.AuthoredEvaluation.Must.EveryRun m guestEnv (valueReport accept) start :=
  (DerivedEvaluator.equationFree_must out targetEnv provider free bound legal _ typed).trans
    (physical_value_must checked guestEnv targetEnv accept ground)

end EvaluationMachineLowering.RootExecution
end Mettapedia.GSLT.Compilation
