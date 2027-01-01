module

public import Mettapedia.GSLT.Compilation.EvaluationPremiseDescent
public import Mettapedia.GSLT.Compilation.EvaluationAddressedSource
public import Mettapedia.GSLT.Compilation.EvaluationAddressedCoverage
public import Mettapedia.GSLT.Compilation.EvaluationCapturePorts

/-! # Exact output words for local replacements at a typed cut -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
open Mettapedia.OSLF.Binding Mettapedia.OSLF.MeTTaIL
open Syntax LanguageDef.BindingSyntax
open ScopedEncoding (BindingContext fillContext)
open EvaluationScopedSchemaTerms (toFamily headsWith)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ScopedHeapTransfer (coded lower_fill)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)

variable {l : LanguageDef.Source} {O : Type} [DecidableEq O] {outer sort : TypeExpr}
local instance publicationTreeEq : DecidableEq Tree := Interchange.Ground.structuralEq

/-- On the selected live object, taking and replacing the focus has exactly
one possible physical result. A denied grant produces no alternative. -/
theorem issue_at_reads (table : List Nat) (ctx : BindingContext (ObjectFamily l) ([],sort) ([],outer))
    (red made : Term (ObjectFamily l) [] sort) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) (live : o ∈ store.live) (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = coded (headsWith l [] table) (fillContext ctx red))
    (reads : List (EvaluationReadReplacement.Read O))
    (active : EvaluationReadReplacement.ValidReads store (o,EvaluationScopedRootRule.physicalPath (headsWith l [] table) ctx) reads) :
    let hc := headsWith l [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    let old := coded hc red
    let newVal := coded hc made
    EvaluationReadReplacement.issue? store k can addr old newVal reads =
      if can (.put addr newVal) then some (Interchange.state () (k ++ EvaluationReadReplacement.observations old reads)
        {store with label := Function.update store.label o (coded hc (fillContext ctx made))}) else none := by
  dsimp only
  let hc := headsWith l [] table
  have observed : part? (store.label o) (EvaluationScopedRootRule.physicalPath hc ctx) = some (coded hc red) := by
    rw [label]; exact EvaluationScopedRootRule.see_fill hc ctx red
  have edit : Edit (store.label o) (EvaluationScopedRootRule.physicalPath hc ctx)
      (coded hc made) (coded hc (fillContext ctx made)) := by
    rw [label]; unfold coded; rw [←lower_fill,←lower_fill]; exact BinderHeap.edit_exact ..
  split
  · rename_i grant
    exact EvaluationReadReplacement.commit_iff.mpr ⟨live,observed,valid,active,grant,_,edit,rfl⟩
  · rename_i denied
    apply Option.eq_none_iff_forall_not_mem.mpr
    intro next produced
    exact denied (EvaluationReadReplacement.commit_iff.mp produced).2.2.2.2.1

theorem issue_at (table : List Nat) (ctx : BindingContext (ObjectFamily l) ([],sort) ([],outer))
    (red made : Term (ObjectFamily l) [] sort) (store : Store O) (o : O) (k : EquationStore Tree)
    (can : Write O → Bool) (live : o ∈ store.live) (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = coded (headsWith l [] table) (fillContext ctx red)) :
    let hc := headsWith l [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    let old := coded hc red
    let newVal := coded hc made
    issueLiteral? store k can addr old newVal =
      if can (.put addr newVal) then some (Interchange.state () (k ++ [(old,old)])
        {store with label := Function.update store.label o (coded hc (fillContext ctx made))}) else none := by
  simpa only [issueLiteral?,EvaluationReadReplacement.observations,List.map_nil,List.map_cons] using
    issue_at_reads table ctx red made store o k can live valid label [] (by simp [EvaluationReadReplacement.ValidReads])

theorem read_publication_word (table : List Nat) (obj : Term (signatureOf l) [] outer) (path : Path)
    (ctx : BindingContext (ObjectFamily l) ([],sort) ([],outer)) (red : Term (ObjectFamily l) [] sort)
    (cut : PartTransfer.atAs? (toFamily (embed obj)) path ([],sort) = some (ctx,red))
    (j : Nat) (targets : Pattern → List (Term (signatureOf l) [] sort)) (focus : Pattern) (selected : readObject red = focus)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (live : o ∈ store.live)
    (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = EvaluationAuthoredScopedRule.WorldObjects.tree table obj)
    (ports : List Path) (proper : ∀ p ∈ ports, p ≠ []) :
    let hc := headsWith l [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    (publishTargets j sort targets table obj path focus store o k can ports).map Hit.answer =
      if (captureReads table o addr.2 red ports).isSome then
      (targets focus).filterMap fun t =>
        let made : Term (ObjectFamily l) [] sort := toFamily (embed t)
        if can (.put addr (coded hc made)) then some (readObject (fillContext ctx made)) else none
      else [] := by
  have origin : store.label o = coded (headsWith l [] table) (fillContext ctx red) := by
    rw [PartTransfer.checked_readback _ _ _ cut]; exact label
  dsimp only
  cases found : captureReads table o (EvaluationScopedRootRule.physicalPath (headsWith l [] table) ctx) red ports with
  | none => simp [publishTargets,label,cut,selected,found]
  | some reads =>
    have active := captureReads_valid table o ctx red ports proper store live origin found
    simp only [publishTargets,label,ne_eq,not_true_eq_false,ite_false,cut,selected,found,Option.isSome_some,
      ite_true,Id.run,pure,List.map_filterMap]
    apply List.filterMap_congr
    intro t _
    rw [issue_at_reads table ctx red (toFamily (embed t)) store o k can live valid origin reads active]
    split <;> rfl

theorem publication_word (table : List Nat) (obj : Term (signatureOf l) [] outer) (path : Path)
    (ctx : BindingContext (ObjectFamily l) ([],sort) ([],outer)) (red : Term (ObjectFamily l) [] sort)
    (cut : PartTransfer.atAs? (toFamily (embed obj)) path ([],sort) = some (ctx,red))
    (j : Nat) (targets : Pattern → List (Term (signatureOf l) [] sort)) (focus : Pattern) (selected : readObject red = focus)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (live : o ∈ store.live)
    (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = EvaluationAuthoredScopedRule.WorldObjects.tree table obj) :
    let hc := headsWith l [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    (publishTargets j sort targets table obj path focus store o k can).map Hit.answer =
      (targets focus).filterMap fun t =>
        let made : Term (ObjectFamily l) [] sort := toFamily (embed t)
        if can (.put addr (coded hc made)) then some (readObject (fillContext ctx made)) else none := by
  simpa [captureReads] using read_publication_word table obj path ctx red cut j targets focus selected store o k can live valid label [] (by simp)

abbrev Compiled.language (p : Compiled) := EvaluationAuthoredScopedRule.effective p.machine.language

/-- The source row chosen by the compiler supplies the matcher and replacement.
At a sorted cut the observable word is the original reduct word, reified at
the firing sort, filtered by each actual write grant and plugged back. -/
theorem row_raw_word (program : Compiled) {j : Fin program.language.rewrites.length} {p : Plan program.language j sort}
    (entry : (⟨j,sort,p⟩ : Row program.language) ∈ program.rows) (direct : p.route ≠ .scoped) (quiet : p.route ≠ .stepPremises)
    (table : List Nat) (obj : Term (signatureOf program.language) [] outer) (path : Path)
    (ctx : BindingContext (ObjectFamily program.language) ([],sort) ([],outer)) (red : Term (ObjectFamily program.language) [] sort)
    (cut : PartTransfer.atAs? (toFamily (embed obj)) path ([],sort) = some (ctx,red))
    (focus : Pattern) (selected : readObject red = focus)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (live : o ∈ store.live)
    (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = EvaluationAuthoredScopedRule.WorldObjects.tree table obj) :
    let hc := headsWith program.language [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    let r := program.language.rewrites.get j
    let word := (ReferenceStep.matchRule r focus).filterMap (ReferenceStep.ruleReduct? r)
    ((Row.mk j sort p).atObject table obj path focus store o k can).map Hit.answer =
      if (captureReads table o addr.2 red p.capturePorts).isSome then
      (word.filterMap (EvaluationAuthoredScopedRule.WorldObjects.object? program.language sort)).filterMap fun t =>
        let made : Term (ObjectFamily program.language) [] sort := toFamily (embed t)
        if can (.put addr (coded hc made)) then some (readObject (fillContext ctx made)) else none
      else [] := by
  have built : prepare program.language j sort = .ok p := program.row_origin entry
  dsimp only
  cases p with
  | «scoped» c => exact (direct rfl).elim
  | stepPremises _ _ => exact (quiet rfl).elim
  | literal a b =>
    simp only [Row.atObject,Plan.capturePorts,captureReads,List.mapM_nil,Option.pure_def,Option.isSome_some,ite_true]
    rw [publication_word table obj path ctx red cut _ _ focus selected store o k can live valid label,
      literal_word built focus]
  | firstOrder a b =>
    simp only [Row.atObject,Plan.capturePorts,captureReads,List.mapM_nil,Option.pure_def,Option.isSome_some,ite_true]
    rw [publication_word table obj path ctx red cut _ _ focus selected store o k can live valid label,
      constructor_word built focus]

  | captureSubstitution a b ports =>
    have approved := (placement_origin built).2.1
    have proper := (captures_iff _ _).mp approved
    simp only [Row.atObject,Plan.capturePorts]
    rw [read_publication_word table obj path ctx red cut _ _ focus selected store o k can live valid label ports proper.2.2.2.2.1,
      capture_word built focus]
    rfl

/-- The order and proof of every nested guest reply survive the grant check
and the actual in-place publication. The right side consults the independent
source premises at their structurally sufficient depth. -/
theorem recursive_publication_word (program : Compiled) (env : Engine.RelationEnv)
    {j : Fin program.language.rewrites.length} {qs code}
    (entry : (⟨j,sort,.stepPremises qs code⟩ : Row program.language) ∈ program.rows)
    (table : List Nat) (obj : Term (signatureOf program.language) [] outer) (path : Path)
    (ctx : BindingContext (ObjectFamily program.language) ([],sort) ([],outer)) (red : Term (ObjectFamily program.language) [] sort)
    (cut : PartTransfer.atAs? (toFamily (embed obj)) path ([],sort) = some (ctx,red))
    (focus : Pattern) (selected : readObject red = focus)
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (live : o ∈ store.live)
    (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = EvaluationAuthoredScopedRule.WorldObjects.tree table obj) :
    let l := program.language
    let r := l.rewrites.get j
    let hc := headsWith l [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    let depth := ScopedElaboration.SchemaElaboration.sourceHeight focus - 1
    let reference := (ReferenceStep.matchRule r focus).flatMap fun initial =>
      (ReferenceStep.premisesAtUsing env l (ReferenceStep.stepsAt env l depth) (ReferenceStep.captureSites r) initial r.premises).filterMap fun entry =>
        (ReferenceStep.ruleReduct? r entry.2).map fun t => (ReferenceStep.Witness.rule j initial entry.1,t)
    ((Row.mk j sort (.stepPremises qs code)).atObject table obj path focus store o k can).map (fun h => (h.derivation,h.answer)) =
      reference.flatMap fun (w,term) =>
        (((EvaluationAuthoredScopedRule.WorldObjects.object? l sort term).toList.filterMap fun t =>
          let made : Term (ObjectFamily l) [] sort := toFamily (embed t)
          if can (.put addr (coded hc made)) then some (readObject (fillContext ctx made)) else none)).map (fun a => (some w,a)) := by
  obtain ⟨checked,rfl⟩ := (placement_origin (program.row_origin entry)).2
  dsimp only [Row.atObject]
  rw [EvaluationPremiseMachine.clause_word _ env program.guest_admitted _ _ checked]
  rw [List.map_flatMap]
  apply List.flatMap_congr
  rintro ⟨w,candidate⟩ _
  have published := publication_word table obj path ctx red cut j
    (fun _ => (EvaluationAuthoredScopedRule.WorldObjects.object? program.language sort candidate).toList)
    focus selected store o k can live valid label
  simpa only [List.map_map,Function.comp_def] using congrArg (List.map (fun v => (some w,v))) published

/-- On every typed instance of the source left side, capture-port discovery
is total. The only filters on the reference reduct word are output reification
and actual write authority. The proof applies to any number of captured names. -/
theorem instantiated_capture_word (program : Compiled) {j : Fin program.language.rewrites.length}
    {a : ScopedElaboration.SchemaElaboration.AuthoredSchema program.language j .left sort}
    {b : ScopedElaboration.SchemaElaboration.AuthoredOutputSchema program.language j .right sort} {ports}
    (entry : (⟨j,sort,.captureSubstitution a b ports⟩ : Row program.language) ∈ program.rows)
    (bodies : EvaluationCapturePaths.Body (signatureOf program.language)
      (ScopedElaboration.metaArities (program.language.rewrites.get j) a.spec))
    (table : List Nat) (obj : Term (signatureOf program.language) [] outer) (path : Path)
    (ctx : BindingContext (ObjectFamily program.language) ([],sort) ([],outer))
    (cut : PartTransfer.atAs? (toFamily (embed obj)) path ([],sort) =
      some (ctx,toFamily (embed (instantiate bodies a.compiled.term))))
    (store : Store O) (o : O) (k : EquationStore Tree) (can : Write O → Bool) (live : o ∈ store.live)
    (valid : EvaluationAuthoredScopedRule.consistent? k = true)
    (label : store.label o = EvaluationAuthoredScopedRule.WorldObjects.tree table obj) :
    let hc := headsWith program.language [] table
    let addr := (o,EvaluationScopedRootRule.physicalPath hc ctx)
    let r := program.language.rewrites.get j
    let focus := erase (instantiate bodies a.compiled.term)
    let word := (ReferenceStep.matchRule r focus).filterMap (ReferenceStep.ruleReduct? r)
    ((Row.mk j sort (.captureSubstitution a b ports)).atObject table obj path focus store o k can).map Hit.answer =
      (word.filterMap (EvaluationAuthoredScopedRule.WorldObjects.object? program.language sort)).filterMap fun t =>
        let made : Term (ObjectFamily program.language) [] sort := toFamily (embed t)
        if can (.put addr (coded hc made)) then some (readObject (fillContext ctx made)) else none := by
  have identified := (placement_origin (program.row_origin entry)).2.2.1
  obtain rfl : ports = inputPorts a := identified
  have exists_ := captureReads_instance a bodies table o (EvaluationScopedRootRule.physicalPath (headsWith program.language [] table) ctx)
  simpa only [Plan.capturePorts,exists_,ite_true] using
    row_raw_word program entry (by intro eq; cases eq) (by intro eq; cases eq) table obj path ctx _ cut _ (readObject_embed _) store o k can live valid label

end Mettapedia.GSLT.Compilation.EvaluationAddressedClauses
