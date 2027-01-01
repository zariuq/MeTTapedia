module

public import Mettapedia.GSLT.Compilation.RecursiveGuestPort
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepRuleViews

/-! # A recursive congruence at the evaluator's contraction port

For the rule `x → y ⊢ F(x) → G(y)`, invoking the installed Reduce row
retains the continuation and asks for precisely the original guest step on
`x`. The operational inventory check rules out competing control rows.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Unary
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep
open Mettapedia.OSLF.MeTTaIL.Match
open EvaluationMachineLowering EvaluationMachineLowering.Administration EvaluationMachineLowering.RootExecution

abbrev requested := Premise.congruence (.fvar "x") (.fvar "y")

def rule (head result : String) : RewriteRule :=
  { name := "", typeContext := [], premises := [requested],
    left := .apply head [.fvar "x"], right := .apply result [.fvar "y"] }

private def body (env : RelationEnv) (l : LanguageDef.Source) (r : RewriteRule) (s t : Pattern) :=
  ∃ initial, initial ∈ matchRule r s ∧ ∃ final,
    (∃ ws, Fixed.PremisesValid env l (captureSites r) initial r.premises ws final) ∧ ruleReduct? r final = some t

private theorem by_fields (env : RelationEnv) (l : LanguageDef.Source) {r p : RewriteRule}
    (same : operationalRow r = operationalRow p) (s t : Pattern) : body env l r s t ↔ body env l p s t := by
  have left := congrArg RewriteRule.left same
  have right := congrArg RewriteRule.right same
  have premises := congrArg RewriteRule.premises same
  have spec := congrArg RewriteRule.bindings same
  change r.left = p.left at left
  change r.right = p.right at right
  change r.premises = p.premises at premises
  change r.bindings = p.bindings at spec
  have sites : captureSites r = captureSites p := by simp [captureSites,left,premises]
  have reduct (b : Bindings) : ruleReduct? r b = ruleReduct? p b :=
    congrFun (ruleReduct?_congr left right sites spec) b
  simp only [body, matchRule_congr left right premises spec, reduct, premises, sites]

private theorem selected {l : LanguageDef.Source} (choose : RewriteRule → Bool) (wanted : RewriteRule)
    (checked : (l.rewrites.filter choose).map operationalRow = [operationalRow wanted])
    (env : RelationEnv) (s t : Pattern) (complete : ∀ r b, b ∈ matchRule r s → choose r = true) :
    Fixed.Step env l s t ↔ body env l wanted s t := by
  rw [Fixed.step_rule_iff]
  constructor
  · rintro ⟨index,r,found,instance_⟩
    obtain ⟨b,matched,rest⟩ := instance_
    have actual := List.mem_map_of_mem (f := operationalRow) (List.mem_filter.mpr ⟨List.mem_of_getElem? found,complete r b matched⟩)
    rw [checked,List.mem_singleton] at actual
    exact (by_fields env l actual s t).mp ⟨b,matched,rest⟩
  · intro step
    have present : operationalRow wanted ∈ (l.rewrites.filter choose).map operationalRow := by simp [checked]
    obtain ⟨r,ok,same⟩ := List.mem_map.mp present
    obtain ⟨i,found⟩ := List.mem_iff_getElem?.mp (List.mem_filter.mp ok).1
    exact ⟨i,r,found,(by_fields env l same s t).mpr step⟩

private theorem one_premise (env : RelationEnv) (l : LanguageDef.Source) (sites : Pattern) (b : Bindings)
    (x : Pattern) (read : applyBindings b (.fvar "x") = x)
    (fresh : b.find? (·.1 == "y") = none) (final : Bindings) :
    (∃ ws, Fixed.PremisesValid env l sites b [requested] ws final) ↔
      ∃ y, Fixed.Step env l x y ∧ final = ("y",y)::b := by
  rw [Fixed.premises_cons_iff]
  simp only [Fixed.premises_nil_iff,exists_eq_right]
  rw [Fixed.congruence_iff]
  have here := instantiate_source sites b (premise := .congruence (.fvar "x") (.fvar "y")) rfl rfl
  simp [here,read,matchPattern,mergeBindings,fresh]
  grind

/-- The source rule lookup, allowing arbitrary names and inferred type contexts. -/
def checkRoot (l : LanguageDef.Source) (name head result : String) :=
  (l.rewrites.filter (fun r => possibleHead head r.left)).map operationalRow ==
    [operationalRow {rule head result with name := name}]

theorem guest_root (l : LanguageDef.Source) (name head result : String) (checked : checkRoot l name head result = true)
    (env : RelationEnv) (x out : Pattern) :
    Fixed.Step env l (.apply head [x]) out ↔ ∃ y, Fixed.Step env l x y ∧ out = .apply result [y] := by
  let r := { rule head result with name := name }
  let b : Bindings := [("x",x)]
  have matcher : matchRule r (.apply head [x]) = [b] := by
    rw [matchRule_eq_matchPattern (leftByCapture_of_binderFree (by rfl) (by rfl))]
    simp [r,b,rule,matchPattern,matchArgs,mergeBindings]
  have rhs (y : Pattern) : ruleReduct? r (("y",y)::b) = some (.apply result [y]) := by
    rw [ruleReduct?_of_undeclared (by rfl) (by rfl),applyBindingsScoped_zero_of_binderFree _ _ _ (by rfl)]
    simp [r,b,rule,applyBindings]
  rw [selected (fun r => possibleHead head r.left) r (eq_of_beq checked) env _ out (fun _ _ h => possibleHead_of_matchRule h)]
  simp only [body,matcher,List.mem_singleton,exists_eq_left]
  change (∃ final, (∃ ws, Fixed.PremisesValid env l (captureSites r) b [requested] ws final) ∧ ruleReduct? r final = some out) ↔ _
  have pass := one_premise env l (captureSites r) b x (by simp [b,applyBindings]) (by simp [b])
  constructor
  · rintro ⟨final,proof,built⟩
    obtain ⟨y,child,rfl⟩ := (pass final).mp proof
    exact ⟨y,child,Option.some.inj (built.symm.trans (rhs y))⟩
  · rintro ⟨y,child,rfl⟩
    exact ⟨_,(pass _).mpr ⟨y,child,rfl⟩,rhs y⟩

def wrapped (n : Layout) (sort head result : String) (index : Nat) :=
  contractionRule n (rule head result) index sort (n.wrapperName (rule head result))

abbrev choose (n : Layout) (sort head : String) (r : RewriteRule) :=
  (ControlShape.first (n.reduce sort) head).admits r.left

/-- The wrapped guest rule uses every value where it captures it when its continuation name is fresh. -/
private theorem wrapped_keepsCaptures (n : Layout) (sort head result : String) (index : Nat)
    (hx : n.wrapperName (rule head result) ≠ "x") (hy : n.wrapperName (rule head result) ≠ "y") :
    keepsCaptures (captureSites (wrapped n sort head result index)) (wrapped n sort head result index).right = true := by
  unfold wrapped
  generalize n.wrapperName (rule head result) = key at hx hy ⊢
  simp [keepsCaptures, contractionRule, wrapRule, rule, captureSites, captureSitesOf, premiseSites,
    stepDepth, inPlaceDepth, captureDepth, captureDepthList,
    Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrences,
    Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.spineOccurrencesList, hy, Ne.symm hx]

/-- Compare the operational fields of all compatible installed rows, in source order. -/
def checkPort (n : Layout) (l : LanguageDef.Source) (sort head result : String) (i : Nat) :=
  (l.rewrites.filter (choose n sort head)).map operationalRow == [operationalRow (wrapped n sort head result i)]

theorem contraction {a : Alphabet} {guest target : LanguageDef.Source} (isolated : check a guest target = true)
    (n : Layout) (sort head result : String) (i : Nat) (port : checkPort n target sort head result i = true)
    (env : RelationEnv) (x k output : Pattern) (ground : Ground a x) :
    Fixed.Step env target (.apply (n.reduce sort) [.apply head [x],k]) output ↔
      ∃ y, Fixed.Step env guest x y ∧ output = .apply (n.eval sort) [.apply result [y],k] := by
  let r := wrapped n sort head result i
  let key := n.wrapperName (rule head result)
  have fresh := n.wrapperName_fresh (rule head result)
  have hx : key ≠ "x" := by intro eq; apply fresh; change key ∈ _; rw [eq]; simp [ruleNames,rule,Pattern.freeFvarNames,Pattern.freeFvarNamesList]
  have hy : key ≠ "y" := by intro eq; apply fresh; change key ∈ _; rw [eq]; simp [ruleNames,rule,Pattern.freeFvarNames,Pattern.freeFvarNamesList]
  let b : Bindings := [(key,k),("x",x)]
  have matcher : matchRule r (.apply (n.reduce sort) [.apply head [x],k]) = [b] := by
    rw [matchRule_eq_matchPattern (leftByCapture_of_binderFree (by rfl) (by rfl))]
    change matchPattern (.apply (n.reduce sort) [.apply head [.fvar "x"],.fvar key]) _ = _
    simp [b,matchPattern,matchArgs,mergeBindings,Ne.symm hx]
  have rhs (y : Pattern) : ruleReduct? r (("y",y)::b) = some (.apply (n.eval sort) [.apply result [y],k]) := by
    rw [ruleReduct?_of_undeclared (by rfl) (wrapped_keepsCaptures n sort head result i hx hy),
      applyBindingsScoped_zero_of_binderFree _ _ _ (by rfl)]
    change some (applyBindings (("y",y)::b) (.apply (n.eval sort) [.apply result [.fvar "y"],.fvar key])) = _
    simp [b,applyBindings,Ne.symm hy]
  change Fixed.Step env target ((ControlShape.first (n.reduce sort) head).input [x] k) output ↔ _
  rw [selected (choose n sort head) r (eq_of_beq port) env _ output (fun row _ hit => ControlShape.admits_of_match (.first (n.reduce sort) head) row [x] k hit)]
  simp only [body,ControlShape.input,matcher,List.mem_singleton,exists_eq_left]
  change (∃ final, (∃ ws, Fixed.PremisesValid env target (captureSites r) b [requested] ws final) ∧ ruleReduct? r final = some output) ↔ _
  have pass := one_premise env target (captureSites r) b x (by simp [b,applyBindings,hx]) (by simp [b,hy])
  constructor
  · rintro ⟨final,proof,built⟩
    obtain ⟨y,child,rfl⟩ := (pass final).mp proof
    exact ⟨y,(move isolated env ground).mp child,Option.some.inj (built.symm.trans (rhs y))⟩
  · rintro ⟨y,child,rfl⟩
    exact ⟨_,(pass _).mpr ⟨y,(move isolated env ground).mpr child,rfl⟩,rhs y⟩

open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Presentation.Schematic (SState)
open RuleSyntax.Machines (ReadsBag)
open NamesOnTheStep (Expr)
open LanguageDef.WellSorted (OpenPatternWellSorted FreeTypeContext)
open LanguageDef.SortedRewriting (ObjectTerm collectionFreeContexts sortedStep_preserves)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation
open EquationRules (placeRow moves)

/-- The wrapper returns to the same continuation on the actual installed
machine-state sort. Only the input needs a typing witness. -/
theorem physical_contraction {a : Alphabet} {guest : LanguageDef.Source} (out : DerivedEvaluator.Output)
    (backend : out.installed.backend = .uniform) (isolated : check a guest out.entry.language.eraseBinderMetadata = true)
    (free : out.entry.language.eraseBinderMetadata.isEquationFree = true)
    (sort head result : String) (i : Nat)
    (port : checkPort out.code.layout out.entry.language.eraseBinderMetadata sort head result i = true)
    (env : RelationEnv) (rows : out.entry.SortedRows env) (data : QueryPremises.DataRows env out.entry.language)
    (bound : List TypeExpr) (legal : bound ∈ collectionFreeContexts FreeTypeContext.empty)
    (x k : Pattern) (ground : Ground a x) {O : Type} [DecidableEq O] [Infinite O] (initial : SState O) (w : Expr)
    (well : OpenPatternWellSorted out.entry.language.eraseBinderMetadata FreeTypeContext.empty bound (.base out.code.sort)
      (.apply (out.code.layout.reduce sort) [.apply head [x],k]))
    (read : ReadsBag initial {current (placeRow bound (.base out.code.sort) (.apply (out.code.layout.reduce sort) [.apply head [x],k]))}) :
    (∃ finish table, DemandCommitTraces.Occurrences.Observed (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata)
        out.target.clauses moves initial [w] finish ∧ ReadsBag finish table ∧
        AtRow (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses w table) ↔
    ∃ y, Fixed.Step env guest x y ∧ w = placeRow bound (.base out.code.sort) (.apply (out.code.layout.eval sort) [.apply result [y],k]) := by
  have state := at_state out backend
  obtain ⟨loaded,checks,_⟩ := (ModuleProgram.compileAt_iff ..).mp state
  have same := Except.ok.inj (loaded.symm.trans out.read)
  rw [same] at checks
  have compiled := qualified backend _ (Bool.and_eq_true_iff.mp checks).2
  have emitted := ((ModuleProgram.compileAt_iff ..).mp compiled).2.2
  refine (one_commit (DemandRules.premiseRelations env out.entry.language.eraseBinderMetadata) out.target.clauses (EquationRules.clausesOf_spec emitted).2.2.2 initial read w).trans ?_
  let s : ObjectTerm out.entry.language.eraseBinderMetadata bound (.base out.code.sort) := ⟨_,well⟩
  have real := ModuleProgram.equationFree_move_rows compiled free env rows data bound legal s w
  refine real.trans ?_
  constructor
  · rintro ⟨t,wire,step⟩
    obtain ⟨y,child,target⟩ := (contraction isolated _ _ _ _ _ port env _ _ _ ground).mp step
    exact ⟨y,child,wire.trans (congrArg (placeRow bound (.base out.code.sort)) target)⟩
  · rintro ⟨y,child,rfl⟩
    have step := (contraction isolated _ _ _ _ _ port env _ k _ ground).mpr ⟨y,child,rfl⟩
    have typed := sortedStep_preserves ((ModuleProgram.referenceStep_iff_sorted compiled env rows bound legal well).mp step)
    exact ⟨⟨_,typed⟩,rfl,step⟩

end Mettapedia.GSLT.Compilation.RecursiveGuestLowering.Isolation.Unary
