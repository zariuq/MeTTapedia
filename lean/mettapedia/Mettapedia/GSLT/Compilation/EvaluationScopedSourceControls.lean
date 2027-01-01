module

public import Mettapedia.GSLT.Compilation.EvaluationScopedSourceSites
public import Mettapedia.GSLT.Compilation.EvaluationCompoundUse
public import Mettapedia.GSLT.Compilation.EvaluationBlockProvenance
public import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration
meta import Mettapedia.GSLT.Compilation.EvaluationScopedSource
meta import Mettapedia.GSLT.Compilation.EvaluationCompoundUse
meta import Mettapedia.GSLT.Compilation.EvaluationBlockProvenance
meta import Mettapedia.GSLT.LanguageDef.ModuleSource.CheckedViews
meta import Mettapedia.GSLT.LanguageDef.ScopedBindingElaboration

@[expose] public section

/-! # Authored permutation and constructed occurrence arguments

The named exchange is read from its source file. Explicit variants are
module values using the same reader and selection policy, including the
structured dependency terms which the current surface printer omits.
-/
set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationScopedSource.Controls
open Mettapedia.OSLF.MeTTaIL
open Syntax DerivedContexts
open GeneralTypedSites (contextAddress)
open LanguageDef.ModuleSource
open EvaluationMachineLowering
open EvaluationMachineLowering.BindingSource.CompoundUse (language namePair)

abbrev exchange := DeclaredRewriteRuleControls.PermutingRule.module
def exchangeShape (name : String) : OneHoleContext :=
  .apply name [] (.apply "Nu" [] (.lambda none (.apply "Nu" [] (.lambda none .hole) [])) []) []

def swapped : Shape := ⟨"p",.base "Proc",[.base "Name",.base "Name"],exchangeShape "Start",exchangeShape "Result",
  [0,1],[.bvar 1,.bvar 0]⟩

private def observed (m : Module) (i := 0) : Option Shape :=
  ((read? [] m i).toOption.join).map Prod.snd

protected def program (l : LanguageDef.Source) (f : RewriteRule → RewriteRule) : Module :=
  EvaluationMachineLowering.BlockProvenance.program "ScopedSource" "Guest" l.types l.terms (l.rewrites.map f)

open Controls (program)

def compound := program language id
def constructed : Shape := {swapped with arguments := [namePair (.bvar 0) (.bvar 1),.bvar 0]}

open scoped LanguageDef.ModuleSource.ComputedViews
open EvaluationMachineLowering.BindingSource.MixedForwardControls (guest guest_read)

private theorem projected (m : Module) :
    (ModuleProgram.read [] m).toOption.map (fun e => e.language.eraseBinderMetadata) =
    (elaborate [] m).toOption.map LanguageDef.Source.eraseBinderMetadata := by
  unfold elaborate
  rw [←ModuleProgram.read_total]
  cases ModuleProgram.read [] m <;> rfl

private theorem observed_at {m : Module} {l : LanguageDef.Source} (i : Nat)
    (source : (elaborate [] m).toOption.map LanguageDef.Source.eraseBinderMetadata = some l) :
    observed m i = l.rewrites[i]?.bind (extract? l) := by
  have actual := (projected m).trans source
  cases h : ModuleProgram.read [] m with
  | error err => simp [h,Except.toOption] at actual
  | ok e =>
    obtain rfl : e.language.eraseBinderMetadata = l := by simpa [h,Except.toOption] using actual
    simp [observed,read?,h,bind,Except.bind,pure,Except.pure,Except.toOption]

private def compoundRows : LanguageDef.Source := module_language_view% ((withEntry [] compound CheckedViews.rows).toOption)
private def compoundLanguage : LanguageDef.Source := module_language_view% ((CheckedViews.readOutput compoundRows).map Prod.fst)

set_option maxHeartbeats 1600000 in
private theorem compound_rows : (withEntry [] compound CheckedViews.rows).toOption = some compoundRows := by decide_cbv

set_option maxHeartbeats 1600000 in
private theorem compound_infers : CheckedViews.readOutput compoundRows = some (compoundLanguage,[]) := by decide_cbv

set_option maxHeartbeats 1000000 in
private theorem exchange_fields : guest.rewrites[0]?.bind (extract? guest) = some swapped := by decide_cbv

set_option maxHeartbeats 1000000 in
private theorem compound_fields : compoundLanguage.eraseBinderMetadata.rewrites[0]?.bind (extract? compoundLanguage.eraseBinderMetadata) =
    some constructed := by decide_cbv

private theorem selected {m : Module} {q : Shape} (seen : observed m = some q) :
    ∃ r, read? [] m 0 = .ok (some (r,q)) := by
  cases h : read? [] m 0 with
  | error err => simp [observed,h,Except.toOption] at seen
  | ok opt => cases opt with
    | none => simp [observed,h,Except.toOption] at seen
    | some pair =>
      obtain ⟨r,q'⟩ := pair
      obtain rfl : q' = q := by simpa [observed,h,Except.toOption] using seen
      exact ⟨r,rfl⟩

/-- Both the named permutation and the explicitly structured application
are produced by the public entry, with the original capture order. -/
theorem authored_witnesses :
    (∃ r, read? [] exchange 0 = .ok (some (r,swapped))) ∧
    (∃ r, read? [] compound 0 = .ok (some (r,constructed))) := by
  refine ⟨selected ((observed_at 0 guest_read).trans exchange_fields),?_⟩
  have cmp := (CheckedViews.of_rows compound_rows compound_infers).1
  have projected := congrArg (Option.map LanguageDef.Source.eraseBinderMetadata) cmp
  exact selected ((observed_at 0 projected).trans compound_fields)

#print axioms authored_witnesses

private def replacing (site : RulePatternSite) (args : List Pattern) (r : RewriteRule) : RewriteRule :=
  {r with bindings := r.bindings.map fun d => {d with occurrences := d.occurrences.map fun u =>
    if u.site = site then {u with arguments := args} else u}}

private def omitted (r : RewriteRule) : RewriteRule :=
  {r with bindings := r.bindings.map fun d => {d with occurrences := d.occurrences.filter (·.site != .right)}}

private def emptyDeps (r : RewriteRule) : RewriteRule := {r with bindings := some ⟨[("p",[])],[]⟩}

private def controls : Option (List Bool) := do
  let (_,named) ← (read? [] exchange 0).toOption.join
  let (_,term) ← (read? [] compound 0).toOption.join
  let absent := program language omitted
  let compoundLeft := program language (replacing .left [namePair (.bvar 0) (.bvar 1),.bvar 0])
  let repeated := program language (replacing .left [.bvar 0,.bvar 0])
  let weak := program language emptyDeps
  let emptyShape := {constructed with dependencies := [],capture := [],arguments := []}
  return [named == swapped,term == constructed,contextAddress named.left == [0,0,0,0,0],
    contextAddress named.right == [0,0,0,0,0],
    (ModuleProgram.read [] absent).toOption.isSome,(read? [] absent 0).toOption == some none,
    (ModuleProgram.read [] compoundLeft).toOption.isSome,(read? [] compoundLeft 0).toOption == some none,
    (ModuleProgram.read [] repeated).toOption.isSome,(read? [] repeated 0).toOption == some none,
    observed weak == some emptyShape,(read? [] exchange 1).toOption == some none]

private def silent := Pattern.apply "Silent" []
private def fork (l r : Pattern) := Pattern.apply "Fork" [l,r]
private def extended := {language with terms := language.terms ++
  [constructorRow "Silent" "Proc" [],constructorRow "Fork" "Proc" [baseParam "a" "Proc",baseParam "b" "Proc"]]}

private def siblings (r : RewriteRule) : RewriteRule :=
  {r with left := fork silent r.left,right := fork r.right silent,bindings := r.bindings.map fun d =>
    {d with occurrences := d.occurrences.map fun u => {u with path := (if u.site = .left then 1 else 0) :: u.path}}}

private def duplicateAt (site : RulePatternSite) (r : RewriteRule) : RewriteRule :=
  {r with
    left := if site = .left then fork r.left r.left else r.left
    right := if site = .right then fork r.right r.right else r.right
    bindings := r.bindings.map fun d => {d with occurrences := d.occurrences.flatMap fun u =>
      if u.site = site then [{u with path := 0 :: u.path},{u with path := 1 :: u.path}] else [u]}}

private def contextChecks : Option (List Bool) := do
  let (_,single) ← (read? [] (program extended siblings) 0).toOption.join
  let lhs ← (read? [] (program extended (duplicateAt .left)) 0).toOption
  let rhs ← (read? [] (program extended (duplicateAt .right)) 0).toOption
  return [single.left == .apply "Fork" [silent] constructed.left [],
    single.right == .apply "Fork" [] constructed.right [silent],
    contextAddress single.left == 1 :: contextAddress constructed.left,
    contextAddress single.right == 0 :: contextAddress constructed.right,
    lhs.isNone,rhs.isNone]

#guard contextChecks == some (List.replicate 6 true)

/-- The syntax extractor retains locally closed terms supplied to a use.
The sort-indexed output reader separately checks their declared sorts. -/
private def typedPorts (m : Module) : Option (List Bool) := do
  let e ← (ModuleProgram.read [] m).toOption
  let l := e.language.eraseBinderMetadata
  if h : 0 < l.rewrites.length then
    let i : Fin l.rewrites.length := ⟨0,h⟩
    return [(extract? l l.rewrites[i]).isSome,
      (LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.elaborateAuthoredSchema? l i .left (.base "Proc")).isSome,
      (LanguageDef.BindingSyntax.ScopedElaboration.SchemaElaboration.elaborateAuthoredOutput? l i .right (.base "Proc")).isSome]
  else none

private def badUse := program language (replacing .right [.apply "Out" [.bvar 0,.bvar 1],.bvar 0])
#guard typedPorts exchange == some [true,true,true]
#guard typedPorts compound == some [true,true,true]
#guard typedPorts badUse == some [true,true,false]

#guard controls == some (List.replicate 12 true)
end Mettapedia.GSLT.Compilation.EvaluationScopedSource.Controls
