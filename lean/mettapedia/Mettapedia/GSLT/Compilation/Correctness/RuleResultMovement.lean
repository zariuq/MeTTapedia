module

public import Mettapedia.GSLT.Compilation.Correctness.DirectResultBuild
public import Mettapedia.GSLT.Compilation.Correctness.RequestInputs
public import Mettapedia.OSLF.Syntax.PatternMetasubstitution

/-!
# Direct movement of a compiled rule result

The first occurrence in a rule need not be on the left. The addresses
here include the origins of arguments and replies. A computed use sees
the final values of its arguments before the passage is compared.

A positive test justifies moving the bindings directly, including any
failure when a value would escape. Keeping every capture is a further
sufficient condition for erasure into the intrinsic binding signature.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResultDependencies

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep OccurrenceDependencies
open ScopedPatterns ScopedPremiseCorrespondence

variable (r : RewriteRule) (b : RuleBindingSpec) (bs : Bindings)

def storedRoute : Annotate Passage :=
  let sites := Inputs.schematic.sites r
  fun x path d => declared (application r b sites x path d) (support (depths sites) bs)

def routeOf : Annotate Passage :=
  if computedResult r b then produced (outputFrame r b) bs else storedRoute r b bs

theorem readsStored :
    Reads bs (storedRoute r b bs) (application r b (Inputs.schematic.sites r))
      (fun op => op.resolve (support (depths (Inputs.schematic.sites r)) bs) bs) :=
  declared_at r b _ bs

theorem readsComputed :
    Reads bs (produced (outputFrame r b) bs) (produceAt (outputFrame r b)) (readFinal bs) :=
  computed_at _ bs

def eligible : Bool :=
  match r.bindings with
  | none => true
  | some spec => check (Inputs.schematic.sites r) bs (routeOf r spec bs) r.right

theorem emit_direct (ok : eligible r bs) :
    emit (RequestInputs.result .schematic r) bs =
      applyBindingsMoved? (Inputs.schematic.sites r) bs 0 r.right := by
  cases decl : r.bindings with
  | none => simp only [RequestInputs.result, decl, emit, build_moved]
  | some spec =>
    cases h : computedResult r spec <;>
      simp only [eligible, RequestInputs.result, decl, routeOf, h, Bool.false_eq_true,
        ite_false, ite_true, emit, useApplications] at ok ⊢
    · exact direct (readsStored r spec bs) ok
    · exact direct (readsComputed r spec bs) ok

theorem reduct_direct (ok : eligible r bs) :
    ruleReduct? r bs .schematic = applyBindingsMoved? (Inputs.schematic.sites r) bs 0 r.right := by
  rw [← RequestInputs.emit_result, emit_direct r bs ok]

/-- Every entry of a translated language, at the end of its ordered premises. -/
theorem compiled_direct (env : Engine.RelationEnv) (lang : LanguageDef.Source) (i : Fin lang.rewrites.length)
    (ok : eligible (lang.rewrites.get i) bs) :
    emit ((RequestInputs.translate .schematic env lang).rules.get i).right bs =
      applyBindingsMoved? (Inputs.schematic.sites (lang.rewrites.get i)) bs 0
        (lang.rewrites.get i).right := by
  rw [RequestInputs.rule_at]
  exact emit_direct _ _ ok

theorem reduct_inward (ok : eligible r bs)
    (inward : keepsCaptures (Inputs.schematic.sites r) r.right) :
    ruleReduct? r bs .schematic = some (applyBindingsScoped (Inputs.schematic.sites r) bs 0 r.right) := by
  rw [reduct_direct r bs ok, applyBindingsMoved?_of_keepsCaptures inward]

open Mettapedia.OSLF.Binding PatternPresentation PatternMetasubstitution

/-- Under a decoding of the rule, the actual computed reduct is erased
contextual instantiation. The ambient context can be open. -/
theorem reduct_erases (ok : eligible r bs)
    (inward : keepsCaptures (Inputs.schematic.sites r) r.right)
    {M : List (MetaArity patSig)} {Γ : Ctx patSig}
    {body : ContextualAssignment patSig M Γ} {metaOf : String → Option (Fin M.length)}
    {restOf : String → Option (CollType × List (Fin M.length))}
    (rep : Represents (Inputs.schematic.sites r) bs body metaOf restOf)
    {t : Term (withMetas patSig M) [] PatSrt.pat}
    (decoded : decode metaOf restOf [] r.right = some t) :
    ruleReduct? r bs .schematic =
      some (erase (ContextualAssignment.instantiate body (fun _ v => Term.var v)
        (fun _ (v : Var ([] : Ctx patSig) _) => nomatch v) t)) := by
  rw [reduct_inward r bs ok inward]
  exact congrArg some (applyBindingsScoped_root rep decoded)

end Mettapedia.GSLT.Compilation.Correctness.ResultDependencies
