module

public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsControls
public import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
public import Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows
public import Mettapedia.OSLF.MeTTaIL.ReferenceStepExecution
public import Mettapedia.OSLF.MeTTaIL.DeclaredReductControls
public import Mettapedia.OSLF.Syntax.RestrictionExchangeControls
public import Mettapedia.GSLT.Corpus.AmbientNu
public import Mettapedia.GSLT.Corpus.Pi
public import Mettapedia.GSLT.Corpus.Rholang
-- The kernel computes the fresh names and string tables of the authored fixture.
import all Init.Data.Repr
import all Init.Data.String.Basic
import all Init.Data.ToString.Basic

@[expose] public section

/-!
# Controls: scope extrusion, lifted inward and lowered outward

Scope extrusion `{ν.P, ...rest} = ν.{P, ...rest}` moves `rest` across a binder. The sorted theory reads each
orientation of an equation as a rule. The inward orientation captures `rest` outside the binder and uses it under it,
so the rule applier lifts its value across the binder, and it is typed at `Proc`; the outward orientation would move
`rest` out from under the binder, which the applier does not do, and it is typed nowhere. The term outside is related to
the one inside only as the inward instance read the other way, so a `rest` moves out only when it is in the image of the
lift: when it does not use the bound name, π's side condition `x ∉ fn(Q)`.

* **The theory, on a small presentation.** `Extrusion` has the processes `0`, soups, restrictions and `out n`. At the
  place of the body of a restriction `x`, the inward instance relates `{ν y. 0, out x}` to `ν y. {0, out x}`, where
  `out x` is `out #0` outside `ν y` and `out #1` under it (`inward_lifts_rest`). The unsorted instance lifts it alike
  (`unsorted_lifts_rest`): none leaves it `out #0`, the name `ν y` binds (`unsorted_never_captures`).
* **The compiler.** The compiled relation at that place relates the two terms both ways: the inward triple lifts `rest`
  (`extrusion_lifts`), and the outward direction is the triple's converse, which lowers it (`extrusion_lowers`).
* **The negative.** In `ν x. {0, out x}` the soup's `out x` uses the bound name. No sorted instance relates it either
  way at its place (`no_instance_from_bound`, `no_instance_to_bound`): matching outside a restriction finds nothing,
  the outward orientation has no typing (`extrusion_outward_untyped`), and the inward one never produces a `rest` that
  uses the bound name (`inward_produces_lifted`, `lift_avoids_bound`). So every compiled move from it keeps the
  restriction outermost (`extrusion_keeps_bound_name`).
* **The authored presentations.** π's `ScopeExtrusion` is typed inward only (`pi_orientations`), lifts `rest`
  (`pi_inward_lifts`), and moves out no `rest` that uses the bound name (`pi_outward_needs_freshness`). Mobile ambients'
  `AmbientBoundary` lifts the ambient's name `m` under the restriction (`ambient_boundary_lifts`), and Rholang's
  `NewReplCalc` lifts `Q`, which its condition `x # Q` allows to use every variable but `x` (`newRepl_lifts`). The
  reference relation reads each extrusion inward and never outward (`extrusions_read_inward`).
* **π's restriction exchange.** The equation carries the swap as a binding declaration
  (`piExchange_erased_sides`, `piExchange_coreDeclaration`). Its two nameless patterns agree.
  The named and core steps both exchange the arguments of the body
  (`piPresented_step_exchanges`, `piCore_step_exchanges`). Removing the declaration
  gives the identity (`piCore_capture_identity`). The reader rejects an incompatible
  declaration and a contradictory freshness condition. For scope extrusion it distinguishes
  a local binder from a free parameter, even when both are spelled `x0`.
* **π's sorted instances are reference instances.** π's canonical presentation and its core read the declared exchange
  as the sorted theory does: an admitted declaration in both orientations (`piCanonical_declaredEquationsRead`). Its orientations read by the ordinary matcher are aligned rules, so its sorted
  instances are reference instances, the inward extrusion among them (`pi_inward_reference`).
-/

set_option autoImplicit false
set_option maxRecDepth 16384

open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.Commands

open Mettapedia.OSLF.MeTTaIL.LanguageDefDSL in
Module Extrusion {
  Theory Restriction() {
    Types { Proc; Name; }
    Terms {
      Nil . |- "0" : Proc;
      Par . ps:HashBag(Proc) |- "{" ps.*sep("|") "}" : Proc;
      Nu . ^x.p:[Name -> Proc] |- "new" x "." p : Proc;
      Out . n:Name |- "out" n : Proc;
    }
    Equations {
      {(Nu ^.P), ...rest} == (Nu ^. {P, ...rest});
    }
  }
  theory Restriction()
}

namespace Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls

open Mettapedia.GSLT.Corpus (ambientNu ambientNuCanonical rholang rholangCanonical)

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile DeclaredEquationsRead OrientationsAligned
  orientationsAligned_of_check AuthoredEquation authoredEquation_of_sortedEquationInstance)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (Orientation orientedRule)
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRule_eq_syntactic)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (BinderScope SortedEquationInstance SortedEquationContextStep
  SortedDerivedInstance EquationInstance EquationInstanceAt representationCompatible_of_not_binder
  not_derivedInstance_apply derivedInstance_of_sorted)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (encode)
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (exchangeSource exchangedSource)
open DemandTransformation (Clause Derives)
open DemandRules (premiseRelations)
open EquationRules (clausesOf clausesOf_spec equationRelation placeRow)
open TypedEquations
open TypedEquationsControls (labelsOf labelsOf_supplied typesRedexesOn_of_ruleFree procSort nameSort)
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-- The evaluator of the controls' premises. -/
abbrev base : Mettapedia.OSLF.MeTTaIL.ContextualStep.BasePremiseEvaluator := engineBasePremises RelationEnv.empty

/-! ## What the inward orientation produces -/

/-- **A lift avoids the bound name**: no lifted term is a constructor whose first argument is the innermost bound
index. -/
theorem lift_avoids_bound (element : Pattern) (label : String) (arguments : List Pattern) :
    liftBVars 0 1 element ≠ .apply label (.bvar 0 :: arguments) := by
  intro same
  cases element with
  | apply elementLabel elementArguments =>
      simp only [liftBVars, liftBVarsList_eq_map, Pattern.apply.injEq] at same
      obtain ⟨-, mapped⟩ := same
      rcases elementArguments with _ | ⟨argument, _⟩
      · simp at mapped
      · simp only [List.map_cons, List.cons.injEq] at mapped
        cases argument <;> simp [liftBVars] at mapped
  | _ => simp [liftBVars] at same

/-- **The inward orientation of scope extrusion lifts what it moves under the restriction**: for a rule matching
`{nu(^.P), ...rest}` and producing `nu(^.{P, ...rest})`, the soup it produces under the restriction is the value of `P`
and then the elements of `rest`, each lifted across the restriction. -/
theorem inward_produces_lifted {language : LanguageDef.Source} {rule : RewriteRule} {nu : String}
    (left : rule.left = .collection .hashBag [.apply nu [.lambda none (.fvar "P")]] (some "rest"))
    (right : rule.right = .apply nu [.lambda none (.collection .hashBag [.fvar "P"] (some "rest"))])
    {final : Bindings} {elements : List Pattern}
    (applied : applyBindingsForRule language rule final = .apply nu [.lambda none (.collection .hashBag elements none)]) :
    ∃ (first : Pattern) (tail : List Pattern), elements = first :: tail.map (liftBVars 0 1) := by
  rw [applyBindingsForRule_eq_syntactic] at applied
  simp only [applyRuleBindings, left, right] at applied
  simp only [applyBindingsScoped, Pattern.apply.injEq, true_and] at applied
  simp only [applyBindingsScopedList_eq_map, List.map_cons, List.map_nil, List.cons.injEq, and_true] at applied
  simp only [applyBindingsScoped, Pattern.lambda.injEq, true_and] at applied
  simp only [Pattern.collection.injEq, true_and, applyBindingsScopedList_eq_map, List.map_cons, List.map_nil,
    List.singleton_append] at applied
  obtain ⟨produced, rest⟩ := applied
  simp only [restSplice] at produced rest
  split at rest
  · rename_i key kind tail found
    split at rest
    · rename_i sameKind
      simp only [found, sameKind, ite_true, captureDepth, captureDepthList] at produced
      exact ⟨_, tail, produced.symm⟩
    · cases rest
  · cases rest

/-! ## The theory, on a small presentation -/

/-- `Extrusion`, elaborated: its binders carry no display names, so it is its own canonical presentation. -/
def extrusionLanguage : LanguageDef.Source := module_language_view% Extrusion.language.toOption

theorem extrusionLanguage_loaded : Extrusion.language.toOption = some extrusionLanguage := by decide +kernel

/-- **The sorts of scope extrusion, by their positions**: `P` at the body of `Nu`, a process, and `rest` at the rest of
a soup of processes. -/
theorem extrusion_sorted : extrusionLanguage.equations.map (·.typeContext) =
    [[("P", procSort), ("rest", .collection .hashBag procSort)]] := by decide +kernel

/-- Scope extrusion. -/
def extrusionEquation : Equation := extrusionLanguage.equations.head (by decide)

theorem extrusion_sides : extrusionEquation.left = .collection .hashBag [.apply "Nu" [.lambda none (.fvar "P")]]
      (some "rest") ∧
    extrusionEquation.right = .apply "Nu" [.lambda none (.collection .hashBag [.fvar "P"] (some "rest"))] ∧
    extrusionEquation.premises = [] := by decide +kernel

def nilTerm : Pattern := .apply "Nil" []

/-- `out` of the name bound `index` binders above. -/
def outTerm (index : ℕ) : Pattern := .apply "Out" [.bvar index]

/-- A restriction of a name in a body. -/
def nuTerm (body : Pattern) : Pattern := .apply "Nu" [.lambda none body]

/-- A soup of processes. -/
def soupTerm (elements : List Pattern) : Pattern := .collection .hashBag elements none

/-- **The orientations of scope extrusion**: the inward one is typed at `Proc`, the outward one nowhere. -/
theorem extrusion_orientations :
    EquationSorts.orientationSorts extrusionLanguage extrusionEquation .forward = [procSort] ∧
      EquationSorts.orientationSorts extrusionLanguage extrusionEquation .reverse = [] := by decide +kernel

theorem extrusion_valid : extrusionLanguage.validate = [] := by decide_cbv

theorem extrusion_choice : CollectionChoiceDeterministic extrusionLanguage :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

/-- **The outward orientation has no typing**, at any scope and sort: it would move `rest` out from under the binder. -/
theorem extrusion_outward_untyped (scope : BinderScope) (type : TypeExpr) :
    ¬ RuleTyping extrusionLanguage (orientedRule extrusionEquation .reverse) scope type := fun typed => by
  have member := EquationSorts.orientationSorts_complete extrusion_valid extrusion_choice (by decide +kernel)
    (by decide +kernel) (by decide +kernel) typed
  rw [extrusion_orientations.2] at member
  cases member

/-- **Positive: the inward instance lifts `rest`.** At the place of the body of a restriction `x`,
`{ν y. 0, out x} = ν y. {0, out x}`: `out x` is `out #0` outside `ν y` and `out #1` under it. -/
theorem inward_lifts_rest :
    SortedEquationInstance base extrusionLanguage [nameSort] procSort (soupTerm [nuTerm nilTerm, outTerm 0])
      (nuTerm (soupTerm [nilTerm, outTerm 1])) :=
  ⟨0, .oriented (equation := extrusionEquation) (orientation := .forward)
    (scope := orientationScope extrusionLanguage extrusionEquation .forward procSort)
    (initialBindings := [("rest", soupTerm [outTerm 0]), ("P", nilTerm)])
    (finalBindings := [("rest", soupTerm [outTerm 0]), ("P", nilTerm)]) (List.head_mem _) rfl
    (checkOpenPatternWellSorted_sound (by decide +kernel)) (by decide +kernel) (.nil _)
    (ruleTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **Positive: the unsorted instance lifts `rest` alike.** Scope extrusion declares nothing and moves `rest` under the
restriction, so its inward instance lifts the value: `out x` is `out #1` under `ν y`. -/
theorem unsorted_lifts_rest :
    EquationInstance base extrusionLanguage (soupTerm [nuTerm nilTerm, outTerm 0])
      (nuTerm (soupTerm [nilTerm, outTerm 1])) :=
  ⟨0, .moving (equation := extrusionEquation) (orientation := .forward)
    (initialBindings := [("rest", soupTerm [outTerm 0]), ("P", nilTerm)])
    (finalBindings := [("rest", soupTerm [outTerm 0]), ("P", nilTerm)])
    (List.head_mem _) (by decide +kernel) (by decide +kernel) (by decide +kernel) (.nil _) (by decide +kernel)⟩

/-- `ν x. {0, out x}`: a restriction whose soup holds, beside `0`, a process using the bound name. -/
def boundSoup : Pattern := nuTerm (soupTerm [nilTerm, outTerm 0])

theorem boundSoup_object : OpenPatternWellSorted extrusionLanguage FreeTypeContext.empty [] procSort boundSoup :=
  checkOpenPatternWellSorted_sound (by decide +kernel)

theorem extrusion_member {equation : Equation} (member : List.Mem equation extrusionLanguage.equations) :
    equation = extrusionEquation := by
  have inside : equation ∈ extrusionLanguage.equations := member
  simpa [extrusionEquation, extrusionLanguage] using inside

/-- **Negative: no unsorted instance leaves `rest` unlifted.** `ν y. {0, out #0}` would give `out x` the name `ν y`
binds. -/
theorem unsorted_never_captures (fuel : ℕ) :
    ¬ EquationInstanceAt base extrusionLanguage fuel (soupTerm [nuTerm nilTerm, outTerm 0])
      (nuTerm (soupTerm [nilTerm, outTerm 0])) := by
  intro step
  cases step with
  | forward member _ _ _ _ plain =>
      rw [extrusion_member member] at plain
      exact absurd plain (by decide +kernel)
  | reverse member _ _ _ _ plain =>
      rw [extrusion_member member] at plain
      exact absurd plain (by decide +kernel)
  | declared member notRaw _ =>
      rw [extrusion_member member] at notRaw
      exact absurd notRaw (by decide +kernel)
  | @moving equation orientation _ _ initial final member _ read matched premises applied =>
      obtain rfl := extrusion_member member
      cases orientation with
      | reverse => exact absurd read (by decide +kernel)
      | forward =>
          have never : ∀ bindings ∈ matchPattern (orientedRule extrusionEquation .forward).left
                (soupTerm [nuTerm nilTerm, outTerm 0]),
              applyBindingsScoped
                  (Mettapedia.OSLF.MeTTaIL.ReferenceStep.captureSitesOf (orientedRule extrusionEquation .forward).left
                    extrusionEquation.premises) bindings 0 (orientedRule extrusionEquation .forward).right ≠
                nuTerm (soupTerm [nilTerm, outTerm 0]) := by
            decide +kernel
          have none : extrusionEquation.premises = [] := by decide +kernel
          rw [none] at premises
          cases premises
          exact never initial matched applied

/-- **Negative: nothing is moved out of `ν x. {0, out x}`.** Matching outside a restriction finds nothing in it, and
the outward orientation has no typing. -/
theorem no_instance_from_bound (target : Pattern) :
    ¬ SortedEquationInstance base extrusionLanguage [] procSort boundSoup target := by
  rintro ⟨_, instance'⟩
  cases instance' with
  | @oriented equation orientation scope _ _ initial _ member _ _ matched _ typed _ _ _ =>
      obtain rfl := extrusion_member member
      cases orientation with
      | forward =>
          have nothing : matchPattern (orientedRule extrusionEquation .forward).left boundSoup = [] := by
            decide +kernel
          rw [nothing] at matched
          cases matched
      | reverse => exact extrusion_outward_untyped scope procSort typed
  | declared member notRaw =>
      obtain rfl := extrusion_member member
      exact absurd notRaw (by decide +kernel)

/-- **Negative: no instance produces `ν x. {0, out x}`.** The inward orientation produces under the restriction only
lifted elements of `rest`, and `out x` uses the bound name; the outward orientation has no typing. -/
theorem no_instance_to_bound (source : Pattern) :
    ¬ SortedEquationInstance base extrusionLanguage [] procSort source boundSoup := by
  rintro ⟨_, instance'⟩
  cases instance' with
  | @oriented equation orientation scope _ _ _ _ member _ _ _ _ typed _ _ applied =>
      obtain rfl := extrusion_member member
      cases orientation with
      | forward =>
          obtain ⟨left, right, -⟩ := extrusion_sides
          obtain ⟨first, tail, produced⟩ := inward_produces_lifted (rule := orientedRule extrusionEquation .forward)
            left right applied
          simp only [List.cons.injEq] at produced
          obtain ⟨element, -, lifted⟩ := List.map_eq_singleton_iff.mp produced.2.symm
          exact lift_avoids_bound element "Out" [] lifted
      | reverse => exact extrusion_outward_untyped scope procSort typed
  | declared member notRaw =>
      obtain rfl := extrusion_member member
      exact absurd notRaw (by decide +kernel)

theorem extrusion_profile : ReferenceProfile extrusionLanguage := by
  unfold ReferenceProfile
  decide +kernel

theorem extrusion_onObjects : EquationsOnObjects [] extrusionLanguage Set.univ Set.univ where
  aligned := by
    intro equation member _ orientation
    obtain rfl := extrusion_member member
    cases orientation <;> decide +kernel
  matchSorted := by
    intro equation member raw
    obtain rfl := extrusion_member member
    exact orientationsMatchSorted_of_premiseFree raw (by decide +kernel) (by decide +kernel) (by decide +kernel)
  distinct := by
    intro equation member _
    obtain rfl := extrusion_member member
    decide +kernel
  steps := by
    intro equation member
    obtain rfl := extrusion_member member
    exact orientationStepsIn_of_premiseFree (by decide +kernel)
  plain := by decide +kernel

/-! ## The compiler -/

/-- The compiled equation relation of `Extrusion` at the place of an object term, in every binder context. -/
theorem extrusion_relation {program : List Clause}
    (computed : clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program) {bound : List TypeExpr}
    {type : TypeExpr} {s : Pattern}
    (object : OpenPatternWellSorted extrusionLanguage FreeTypeContext.empty bound type s) {w : Expr} :
    Derives (premiseRelations RelationEnv.empty extrusionLanguage) program equationRelation (placeRow bound type s) w ↔
      ∃ t, w = encode t ∧ OpenPatternWellSorted extrusionLanguage FreeTypeContext.empty bound type t ∧
        (SortedEquationContextStep base extrusionLanguage bound type s t ∨
          SortedEquationContextStep base extrusionLanguage bound type t s) := by
  obtain ⟨rules, equationClauses, dataClauses, -⟩ := clausesOf_spec computed
  exact derives_equation_typed (signatures := []) extrusion_valid extrusion_choice extrusion_profile (empty_rows _ _)
    (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) (typesRedexesOn_of_ruleFree rfl Set.univ Set.univ)
    rules equationClauses dataClauses (suppliesChoices_of_labels (labelsOf_supplied _)) extrusion_onObjects
    (Set.mem_univ bound) (bindersClosed_univ _ _) object

/-- The inward step at the place of the body of a restriction. -/
theorem inward_step : SortedEquationContextStep base extrusionLanguage [nameSort] procSort
    (soupTerm [nuTerm nilTerm, outTerm 0]) (nuTerm (soupTerm [nilTerm, outTerm 1])) :=
  .inContext .hole (.here (checkOpenPatternWellSorted_sound (by decide +kernel) :
      OpenPatternWellSorted extrusionLanguage FreeTypeContext.empty [nameSort] procSort _).1)
    (representationCompatible_of_not_binder _ (fun _ _ shape => Pattern.noConfusion shape)
      (fun _ _ _ shape => Pattern.noConfusion shape))
    (.inl inward_lifts_rest)

/-- **Positive: the compiled triple lifts `rest`.** At the place of the body of a restriction `x`, the compiled
relation relates `{ν y. 0, out x}` to `ν y. {0, out x}`, with `out #1` under `ν y`. -/
theorem extrusion_lifts : ∃ program, clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program ∧
    Derives (premiseRelations RelationEnv.empty extrusionLanguage) program equationRelation
      (placeRow [nameSort] procSort (soupTerm [nuTerm nilTerm, outTerm 0]))
      (encode (nuTerm (soupTerm [nilTerm, outTerm 1]))) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program :=
    ⟨_, rfl⟩
  exact ⟨program, computed, (extrusion_relation computed (checkOpenPatternWellSorted_sound (by decide +kernel))).mpr
    ⟨_, rfl, checkOpenPatternWellSorted_sound (by decide +kernel), .inl inward_step⟩⟩

/-- **Positive: the compiled converse lowers `rest`.** The compiled relation relates `ν y. {0, out x}`, with `out #1`
under `ν y`, back to `{ν y. 0, out x}`, with `out #0` outside it. -/
theorem extrusion_lowers : ∃ program, clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program ∧
    Derives (premiseRelations RelationEnv.empty extrusionLanguage) program equationRelation
      (placeRow [nameSort] procSort (nuTerm (soupTerm [nilTerm, outTerm 1])))
      (encode (soupTerm [nuTerm nilTerm, outTerm 0])) := by
  obtain ⟨program, computed⟩ : ∃ program, clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program :=
    ⟨_, rfl⟩
  exact ⟨program, computed, (extrusion_relation computed (checkOpenPatternWellSorted_sound (by decide +kernel))).mpr
    ⟨_, rfl, checkOpenPatternWellSorted_sound (by decide +kernel), .inr inward_step⟩⟩

theorem extrusion_no_algebra : extrusionLanguage.hasAlgebraDeclarations = false := by decide +kernel

/-- A typed step from or to `ν x. {0, out x}` that is no generator at its root keeps the restriction outermost. -/
private theorem keeps_restriction {context : OneHoleContext} {focus other : Pattern}
    (filled : context.fill focus = boundSoup) (inside : context ≠ .hole) :
    ∃ arguments, context.fill other = .apply "Nu" arguments := by
  cases context with
  | hole => exact absurd rfl inside
  | apply label before inner after =>
      simp only [OneHoleContext.fill, boundSoup, nuTerm, Pattern.apply.injEq] at filled
      obtain ⟨rfl, -⟩ := filled
      exact ⟨_, rfl⟩
  | _ => simp [OneHoleContext.fill, boundSoup, nuTerm] at filled

/-- **Negative, compiled: no compiled move takes anything out of `ν x. {0, out x}`.** Every derivation of the compiled
relation from its place is a term whose root is still the restriction. -/
theorem extrusion_keeps_bound_name {program : List Clause}
    (computed : clausesOf extrusionLanguage (labelsOf extrusionLanguage) = .ok program) {w : Expr}
    (derived : Derives (premiseRelations RelationEnv.empty extrusionLanguage) program equationRelation
      (placeRow [] procSort boundSoup) w) :
    ∃ arguments, w = encode (.apply "Nu" arguments) := by
  obtain ⟨t, rfl, -, forward | backward⟩ := (extrusion_relation computed boundSoup_object).mp derived
  · have general : ∀ {s : Pattern}, SortedEquationContextStep base extrusionLanguage [] procSort s t →
        s = boundSoup → ∃ arguments, t = .apply "Nu" arguments := by
      intro s step same
      cases step with
      | inContext context selected _ generator =>
          by_cases isHole : context = .hole
          · subst isHole
            obtain ⟨rfl, rfl⟩ := selected.hole_indices
            simp only [OneHoleContext.fill] at same
            subst same
            rcases generator with instance' | derived
            · exact absurd instance' (no_instance_from_bound _)
            · exact ((not_derivedInstance_apply extrusion_no_algebra).1 (derivedInstance_of_sorted derived)).elim
          · exact keeps_restriction same isHole
    obtain ⟨arguments, rfl⟩ := general forward rfl
    exact ⟨arguments, rfl⟩
  · have general : ∀ {s : Pattern}, SortedEquationContextStep base extrusionLanguage [] procSort t s →
        s = boundSoup → ∃ arguments, t = .apply "Nu" arguments := by
      intro s step same
      cases step with
      | inContext context selected _ generator =>
          by_cases isHole : context = .hole
          · subst isHole
            obtain ⟨rfl, rfl⟩ := selected.hole_indices
            simp only [OneHoleContext.fill] at same
            subst same
            rcases generator with instance' | derived
            · exact absurd instance' (no_instance_to_bound _)
            · exact ((not_derivedInstance_apply extrusion_no_algebra).2 (derivedInstance_of_sorted derived)).elim
          · exact keeps_restriction same isHole
    obtain ⟨arguments, rfl⟩ := general backward rfl
    exact ⟨arguments, rfl⟩

/-! ## π -/

/-- The authored π-calculus. -/
def piLanguage : LanguageDef.Source := Mettapedia.GSLT.Corpus.pi

theorem piLanguage_loaded : Corpus.PiCalc.language.toOption = some piLanguage := Corpus.pi_loaded

theorem piLanguage_elaborated :
    Mettapedia.GSLT.LanguageDef.ModuleSource.elaborate Corpus.PiCalc.library Corpus.PiCalc.module = .ok piLanguage := by
  have loaded : (Mettapedia.GSLT.LanguageDef.ModuleSource.elaborate Corpus.PiCalc.library Corpus.PiCalc.module).toOption =
      some piLanguage := piLanguage_loaded
  revert loaded
  cases Mettapedia.GSLT.LanguageDef.ModuleSource.elaborate Corpus.PiCalc.library Corpus.PiCalc.module with
  | error _ => intro loaded; cases loaded
  | ok language => intro loaded; cases loaded; rfl

/-- π's `RestrictionExchange`, elaborated. -/
def piExchange : Equation := piLanguage.equations[1]'(by decide +kernel)

theorem piExchange_name : piExchange.name = "RestrictionExchange@0" := by decide +kernel

/-- **Instance: the core reads the elaborated exchange as it stands**, at its source grammar, including
the written binder names (`ElaboratedRows.coreRow_elaborate_equation`). -/
theorem piExchange_core_reading :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage)
        ⟨piExchange.name, piExchange.typeContext, piExchange.premises, piExchange.left, piExchange.right, .equation⟩).left =
        piExchange.left ∧
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.coreRow
          (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage)
          ⟨piExchange.name, piExchange.typeContext, piExchange.premises, piExchange.left, piExchange.right, .equation⟩).right =
        piExchange.right :=
  Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows.coreRow_elaborate_equation piLanguage_elaborated
    (List.getElem_mem _)

/-! ### The exchange: held by its declaration, elaborated and in the core

Elaboration reads the binding declaration from the equation's scope
(`ElaboratedRows.elaborate_declarations`). After erasure both sides have the pattern
`PiNu (λ. PiNu (λ. P))`. The declaration gives `P` the arguments `#0, #1` on the left
and `#1, #0` on the right. The reference step uses that order.
-/

/-- The exchange's declaration: `P` receives its two binders in the opposite order on the right. -/
def exchangeDeclaration : RuleBindingSpec :=
  { dependencies := [("P", [.base "Name", .base "Name"])],
    occurrences := [⟨"P", .left, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩, ⟨"P", .right, [0, 0, 0, 0], [.bvar 1, .bvar 0]⟩] }

/-- **Erased, the elaborated exchange is one pattern on both sides, and it carries the swap of its binders**, the
declaration its binder names give. Elaboration writes it so: the swap is not the capture convention. -/
theorem piExchange_erased_sides : piExchange.left.eraseBinderMetadata = piExchange.right.eraseBinderMetadata ∧
    piExchange.bindings = some exchangeDeclaration := by
  decide +kernel

/-- π's core. -/
def piCore : LanguageDef.Source := TypedEquationsPiCalculus.piCore

/-- **The kernel evaluates π's core**: every definition the core reduction unfolds recurses structurally. -/
theorem piCore_reduced : piLanguage.toCore.toOption.map (·.language) = some piCore :=
  TypedEquationsPiCalculus.piCore_reduced

/-- π has a core, `piCore`. -/
theorem piCore_core : ∃ core : Mettapedia.OSLF.MeTTaIL.CoreLanguageDef,
    piLanguage.toCore = .ok core ∧ core.language = piCore := by
  have reduced := piCore_reduced
  cases cored : piLanguage.toCore with
  | error failure => rw [cored] at reduced; cases reduced
  | ok core =>
      rw [cored] at reduced
      exact ⟨core, rfl, Option.some.inj reduced⟩

/-- Installing the core declarations leaves the elaborated π language unchanged. -/
theorem piLanguage_coreDeclarations :
    Mettapedia.OSLF.MeTTaIL.CoreReduction.withCoreDeclarations piLanguage piCore = piLanguage := by
  obtain ⟨core, cored, same⟩ := piCore_core
  rw [← same]
  exact Mettapedia.GSLT.LanguageDef.ModuleSource.ElaboratedRows.withCoreDeclarations_elaborate
    piLanguage_elaborated cored (by decide_cbv)

/-- Scope extrusion uses the ordinary capture convention. The core records
the dependencies explicitly and the surface can omit the declaration. -/
theorem piExtrusion_undeclared : (piLanguage.equations[2]'(by decide +kernel)).bindings = none ∧
    (piCore.equations[2]'(by decide +kernel)).bindings.isSome = true ∧
    Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.canonicalDeclaration
      (orientedRule (piCore.equations[2]'(by decide +kernel)) .forward) = none := by
  decide +kernel

/-- π's `RestrictionExchange` in the core. -/
def piCoreExchange : Equation := piCore.equations[1]'(by decide +kernel)

/-- The two sides have distinct spellings and the same nameless
pattern. The declaration supplies the opposite arguments on the right. -/
theorem piCoreExchange_declared :
    piCoreExchange.name = "RestrictionExchange@0" ∧
      piExchange.left ≠ piExchange.right ∧
      piCoreExchange.left = piExchange.left.eraseBinderMetadata ∧
      piCoreExchange.right = piExchange.right.eraseBinderMetadata ∧
      piCoreExchange.left = piCoreExchange.right ∧
      piCoreExchange.bindings = some exchangeDeclaration := by
  decide +kernel

/-- The elaborated exchange requires the core equation's explicit declaration. -/
theorem piExchange_coreDeclaration : piExchange.bindings =
    Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec.canonicalDeclaration (orientedRule piCoreExchange .forward) := by
  decide +kernel

/-- The presented exchange and its comparison form carry the same declaration. -/
theorem piExchange_reduced :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.presentEquation
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage) piExchange).toOption =
      some {piExchange with bindings := some exchangeDeclaration} ∧
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.reduceEquation
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage) piExchange).toOption =
      some piCoreExchange := by
  decide +kernel

/-- The exchange's two sides read by the capture convention: `P` receives its binders in order on both sides. -/
def captureDeclaration : RuleBindingSpec :=
  { dependencies := [("P", [.base "Name", .base "Name"])],
    occurrences := [⟨"P", .left, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩, ⟨"P", .right, [0, 0, 0, 0], [.bvar 0, .bvar 1]⟩] }

/-- **Negative: a declaration other than the one the binder names give is refused** (`CoreReduction.Failure.misdeclared`):
the exchange declared by the capture convention, which its binder names contradict. -/
theorem piExchange_misdeclared :
    (match Mettapedia.OSLF.MeTTaIL.CoreReduction.reduceEquation
        (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage)
        { piExchange with bindings := some captureDeclaration } with
      | .error (.misdeclared rowName) => rowName == "RestrictionExchange@0"
      | _ => false) = true := by
  decide +kernel

/-- An exclusion on the process variable cannot absorb the explicit free
use of the very same name in the other member of the parallel composition. -/
theorem piExchange_conflicting_freshness :
    let subject : Pattern := .collection .hashBag [.apply "PiOut" [.fvar "x0", .fvar "x0"], .fvar "P"] none
    let bad := { piExchange with bindings := none, premises := [.freshness ⟨"x0", subject⟩] }
    let source := { piLanguage with equations := [bad] }
    (match source.toCore with
      | .error (.freshnessConflict "RestrictionExchange@0" "x0") => true
      | _ => false) = true := by
  decide +kernel

/-- An explicit declaration of ordinary capture gives the same core equation. -/
theorem piExtrusion_declared_reduced :
    (Mettapedia.OSLF.MeTTaIL.CoreReduction.reduceEquation
      (Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammar piLanguage)
      { piLanguage.equations[2]'(by decide +kernel) with
        bindings := (piCore.equations[2]'(by decide +kernel)).bindings }).toOption =
      some (piCore.equations[2]'(by decide +kernel)) := by
  decide +kernel

/-- Add a written freshness condition to the authored scope extrusion.
A clause parameter takes precedence over a local binder with the same spelling. -/
def guardedExtrusion (x : String) (params : List (String × TypeExpr)) :
    Option Mettapedia.OSLF.MeTTaIL.CoreLanguageDef :=
  let e := piLanguage.equations[2]'(by decide +kernel)
  let guarded := {e with typeContext := params ++ e.typeContext, premises := [.freshness ⟨x, .fvar "rest"⟩]}
  ({piLanguage with equations := [guarded]} : LanguageDef.Source).toCore.toOption

/-- The source already places `rest` outside the restriction. Spelling
out `x0 # rest` gives the same core equation, including every dependency. -/
theorem piExtrusion_bound_freshness :
    let core := piCore.equations[2]'(by decide +kernel)
    (guardedExtrusion "x0" []).bind (·.language.equations.head?) = some core ∧ core.premises = [] ∧
      core.bindings.map (·.dependencies) = some [("P",[.base "Name"]), ("rest",[])] := by
  decide +kernel

/-- An input-only query remains at the free-name test's position.
The presentation still recovers its literal operand. -/
def freeExtrusion (x : String) (params : List (String × TypeExpr)) : Bool :=
  (guardedExtrusion x params).any fun c =>
    let label := Mettapedia.OSLF.MeTTaIL.OrderedQueries.key c.namespaceWidth x
    c.language.equations.map (·.premises) == [[.relationQuery label [.fvar "rest"]]] &&
      c.presentation.equations.map (·.premises) == [[.freshness ⟨x,.fvar "rest"⟩]]

/-- Even `x0` is free when it is a parameter of the equation. -/
theorem piExtrusion_free_freshness :
    freeExtrusion "z" [] = true ∧ freeExtrusion "x0" [("x0",.base "Name")] = true := by
  decide +kernel

/-- The forward orientation of the core exchange. -/
def piCoreForward : RewriteRule := orientedRule piCoreExchange .forward

/-- The forward core exchange as a language's one rewrite. -/
def piCoreForwardLanguage : LanguageDef.Source := { LanguageDef.Source.empty "pi-core-exchange" with «rewrites» := [piCoreForward] }

/-- The same rewrite without its declaration. -/
def piCoreCaptureLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "pi-core-capture" with «rewrites» := [{ piCoreForward with bindings := none }] }

/-- The core exchange does not read as capture, so the compiler refuses it by name (`declaredBinding`). -/
theorem piCoreForward_not_by_capture :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsByCapture piCoreForward = false := by
  decide +kernel

open Mettapedia.OSLF.MeTTaIL.DeclaredReductControls (unique_step outValue)

/-- The target carries the two binder names on the written right side. -/
def displayed (p : Pattern) : Pattern :=
  .apply "PiNu" [.lambda (some "x1") (.apply "PiNu" [.lambda (some "x0") p])]

/-- Firing the resolved presentation keeps the right-hand spelling. -/
theorem piPresented_step_exchanges (target : Pattern) :
    let r := orientedRule {piExchange with bindings := some exchangeDeclaration} .forward
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty
      { LanguageDef.Source.empty "pi-presented-exchange" with «rewrites» := [r] } exchangeSource target ↔
      target = displayed (.apply "PiOut" [.bvar 1, .bvar 0]) := by
  intro r
  apply unique_step (r := r) (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

theorem piCore_step_exchanges (target : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty piCoreForwardLanguage exchangeSource target ↔
      target = exchangedSource := by
  apply unique_step (r := piCoreForward) (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

/-- Without the declaration the body retains the original variable order. -/
theorem piCore_capture_identity (target : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty piCoreCaptureLanguage exchangeSource target ↔
      target = exchangeSource := by
  apply unique_step (r := {piCoreForward with bindings := none})
    (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

theorem displayed_comparison :
    (displayed (.apply "PiOut" [.bvar 1,.bvar 0])).eraseBinderMetadata = exchangedSource ∧
      (displayed outValue).eraseBinderMetadata = exchangeSource := by
  decide +kernel

/-- Its canonical presentation, the one the compiler reads. -/
def piCanonical : LanguageDef.Source := piLanguage.eraseBinderMetadata

/-- The forward orientation of the canonical presentation's exchange, as a language's one rewrite. -/
def piCanonicalForwardLanguage : LanguageDef.Source :=
  { LanguageDef.Source.empty "pi-canonical-exchange" with
    «rewrites» := [orientedRule (piCanonical.equations[1]'(by decide +kernel)) .forward] }

/-- Erasing the labels retains the declaration that exchanges the binders. -/
theorem piCanonical_step_exchanges (target : Pattern) :
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.Step RelationEnv.empty piCanonicalForwardLanguage exchangeSource target ↔
      target = exchangedSource := by
  apply unique_step (r := orientedRule (piCanonical.equations[1]'(by decide +kernel)) .forward)
    (bs := [("P",outValue)]) rfl rfl _ _ target <;> decide +kernel

/-- π's `ScopeExtrusion`. -/
def piExtrusion : Equation := piCanonical.equations[2]'(by decide)

theorem piExtrusion_sides : piExtrusion.name = "ScopeExtrusion@0" ∧
    piExtrusion.left = .collection .hashBag [.apply "PiNu" [.lambda none (.fvar "P")]] (some "rest") ∧
    piExtrusion.right = .apply "PiNu" [.lambda none (.collection .hashBag [.fvar "P"] (some "rest"))] ∧
    piExtrusion.premises = [] := by decide_cbv

def piNil : Pattern := .apply "PiNil" []

/-- `x<z>`, for the names bound `channel` and `datum` binders above. -/
def piOut (channel datum : ℕ) : Pattern := .apply "PiOut" [.bvar channel, .bvar datum]

def piNu (body : Pattern) : Pattern := .apply "PiNu" [.lambda none body]

/-- **π's scope extrusion is typed inward, and outward nowhere.** -/
theorem pi_orientations :
    EquationSorts.orientationSorts piCanonical piExtrusion .forward = [procSort] ∧
      EquationSorts.orientationSorts piCanonical piExtrusion .reverse = [] := by decide_cbv

/-- **Positive: π's inward instance lifts `rest`.** At the place of the body of a restriction `x`,
`{ν y. 0, x<x>} = ν y. {0, x<x>}`, the output `x<x>` lifted across `ν y`. -/
theorem pi_inward_lifts :
    SortedEquationInstance base piCanonical [nameSort] procSort (soupTerm [piNu piNil, piOut 0 0])
      (piNu (soupTerm [piNil, piOut 1 1])) :=
  ⟨0, .oriented (equation := piExtrusion) (orientation := .forward)
    (scope := orientationScope piCanonical piExtrusion .forward procSort)
    (initialBindings := [("rest", soupTerm [piOut 0 0]), ("P", piNil)])
    (finalBindings := [("rest", soupTerm [piOut 0 0]), ("P", piNil)]) (List.getElem_mem _) (by decide_cbv)
    (checkOpenPatternWellSorted_sound (by decide_cbv)) (by decide_cbv)
    (by rw [piExtrusion_sides.2.2.2]; exact .nil _)
    (ruleTyping_of_check (by decide_cbv)) (sortedBindings_of_check (by decide_cbv))
    (restsSpliced_of_check (by decide_cbv)) (by decide_cbv)⟩

/-- **Negative: π's scope extrusion moves out no `rest` that uses the bound name.** Its inward orientation never
produces `ν x. {0, x<x>}`, whose output uses the bound name, and its outward orientation has no typing: the two
orientations are π's `ScopeExtrusion` read with the side condition `x ∉ fn(Q)`. -/
theorem pi_outward_needs_freshness :
    (∀ final : Bindings, applyBindingsForRule piCanonical (orientedRule piExtrusion .forward) final ≠
        piNu (soupTerm [piNil, piOut 0 0])) ∧
      ∀ scope type, ¬ RuleTyping piCanonical (orientedRule piExtrusion .reverse) scope type := by
  obtain ⟨-, left, right, -⟩ := piExtrusion_sides
  refine ⟨fun final applied => ?_, fun scope type typed => ?_⟩
  · obtain ⟨first, tail, produced⟩ := inward_produces_lifted (rule := orientedRule piExtrusion .forward) left right
      applied
    simp only [List.cons.injEq] at produced
    obtain ⟨element, -, lifted⟩ := List.map_eq_singleton_iff.mp produced.2.symm
    exact lift_avoids_bound element "PiOut" [.bvar 0] lifted
  · have member := EquationSorts.orientationSorts_complete (by decide_cbv)
      (collectionChoiceDeterministic_of_check (by decide_cbv)) (by decide_cbv) (by decide_cbv) (by decide_cbv) typed
    rw [pi_orientations.2] at member
    cases member

/-- **Positive: π reads its declared exchange as the sorted theory does**, in its canonical presentation and in its
core: each orientation has an admitted declaration. -/
theorem piCanonical_declaredEquationsRead : DeclaredEquationsRead piCanonical ∧ DeclaredEquationsRead piCore :=
  ⟨by decide +kernel, by decide +kernel⟩

/-- **Positive: π's inward instance is a reference instance**: π is aligned, its orientations read by the ordinary
matcher are aligned rules, and its declared exchange is read alike. -/
theorem pi_inward_reference :
    AuthoredEquation RelationEnv.empty piCanonical (soupTerm [piNu piNil, piOut 0 0])
      (piNu (soupTerm [piNil, piOut 1 1])) :=
  authoredEquation_of_sortedEquationInstance (by unfold ReferenceProfile; decide +kernel)
    (orientationsAligned_of_check (by decide +kernel))
    piCanonical_declaredEquationsRead.1 pi_inward_lifts

/-! ## Mobile ambients -/

/-- `AmbientBoundary`: `m[ν x. P] = ν x. m[P]`. -/
def ambientBoundary : Equation := ambientNuCanonical.equations[8]'(by decide)

theorem ambientBoundary_shape : ambientBoundary.name = "AmbientBoundary@0" ∧ ambientBoundary.premises = [] := by
  decide_cbv

/-- **`AmbientBoundary` is typed inward, and outward nowhere.** -/
theorem ambient_orientations :
    EquationSorts.orientationSorts ambientNuCanonical ambientBoundary .forward = [procSort] ∧
      EquationSorts.orientationSorts ambientNuCanonical ambientBoundary .reverse = [] := by decide_cbv

/-- **Positive: the ambient's name is lifted under the restriction.** At the place of the body of a restriction `x`,
`x[ν y. 0] = ν y. x[0]`: the ambient's name `x` is `#0` outside `ν y` and `#1` under it. -/
theorem ambient_boundary_lifts :
    SortedEquationInstance base ambientNuCanonical [nameSort] procSort
      (.apply "AAmb" [.bvar 0, .apply "ANu" [.lambda none (.apply "AZero" [])]])
      (.apply "ANu" [.lambda none (.apply "AAmb" [.bvar 1, .apply "AZero" []])]) :=
  ⟨0, .oriented (equation := ambientBoundary) (orientation := .forward)
    (scope := orientationScope ambientNuCanonical ambientBoundary .forward procSort)
    (initialBindings := [("P", .apply "AZero" []), ("m", .bvar 0)])
    (finalBindings := [("P", .apply "AZero" []), ("m", .bvar 0)]) (List.getElem_mem _) (by decide_cbv)
    (checkOpenPatternWellSorted_sound (by decide_cbv)) (by decide_cbv)
    (by rw [ambientBoundary_shape.2]; exact .nil _)
    (ruleTyping_of_check (by decide_cbv)) (sortedBindings_of_check (by decide_cbv))
    (restsSpliced_of_check (by decide_cbv)) (by decide_cbv)⟩

/-! ## Rholang -/

/-- `NewReplCalc`'s scope extrusion: `if x # Q then {new x. P, Q} = new x. {P, Q}`. -/
def newRepl : Equation := rholangCanonical.equations[3]'(by decide)

/-- **The condition `x # Q` is not a premise of the canonical presentation**: it named the binder `x`, and `Q` stands
outside it on the matched side, so it depends on no binder. -/
theorem newRepl_shape : newRepl.name = "NewReplCalc:equation:0@6" ∧ newRepl.premises = [] := by decide_cbv

/-- **`NewReplCalc` is typed inward, and outward nowhere.** -/
theorem newRepl_orientations :
    EquationSorts.orientationSorts rholangCanonical newRepl .forward = [procSort] ∧
      EquationSorts.orientationSorts rholangCanonical newRepl .reverse = [] := by decide_cbv

/-- **Positive: `NewReplCalc` lifts `Q`.** At the place of the body of a restriction `x`,
`{new y. 0, *x} = new y. {0, *x}`: the drop of `x` is `*#0` outside `new y` and `*#1` under it. -/
theorem newRepl_lifts :
    SortedEquationInstance base rholangCanonical [nameSort] procSort
      (soupTerm [.apply "PNew" [.lambda none (.apply "PZero" [])], .apply "PDrop" [.bvar 0]])
      (.apply "PNew" [.lambda none (soupTerm [.apply "PZero" [], .apply "PDrop" [.bvar 1]])]) :=
  ⟨0, .oriented (equation := newRepl) (orientation := .forward)
    (scope := orientationScope rholangCanonical newRepl .forward procSort)
    (initialBindings := [("Q", .apply "PDrop" [.bvar 0]), ("P", .apply "PZero" [])])
    (finalBindings := [("Q", .apply "PDrop" [.bvar 0]), ("P", .apply "PZero" [])]) (List.getElem_mem _)
    (by decide_cbv) (checkOpenPatternWellSorted_sound (by decide_cbv)) (by decide_cbv)
    (by rw [newRepl_shape.2]; exact .nil _)
    (ruleTyping_of_check (by decide_cbv)) (sortedBindings_of_check (by decide_cbv))
    (restsSpliced_of_check (by decide_cbv)) (by decide_cbv)⟩

/-- **The reference relation reads each extrusion inward and never outward**: π's scope extrusion, the ambients'
boundary and Rholang's `NewReplCalc`. Outward, each would take a value out from under its binder. -/
theorem extrusions_read_inward : ∀ extrusion ∈ [piExtrusion, ambientBoundary, newRepl],
    Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsOriented extrusion .forward = true ∧
      Mettapedia.OSLF.MeTTaIL.ReferenceStep.readsOriented extrusion .reverse = false := by decide_cbv

end Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.lift_avoids_bound
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.inward_produces_lifted
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.extrusion_orientations
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.extrusion_outward_untyped
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.inward_lifts_rest
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.unsorted_lifts_rest
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.unsorted_never_captures
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.no_instance_from_bound
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.no_instance_to_bound
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.extrusion_lifts
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.extrusion_lowers
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.extrusion_keeps_bound_name
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.pi_orientations
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.pi_inward_lifts
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.pi_outward_needs_freshness
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.ambient_orientations
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.ambient_boundary_lifts
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.newRepl_orientations
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.newRepl_lifts
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piLanguage_elaborated
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_name
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_core_reading
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_erased_sides
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCore_reduced
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCore_core
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piLanguage_coreDeclarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExtrusion_undeclared
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_coreDeclaration
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_reduced
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_misdeclared
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExchange_conflicting_freshness
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExtrusion_bound_freshness
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExtrusion_free_freshness
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piExtrusion_declared_reduced
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCoreExchange_declared
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCoreForward_not_by_capture
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piPresented_step_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCore_step_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCore_capture_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCanonical_step_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.piCanonical_declaredEquationsRead
#print axioms Mettapedia.GSLT.Compilation.Uniform.ScopeExtrusionControls.pi_inward_reference
