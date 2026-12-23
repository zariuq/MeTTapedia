module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Guards

/-!
# Requests, replies and binding sites of the public reading, on codes, with the rule as an input

The public reading sends a step premise's request through the frame of the premise, enters the names the request
introduces, reads the reply back, and computes the frames of the rule and of its quantified bodies from the rule. With
the rule, the frame, the premise and the bindings as inputs, the request (`request_computable'`), the outputs and the
resolution of a reply (`outputs_computable'`, `resolve_computable'`), the level of a premise (`level_computable`), the
frame after a premise and inside a quantified body (`next_computable'`, `localSites_computable`), the frame at which a
rule starts (`start_computable'`), and matching a rule's left side (`matchLeft_computable'`) are computable on codes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth mergeBindings mergeBindingsWith matchPatternReading
  OccurrenceReading)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments? implicitCapture instantiateValue? recoverValue?)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments?)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address Inputs moveBVars inPlaceDepth stepDepth premiseSites
  bodySites stepEndpoints isBase dependencySites applyBindingsMoved? applyBindingsMovedList? restSpliceMoved?
  ruleReading declaredReading)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq patternBEq lookup_computable mergeBindings_computable
  captureDepth_computable optionString_casesOn nat_max instantiateBVar_computable allSome allSome_computable
  allSome_cons mapM_eq_allSome getD_map_const spliceMovedValue)
open CodeComputable

/-! ## Depths and sites of premises -/

theorem inPlaceDepth_computable : CodeComputable₂ inPlaceDepth :=
  (casesOn (pattern := fun x : Pattern × Pattern => x.2) (onBVar := fun _ _ => 0)
    (onFVar := fun x name => (captureDepth name 0 x.1).getD 0) (onApply := fun _ _ _ => 0)
    (onLambda := fun _ _ _ => 0) (onMultiLambda := fun _ _ _ _ => 0) (onSubst := fun _ _ _ => 0)
    (onCollection := fun _ _ _ _ => 0) snd (const 0)
    (option_getD (captureDepth_computable.comp (pair (pair snd (const 0)) (fst.comp fst))) (const 0))
    (const 0) (const 0) (const 0) (const 0) (const 0)).of_eq fun x => by
    rcases x with ⟨sites, pattern⟩
    cases pattern <;> rfl

theorem stepDepth_computable : CodeComputable₂ stepDepth :=
  (premise_cases (premise := fun x : Pattern × Premise => x.2) (onFresh := fun _ _ => 0)
    (onCongruence := fun x source _ => inPlaceDepth x.1 source)
    (onScoped := fun x step => max step.binders.length (inPlaceDepth x.1 step.source))
    (onQuery := fun _ _ _ => 0) (onForAll := fun _ _ _ _ => 0) snd (const 0)
    (inPlaceDepth_computable.comp (pair (fst.comp fst) (fst.comp snd)))
    (nat_max (list_length (fst.comp (scoped_fields.comp snd)))
      (inPlaceDepth_computable.comp (pair (fst.comp fst) (fst.comp (snd.comp (snd.comp (scoped_fields.comp snd)))))))
    (const 0) (const 0)).of_eq fun x => by
    rcases x with ⟨sites, premise⟩
    cases premise <;> rfl

theorem premiseSites_computable : CodeComputable₂ premiseSites :=
  (premise_cases (premise := fun x : List Pattern × Premise => x.2) (onFresh := fun _ _ => [])
    (onCongruence := fun x source target =>
      [Pattern.multiLambda (stepDepth (.apply "" x.1) (.congruence source target)) [] target])
    (onScoped := fun x step => [Pattern.multiLambda (stepDepth (.apply "" x.1) (.scopedStep step)) [] step.target])
    (onQuery := fun _ _ arguments => arguments) (onForAll := fun _ _ _ _ => []) snd (const [])
    (list_cons (multiLambda (stepDepth_computable.comp (pair (apply (const "") (fst.comp fst))
      (congruence_computable.comp snd))) (const []) (snd.comp snd)) (const []))
    (list_cons (multiLambda (stepDepth_computable.comp (pair (apply (const "") (fst.comp fst))
      (scoped_computable.comp snd))) (const []) (snd.comp (snd.comp (snd.comp (scoped_fields.comp snd))))) (const []))
    (snd.comp snd) (const [])).of_eq fun x => by
    rcases x with ⟨sites, premise⟩
    cases premise <;> rfl
where
  congruence_computable : CodeComputable fun x : Pattern × Pattern => Premise.congruence x.1 x.2 :=
    ⟨fun n => Nat.pair 1 n, Primrec₂.natPair.to_comp.comp (Computable.const 1) Computable.id, fun _ => rfl⟩
  scoped_computable : CodeComputable fun step : ScopedStepPremise => Premise.scopedStep step :=
    ⟨fun n => Nat.pair 2 n, Primrec₂.natPair.to_comp.comp (Computable.const 2) Computable.id, fun _ => rfl⟩

theorem bodySites_computable :
    CodeComputable fun x : Pattern × String × String => bodySites x.1 x.2.1 x.2.2 :=
  apply (const "") (list_cons (multiLambda (option_getD (captureDepth_computable.comp (pair (pair (fst.comp snd)
    (const 0)) fst)) (const 0)) (const []) (EngineCoded.fvar_computable.comp (snd.comp snd))) (list_cons fst (const [])))

theorem stepEndpoints_computable : CodeComputable stepEndpoints :=
  (premise_cases (premise := fun p : Premise => p) (onFresh := fun _ _ => (none : Option (Pattern × Pattern)))
    (onCongruence := fun _ source target => some (source, target))
    (onScoped := fun _ step => some (step.source, step.target)) (onQuery := fun _ _ _ => none)
    (onForAll := fun _ _ _ _ => none) CodeComputable.id option_none (option_some snd)
    (option_some (pair (fst.comp (snd.comp (snd.comp (scoped_fields.comp snd))))
      (snd.comp (snd.comp (snd.comp (scoped_fields.comp snd))))))
    option_none option_none).of_eq fun p => by cases p <;> rfl

theorem isBase_computable : CodeComputable isBase :=
  (premise_cases (premise := fun p : Premise => p) (onFresh := fun _ _ => true)
    (onCongruence := fun _ _ _ => false) (onScoped := fun _ _ => false) (onQuery := fun _ _ _ => true)
    (onForAll := fun _ _ _ _ => false) CodeComputable.id (const true) (const false) (const false) (const true)
    (const false)).of_eq fun p => by cases p <;> rfl

/-! ## Entering the names a request introduces -/

theorem eraseDupsLoop_eq {β : Type} [BEq β] (r : β → β → Bool) : ∀ (members kept : List β),
    List.eraseDupsBy.loop r members kept =
      (members.foldl (fun kept member => if kept.any (r member) then kept else member :: kept) kept).reverse
  | [], kept => rfl
  | member :: members, kept => by
      simp only [List.eraseDupsBy.loop, List.foldl_cons]
      cases found : kept.any (r member)
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact eraseDupsLoop_eq r members (member :: kept)
      · simp only [↓reduceIte]
        exact eraseDupsLoop_eq r members kept

/-- **Removing repeated members is computable on codes** when comparing two members is. -/
theorem eraseDups_computable_of {β : Type} [Coded β] [BEq β] (same : CodeComputable₂ fun left right : β => left == right) :
    CodeComputable fun members : List β => members.eraseDups :=
  (list_reverse (list_foldl (start := fun _ => ([] : List β))
    (step := fun (_ : List β) (kept : List β) (member : β) =>
      if kept.any (fun other => member == other) then kept else member :: kept)
    CodeComputable.id (const [])
    (CodeComputable.ite (list_any (fst.comp snd) (same.comp (pair (snd.comp (snd.comp fst)) snd)))
      (fst.comp snd) (list_cons (snd.comp snd) (fst.comp snd))))).of_eq fun members => by
    simp only [List.eraseDups, List.eraseDupsBy]
    rw [eraseDupsLoop_eq]

/-- **Removing repeated names is computable on codes.** -/
theorem eraseDups_computable : CodeComputable fun names : List String => names.eraseDups :=
  eraseDups_computable_of stringBEq

theorem missing_computable' : CodeComputable₂ Inputs.missing :=
  (eraseDups_computable.comp (list_filter (freeFvarNames_computable.comp snd)
    (option_isSome (lookup_computable.comp (pair (fst.comp fst) snd)) |> CodeComputable.not |>.of_eq fun x => by
      cases x.1.1.lookup x.2 <;> rfl))).of_eq fun _ => rfl

theorem additions_computable' : CodeComputable₂ Inputs.additions := by
  have image : CodeComputable₂ fun (x : List String × Bindings) (name : String) =>
      (x.2.lookup name).map fun p => (name, p) :=
    option_map (image := fun (y : (List String × Bindings) × String) (p : Pattern) => (y.2, p))
      (lookup_computable.comp (pair (snd.comp fst) snd)) (pair (snd.comp fst) snd)
  refine (CodeComputable.ite (list_all (test := fun (x : List String × Bindings) (name : String) =>
      ((x.2.lookup name).map fun p => (name, p)).isSome) fst (option_isSome image))
    (option_some (list_filterMap (image := fun (x : List String × Bindings) (name : String) =>
      (x.2.lookup name).map fun p => (name, p)) fst image))
    option_none).of_eq fun x => ?_
  simp only [Inputs.additions]
  rw [mapM_option_eq]

theorem enter_computable' :
    CodeComputable fun x : Bindings × Pattern × Bindings => Inputs.schematic.enter? x.1 x.2.1 x.2.2 :=
  (bindOf (fun (x : Bindings × Pattern × Bindings) extra => mergeBindings x.1 extra)
    (additions_computable'.comp (pair (missing_computable'.comp (pair fst (fst.comp snd))) (snd.comp snd)))
    (mergeBindings_computable.comp (pair (fst.comp fst) snd))).of_eq fun _ => rfl

/-! ## The capture convention, with the binding sites as an input -/

/-- What a moved splice reads: the binding sites, the depth, the kind, the name and the value. -/
abbrev SpliceMovedInput := Pattern × ℕ × CollType × String × Pattern

theorem spliceMovedValue_computable' :
    CodeComputable fun x : SpliceMovedInput => spliceMovedValue x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have stuck : CodeComputable fun x : SpliceMovedInput =>
      (some ([], some x.2.2.2.1) : Option (List Pattern × Option String)) :=
    option_some (pair (const []) (someString_computable.comp (fst.comp (snd.comp (snd.comp snd)))))
  have movedOut : CodeComputable fun y : SpliceMovedInput × CollType × List Pattern × Option String =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (captureDepth y.1.2.2.2.1 0 y.1.1)
        (some (y.2.2.1, none)) fun dc =>
          (allSome (y.2.2.1.map (moveBVars dc y.1.2.1))).map fun moved => (moved, none) :=
    option_casesOn (captureDepth_computable.comp (pair (pair (fst.comp (snd.comp (snd.comp (snd.comp fst))))
        (const 0)) (fst.comp fst)))
      (option_some (pair (fst.comp (snd.comp snd)) (const none)))
      (option_map (image := fun (_ : (SpliceMovedInput × CollType × List Pattern × Option String) × ℕ)
          (moved : List Pattern) => (moved, (none : Option String)))
        (allSome_computable.comp (list_map (fst.comp (snd.comp (snd.comp fst)))
          (moveBVars_computable'.comp (pair (snd.comp fst) (pair (fst.comp (snd.comp (fst.comp (fst.comp fst)))) snd)))))
        (pair snd (const none)))
  refine (casesOn (pattern := fun x : SpliceMovedInput => x.2.2.2.2)
    (onBVar := fun x _ => (some ([], some x.2.2.2.1) : Option (List Pattern × Option String)))
    (onFVar := fun x _ => some ([], some x.2.2.2.1)) (onApply := fun x _ _ => some ([], some x.2.2.2.1))
    (onLambda := fun x _ _ => some ([], some x.2.2.2.1)) (onMultiLambda := fun x _ _ _ => some ([], some x.2.2.2.1))
    (onSubst := fun x _ _ => some ([], some x.2.2.2.1))
    (onCollection := fun x boundKind elements boundRest =>
      if (boundRest.isNone && boundKind == x.2.2.1) = true then
        Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (captureDepth x.2.2.2.1 0 x.1)
          (some (elements, none)) fun dc =>
            (allSome (elements.map (moveBVars dc x.2.1))).map fun moved => (moved, none)
      else some ([], some x.2.2.2.1))
    (snd.comp (snd.comp (snd.comp snd))) (stuck.comp fst) (stuck.comp fst) (stuck.comp fst) (stuck.comp fst)
    (stuck.comp fst) (stuck.comp fst)
    (CodeComputable.ite (CodeComputable.and (optionStringIsNone.comp (snd.comp (snd.comp snd)))
        (collTypeBEq.comp (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp fst))))))
      movedOut (stuck.comp fst))).of_eq fun x => ?_
  rcases x with ⟨lhs, depth, kind, name, value⟩
  cases value with
  | collection boundKind elements boundRest =>
      cases boundRest with
      | none =>
          simp only [spliceMovedValue, Option.isNone_none, Bool.true_and]
          by_cases same : boundKind = kind
          · subst same
            simp only [beq_self_eq_true, ↓reduceIte]
            cases captureDepth name 0 lhs <;> rfl
          · have differ : (boundKind == kind) = false := by simpa using same
            simp [differ]
      | some other => rfl
  | _ => rfl

theorem restSpliceMoved_computable' :
    CodeComputable fun x : Pattern × Bindings × ℕ × CollType × Option String =>
      restSpliceMoved? x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have named : CodeComputable fun y : (Pattern × Bindings × ℕ × CollType × Option String) × String =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String)) (y.1.2.1.find? (·.1 == y.2))
        (some ([], some y.2)) fun entry => spliceMovedValue y.1.1 y.1.2.2.1 y.1.2.2.2.1 y.2 entry.2 :=
    option_casesOn (found_computable'.comp (pair (fst.comp (snd.comp fst)) snd))
      (option_some (pair (const []) (someString_computable.comp snd)))
      (spliceMovedValue_computable'.comp (pair (fst.comp (fst.comp fst)) (pair (fst.comp (snd.comp (snd.comp (fst.comp fst))))
        (pair (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))) (pair (snd.comp fst) (snd.comp snd))))))
  refine (optionString_casesOn (onNone := fun _ => some ([], none))
    (onSome := fun (x : Pattern × Bindings × ℕ × CollType × Option String) name =>
      Option.casesOn (motive := fun _ => Option (List Pattern × Option String))
      (x.2.1.find? (·.1 == name)) (some ([], some name)) fun entry =>
        spliceMovedValue x.1 x.2.2.1 x.2.2.2.1 name entry.2)
    (snd.comp (snd.comp (snd.comp snd))) (const (some ([], none))) named).of_eq fun x => ?_
  rcases x with ⟨lhs, bindings, depth, kind, rest⟩
  cases rest with
  | none => rfl
  | some name => exact (EngineCoded.restSpliceMoved?_some lhs bindings depth kind name).symm

theorem applyBindingsMovedList_eq (lhs : Pattern) (bindings : Bindings) (depth : ℕ) : ∀ patterns : List Pattern,
    applyBindingsMovedList? lhs bindings depth patterns =
      allSome (patterns.map (applyBindingsMoved? lhs bindings depth))
  | [] => rfl
  | pattern :: patterns => by
      rw [List.map_cons, allSome_cons, ← applyBindingsMovedList_eq lhs bindings depth patterns]
      simp only [applyBindingsMovedList?]

/-- The parameter of the capture convention: the binding sites and the bindings, with a child address and the
depth. -/
abbrev MovedParameter := (Pattern × Bindings) × List ℕ × ℕ

/-- What the combination of the capture convention at a node reads. -/
abbrev MovedNode := MovedParameter × Pattern × List (Option Pattern)

/-- The instance of a node by the capture convention from the instances of its parts. -/
def movedCombine (p : MovedParameter) (pattern : Pattern) (values : List (Option Pattern)) : Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) pattern (fun index => some (.bvar index))
    (fun name => Option.casesOn (motive := fun _ => Option Pattern) (p.1.2.find? (·.1 == name)) (some (.fvar name))
      fun entry => Option.casesOn (motive := fun _ => Option Pattern) (captureDepth name 0 p.1.1) (some entry.2)
        fun dc => moveBVars dc p.2.2 entry.2)
    (fun label _ => (allSome values).map (.apply label))
    (fun binder _ => (values.headD none).map (.lambda binder))
    (fun arity binders _ => (values.headD none).map (.multiLambda arity binders))
    (fun _ _ => (values.getD 1 none).bind fun r => (values.getD 0 none).map fun b => Substitution.instantiateBVar r b)
    (fun kind _ rest => (allSome values).bind fun es => (restSpliceMoved? p.1.1 p.1.2 p.2.2 kind rest).map
      fun spliced => .collection kind (es ++ spliced.1) spliced.2)

theorem moved_node (p : MovedParameter) (pattern : Pattern) :
    applyBindingsMoved? p.1.1 p.1.2 p.2.2 pattern = movedCombine p pattern ((placeCalls p pattern).map fun call =>
      applyBindingsMoved? call.1.1.1 call.1.1.2 call.1.2.2 call.2) := by
  rcases p with ⟨⟨lhs, bindings⟩, path, depth⟩
  cases pattern with
  | bvar index => simp [applyBindingsMoved?, movedCombine]
  | fvar name =>
      simp only [applyBindingsMoved?, movedCombine]
      cases bindings.find? (·.1 == name) with
      | none => rfl
      | some entry => cases captureDepth name 0 lhs <;> rfl
  | apply label arguments =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      rw [map_range_getD (applyBindingsMoved? lhs bindings depth)]
      simp only [applyBindingsMoved?, movedCombine]
      rw [← applyBindingsMovedList_eq]
  | lambda binder body => simp [applyBindingsMoved?, movedCombine, placeCalls, parts, partBinders]
  | multiLambda arity binders body => simp [applyBindingsMoved?, movedCombine, placeCalls, parts, partBinders]
  | subst body replacement =>
      simp only [applyBindingsMoved?, movedCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append]
  | collection kind elements rest =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      rw [map_range_getD (applyBindingsMoved? lhs bindings depth)]
      simp only [applyBindingsMoved?, movedCombine]
      rw [← applyBindingsMovedList_eq]

theorem movedCombine_computable :
    CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => movedCombine x.1 x.2.1 x.2.2 := by
  have lhs : CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => x.1.1.1 := fst.comp (fst.comp fst)
  have bs : CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => x.1.1.2 := snd.comp (fst.comp fst)
  have depth : CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => x.1.2.2 :=
    snd.comp (snd.comp fst)
  have values : CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => x.2.2 := snd.comp snd
  have every := allSome_computable.comp values
  have first : CodeComputable fun x : MovedParameter × Pattern × List (Option Pattern) => x.2.2.headD none :=
    (list_headI values).of_eq fun x => by cases x.2.2 <;> rfl
  have named : CodeComputable fun y : (MovedParameter × Pattern × List (Option Pattern)) × String =>
      Option.casesOn (motive := fun _ => Option Pattern) (y.1.1.1.2.find? (·.1 == y.2)) (some (.fvar y.2))
        fun entry => Option.casesOn (motive := fun _ => Option Pattern) (captureDepth y.2 0 y.1.1.1.1) (some entry.2)
          fun dc => moveBVars dc y.1.1.2.2 entry.2 :=
    option_casesOn (found_computable'.comp (pair (bs.comp fst) snd)) (option_some (EngineCoded.fvar_computable.comp snd))
      (option_casesOn (captureDepth_computable.comp (pair (pair (snd.comp fst) (const 0)) (lhs.comp (fst.comp fst))))
        (option_some (snd.comp snd))
        (moveBVars_computable'.comp (pair snd (pair (depth.comp (fst.comp (fst.comp fst))) (snd.comp (snd.comp fst))))))
  exact (casesOn (pattern := fun x : MovedParameter × Pattern × List (Option Pattern) => x.2.1)
    (onBVar := fun _ index => some (Pattern.bvar index))
    (onFVar := fun x name => Option.casesOn (motive := fun _ => Option Pattern) (x.1.1.2.find? (·.1 == name))
      (some (.fvar name)) fun entry => Option.casesOn (motive := fun _ => Option Pattern) (captureDepth name 0 x.1.1.1)
        (some entry.2) fun dc => moveBVars dc x.1.2.2 entry.2)
    (onApply := fun x label _ => (allSome x.2.2).map (.apply label))
    (onLambda := fun x binder _ => (x.2.2.headD none).map (.lambda binder))
    (onMultiLambda := fun x arity binders _ => (x.2.2.headD none).map (.multiLambda arity binders))
    (onSubst := fun x _ _ => (x.2.2.getD 1 none).bind fun r => (x.2.2.getD 0 none).map fun b =>
      Substitution.instantiateBVar r b)
    (onCollection := fun x kind _ rest => (allSome x.2.2).bind fun es =>
      (restSpliceMoved? x.1.1.1 x.1.1.2 x.1.2.2 kind rest).map fun spliced =>
        .collection kind (es ++ spliced.1) spliced.2)
    (fst.comp snd) (option_some (bvar snd)) named
    (option_map (image := fun (y : MovedNode × String × List Pattern) values => Pattern.apply y.2.1 values)
      (every.comp fst) (apply (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : MovedNode × Option String × Pattern) body => Pattern.lambda y.2.1 body)
      (first.comp fst) (lambda (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : MovedNode × ℕ × List String × Pattern) body => Pattern.multiLambda y.2.1 y.2.2.1 body)
      (first.comp fst) (multiLambda (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) snd))
    (bindOf (fun (y : MovedNode × Pattern × Pattern) r =>
        (y.1.2.2.getD 0 none).map fun b => Substitution.instantiateBVar r b)
      (list_getD none (values.comp fst) (const 1))
      (option_map (image := fun (z : (MovedNode × Pattern × Pattern) × Pattern) b => Substitution.instantiateBVar z.2 b)
        (list_getD none (values.comp (fst.comp fst)) (const 0)) (instantiateBVar_computable.comp (pair (snd.comp fst) snd))))
    (bindOf (fun (y : MovedNode × CollType × List Pattern × Option String) es =>
        (restSpliceMoved? y.1.1.1.1 y.1.1.1.2 y.1.1.2.2 y.2.1 y.2.2.2).map fun spliced =>
          Pattern.collection y.2.1 (es ++ spliced.1) spliced.2) (every.comp fst)
      (option_map (image := fun (z : (MovedNode × CollType × List Pattern × Option String) × List Pattern)
          (spliced : List Pattern × Option String) => Pattern.collection z.1.2.1 (z.2 ++ spliced.1) spliced.2)
        (restSpliceMoved_computable'.comp (pair (lhs.comp (fst.comp fst)) (pair (bs.comp (fst.comp fst)) (pair
          (depth.comp (fst.comp fst)) (pair (fst.comp (snd.comp fst)) (snd.comp (snd.comp (snd.comp fst))))))))
        (collection (fst.comp (snd.comp (fst.comp fst))) (list_append (snd.comp fst) (fst.comp snd)) (snd.comp snd))))).of_eq
    fun _ => rfl

/-- **Instantiation by the capture convention is computable on codes** in the binding sites, the bindings, the depth
and the pattern. -/
theorem applyBindingsMoved_computable' :
    CodeComputable fun x : Pattern × Bindings × ℕ × Pattern => applyBindingsMoved? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  ((structural (value := fun (p : MovedParameter) pattern => applyBindingsMoved? p.1.1 p.1.2 p.2.2 pattern)
    (calls := placeCalls) (combine := movedCombine) moved_node placeCalls_smaller placeCalls_computable
    movedCombine_computable).comp (pair (pair (pair fst (fst.comp snd)) (pair (const []) (fst.comp (snd.comp snd))))
      (snd.comp (snd.comp snd)))).of_eq fun _ => rfl

/-! ## Requests and replies -/

theorem send_computable' :
    CodeComputable fun x : Frame × Bindings × ℕ × Pattern => Inputs.schematic.send x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (option_casesOn (onNone := fun (x : Frame × Bindings × ℕ × Pattern) => applyBindingsMoved? x.1.sites x.2.1 x.2.2.1 x.2.2.2)
    (onSome := fun (x : Frame × Bindings × ℕ × Pattern) (_ : Address) => x.1.instantiate 0 x.2.1 [] x.2.2.1 x.2.2.2)
    (frame_address.comp fst)
    (applyBindingsMoved_computable'.comp (pair (frame_sites.comp fst) snd))
    (instantiate_computable'.comp (pair (fst.comp fst) (pair (const 0) (pair (fst.comp (snd.comp fst)) (pair (const [])
      (pair (fst.comp (snd.comp (snd.comp fst))) (snd.comp (snd.comp (snd.comp fst)))))))))).of_eq fun x => by
    simp only [Inputs.send]
    cases x.1.address <;> rfl

/-- **The request of a step premise is computable on codes** in the frame, the bindings, the level, the source and
the recorded bindings. -/
theorem request_computable' :
    CodeComputable fun x : Frame × Bindings × ℕ × Pattern × Bindings =>
      Inputs.schematic.request? x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (bindOf (fun (x : Frame × Bindings × ℕ × Pattern × Bindings) known => Inputs.schematic.send x.1 known x.2.2.1 x.2.2.2.1)
    (enter_computable'.comp (pair (fst.comp snd) (pair (fst.comp (snd.comp (snd.comp snd))) (snd.comp (snd.comp (snd.comp snd))))))
    (send_computable'.comp (pair (fst.comp fst) (pair snd (pair (fst.comp (snd.comp (snd.comp fst)))
      (fst.comp (snd.comp (snd.comp (snd.comp fst))))))))).of_eq fun _ => rfl

/-- **The resolution of a reply is computable on codes** in the bindings, the source, the matched and the recorded
bindings. -/
theorem resolve_computable' :
    CodeComputable fun x : Bindings × Pattern × Bindings × Bindings =>
      Inputs.schematic.resolve? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (bindOf (fun (x : Bindings × Pattern × Bindings × Bindings) known =>
      mergeBindingsWith ReferenceStep.Frame.agrees known x.2.2.1)
    (enter_computable'.comp (pair fst (pair (fst.comp snd) (snd.comp (snd.comp snd)))))
    ((mergeBindingsWith_computable agrees_computable).comp (pair snd (fst.comp (snd.comp (snd.comp fst)))))).of_eq
    fun _ => rfl

/-- The reading of an occurrence at its binding site. -/
theorem atBinding_computable :
    ReadingComputable' (γ := Pattern) Inputs.atBinding :=
  (moveBVars_computable'.comp (pair (fst.comp (snd.comp (snd.comp snd))) (pair (option_getD
    (captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0)) fst)) (const 0))
    (snd.comp (snd.comp (snd.comp snd)))))).of_eq fun _ => rfl

/-- The reading of a reply at a frame, for port `1`. -/
theorem replyReading : ReadingComputable' (γ := Frame × Bindings) fun p => p.1.compareAt p.2 1 :=
  compareReading'.comp (pair (pair (fst.comp fst) (pair (snd.comp fst) (const 1))) snd)

/-- **The bindings a reply is read as are computable on codes** in the frame, the depth, the target, the value and
the entered bindings. -/
theorem outputs_computable' :
    CodeComputable fun x : Frame × ℕ × Pattern × Pattern × Option Bindings =>
      Inputs.schematic.outputs x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have atSites : CodeComputable fun x : Frame × ℕ × Pattern × Pattern × Option Bindings =>
      matchPatternReading ReferenceStep.Frame.agrees (Inputs.atBinding x.1.sites) [] x.2.1 x.2.2.1 x.2.2.2.1 :=
    (matchReading_computable (γ := Pattern) agrees_computable atBinding_computable).comp
      (pair (frame_sites.comp fst) (pair (const []) (pair (fst.comp snd) (pair (fst.comp (snd.comp snd))
        (fst.comp (snd.comp (snd.comp snd)))))))
  have compared : CodeComputable fun y : (Frame × ℕ × Pattern × Pattern × Option Bindings) × Bindings =>
      matchPatternReading ReferenceStep.Frame.agrees (y.1.1.compareAt y.2 1) [] y.1.2.1 y.1.2.2.1 y.1.2.2.2.1 :=
    (matchReading_computable (γ := Frame × Bindings) agrees_computable replyReading).comp
      (pair (pair (fst.comp fst) snd) (pair (const []) (pair (fst.comp (snd.comp fst)) (pair
        (fst.comp (snd.comp (snd.comp fst))) (fst.comp (snd.comp (snd.comp (snd.comp fst))))))))
  refine (option_casesOn (onNone := fun (x : Frame × ℕ × Pattern × Pattern × Option Bindings) =>
      matchPatternReading ReferenceStep.Frame.agrees
      (Inputs.atBinding x.1.sites) [] x.2.1 x.2.2.1 x.2.2.2.1)
    (onSome := fun (x : Frame × ℕ × Pattern × Pattern × Option Bindings) (_ : Address) =>
      Option.casesOn (motive := fun _ => List Bindings) x.2.2.2.2 [] fun bs =>
        matchPatternReading ReferenceStep.Frame.agrees (x.1.compareAt bs 1) [] x.2.1 x.2.2.1 x.2.2.2.1)
    (frame_address.comp fst) atSites
    (option_casesOn (snd.comp (snd.comp (snd.comp (snd.comp fst)))) (const []) (compared.comp (pair (fst.comp fst) snd)))).of_eq
    fun x => by
    simp only [Inputs.outputs]
    cases x.1.address with
    | none => rfl
    | some a => cases x.2.2.2.2 <;> rfl

/-! ## The level of a premise and the frame after it -/

/-- The depth a premise states: its local binders beyond the frame's depth. -/
def statedDepth (f : Frame) (premise : Premise) : ℕ :=
  casePremise (fun _ => f.depth) (fun _ _ => f.depth) (fun step => f.depth + step.binders.length)
    (fun _ _ => f.depth) (fun _ _ _ => f.depth) premise

theorem level_eq (f : Frame) (premise : Premise) :
    Inputs.schematic.level f premise =
      if f.address.any Address.appliedSource then statedDepth f premise
      else if f.depth = 0 then stepDepth f.sites premise
      else max (statedDepth f premise) (stepDepth f.sites premise) := by
  have stated : (match premise with
      | .scopedStep step => f.depth + step.binders.length
      | _ => f.depth) = statedDepth f premise := by
    cases premise <;> rfl
  simp only [Inputs.level]
  cases premise <;> rfl

/-- **The level of a premise at a frame is computable on codes.** -/
theorem level_computable : CodeComputable₂ Inputs.schematic.level := by
  have stated : CodeComputable₂ statedDepth :=
    premise_cases (premise := fun x : Frame × Premise => x.2) snd (frame_depth.comp (fst.comp fst))
      (frame_depth.comp (fst.comp fst))
      (nat_add (frame_depth.comp (fst.comp fst)) (list_length (fst.comp (scoped_fields.comp snd))))
      (frame_depth.comp (fst.comp fst)) (frame_depth.comp (fst.comp fst))
  have applied : CodeComputable fun x : Frame × Premise => x.1.address.any Address.appliedSource :=
    (option_casesOn (onNone := fun _ => false) (onSome := fun (_ : Frame × Premise) (a : Address) => a.appliedSource)
      (frame_address.comp fst)
      (const false) (appliedSource_computable.comp snd)).of_eq fun x => by cases x.1.address <;> rfl
  have depthOf : CodeComputable fun x : Frame × Premise => stepDepth x.1.sites x.2 :=
    stepDepth_computable.comp (pair (frame_sites.comp fst) snd)
  refine (CodeComputable.ite applied stated (CodeComputable.ite (nat_eq (frame_depth.comp fst) (const 0)) depthOf
    (nat_max stated depthOf))).of_eq fun x => ?_
  rw [level_eq]
  by_cases zero : x.1.depth = 0 <;> simp [zero]

/-- **The frame after a premise is computable on codes.** -/
theorem next_computable' : CodeComputable Inputs.schematic.next :=
  (frame_mk.comp (pair frame_sites (pair (option_map (image := fun (_ : Frame) (a : Address) => a.next) frame_address
    (next_computable.comp snd))
    frame_depth))).of_eq fun _ => rfl

/-! ## The frame of a quantified body -/

theorem inputSites_computable : CodeComputable Inputs.inputSites :=
  (option_casesOn (onNone := fun _ => ([] : List Pattern))
    (onSome := fun (_ : Premise) (endpoints : Pattern × Pattern) => endpoints.1.freeFvarNames.map Pattern.fvar)
    stepEndpoints_computable (const [])
    (list_map (freeFvarNames_computable.comp (fst.comp snd)) (EngineCoded.fvar_computable.comp snd))).of_eq fun p => by
    simp only [Inputs.inputSites]
    cases stepEndpoints p <;> rfl

/-- The answer sites of a premise in a quantified body at a positive depth. -/
def localAnswers (here : Pattern) (d : ℕ) (premise : Premise) : List Pattern :=
  casePremise (fun _ => []) (fun s t => [.multiLambda (max d (inPlaceDepth here s)) [] t])
    (fun step => [.multiLambda (max (d + step.binders.length) (inPlaceDepth here step.source)) [] step.target])
    (fun _ args => args.map (Pattern.multiLambda d [])) (fun _ _ _ => []) premise

theorem localAnswers_computable :
    CodeComputable fun x : Pattern × ℕ × Premise => localAnswers x.1 x.2.1 x.2.2 :=
  premise_cases (premise := fun x : Pattern × ℕ × Premise => x.2.2) (snd.comp snd) (const [])
    (list_cons (multiLambda (nat_max (fst.comp (snd.comp fst)) (inPlaceDepth_computable.comp (pair (fst.comp fst)
      (fst.comp snd)))) (const []) (snd.comp snd)) (const []))
    (list_cons (multiLambda (nat_max (nat_add (fst.comp (snd.comp fst)) (list_length (fst.comp (scoped_fields.comp snd))))
      (inPlaceDepth_computable.comp (pair (fst.comp fst) (fst.comp (snd.comp (snd.comp (scoped_fields.comp snd)))))))
      (const []) (snd.comp (snd.comp (snd.comp (scoped_fields.comp snd))))) (const []))
    (list_map (snd.comp snd) (multiLambda (fst.comp (snd.comp (fst.comp fst))) (const []) snd))
    (const [])

/-- What the frame of a quantified body reads: the outer frame, the collection, the parameter and the body. -/
abbrev LocalInput := Frame × String × String × Premise

/-- The depth of the members of a quantified body. -/
def localDepth (x : LocalInput) : ℕ := max x.1.depth ((captureDepth x.2.1 0 x.1.sites).getD 0)

/-- The sites of the members of a quantified body. -/
def localHere (x : LocalInput) : Pattern := bodySites x.1.sites x.2.1 x.2.2.1

/-- The sites of the inputs of the body. -/
def localInputs (x : LocalInput) : List Pattern :=
  if localDepth x = 0 then Inputs.inputSites x.2.2.2
  else (Inputs.inputSites x.2.2.2).map (Pattern.multiLambda (localDepth x) [])

/-- The sites of the answers of the body. -/
def localAnswerSites (x : LocalInput) : List Pattern :=
  if localDepth x = 0 then premiseSites [localHere x] x.2.2.2 else localAnswers (localHere x) (localDepth x) x.2.2.2

theorem localSites_eq (x : LocalInput) :
    Inputs.schematic.localSites x.1 x.2.1 x.2.2.1 x.2.2.2 =
      ⟨.apply "" (localHere x :: (localInputs x ++ localAnswerSites x)), x.1.address.map (Address.under x.2.2.1),
        localDepth x⟩ := by
  rcases x with ⟨outer, collection, parameter, premise⟩
  simp only [Inputs.localSites, localInputs, localAnswerSites, localDepth, localHere]
  by_cases zero : max outer.depth ((captureDepth collection 0 outer.sites).getD 0) = 0
  · simp only [zero, ↓reduceIte]
  · simp only [zero, ↓reduceIte, localAnswers]
    cases premise <;> rfl

theorem localDepth_computable : CodeComputable localDepth :=
  (nat_max (frame_depth.comp fst)
    (option_getD (captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0)) (frame_sites.comp fst)))
      (const 0))).of_eq fun _ => rfl

theorem localHere_computable : CodeComputable localHere :=
  (bodySites_computable.comp (pair (frame_sites.comp fst) (pair (fst.comp snd) (fst.comp (snd.comp snd))))).of_eq
    fun _ => rfl

theorem localInputs_computable : CodeComputable localInputs := by
  have inputs : CodeComputable fun x : LocalInput => Inputs.inputSites x.2.2.2 :=
    inputSites_computable.comp (snd.comp (snd.comp snd))
  exact (CodeComputable.ite (nat_eq localDepth_computable (const 0)) inputs
    (list_map (image := fun (x : LocalInput) (p : Pattern) => Pattern.multiLambda (localDepth x) [] p) inputs
      (multiLambda (localDepth_computable.comp fst) (const []) snd))).of_eq fun x => by
    unfold localInputs
    by_cases z : localDepth x = 0 <;> simp [z]

theorem localAnswerSites_computable : CodeComputable localAnswerSites :=
  (CodeComputable.ite (nat_eq localDepth_computable (const 0))
    (premiseSites_computable.comp (pair (list_cons localHere_computable (const [])) (snd.comp (snd.comp snd))))
    (localAnswers_computable.comp (pair localHere_computable (pair localDepth_computable (snd.comp (snd.comp snd)))))).of_eq
    fun x => by
    unfold localAnswerSites
    by_cases z : localDepth x = 0 <;> simp [z]

/-- The sites of a quantified body. -/
def localPlaces (x : LocalInput) : Pattern := .apply "" (localHere x :: (localInputs x ++ localAnswerSites x))

/-- The address of a quantified body. -/
def localAddress (x : LocalInput) : Option Address := x.1.address.map (Address.under x.2.2.1)

theorem localPlaces_computable : CodeComputable localPlaces :=
  (apply (const "") (list_cons localHere_computable (list_append localInputs_computable localAnswerSites_computable))).of_eq
    fun _ => rfl

-- The composition is elaborated before it is compared with its statement (`.of_eq`): elaborated against the
-- statement, the unifier unfolds `Address.under` to a structure and compares its fields, past any heartbeat budget.
theorem localAddress_computable : CodeComputable localAddress := by
  have under : CodeComputable fun y : LocalInput × Address => Address.under y.1.2.2.1 y.2 :=
    (under_computable.comp (pair (fst.comp (snd.comp (snd.comp fst))) snd)).of_eq fun _ => rfl
  exact (option_map (image := fun (x : LocalInput) (a : Address) => Address.under x.2.2.1 a) (frame_address.comp fst)
    under).of_eq fun _ => rfl

/-- **The frame of a quantified body is computable on codes** in the outer frame, the collection, the parameter and
the body. -/
theorem localSites_computable :
    CodeComputable fun x : LocalInput => Inputs.schematic.localSites x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (frame_mk.comp (pair localPlaces_computable (pair localAddress_computable localDepth_computable))).of_eq
    fun x => (localSites_eq x).symm

/-! ## The frame at which a rule starts -/

theorem sitesOf_computable :
    CodeComputable fun x : Pattern × List Premise => Inputs.schematic.sitesOf x.1 x.2 :=
  (apply (const "") (list_foldl (start := fun (x : Pattern × List Premise) => [x.1])
    (step := fun (_ : Pattern × List Premise) (seen : List Pattern) (premise : Premise) =>
      seen ++ Inputs.inputSites premise ++ premiseSites seen premise) snd
    (list_cons fst (const []))
    (list_append (list_append (fst.comp snd) (inputSites_computable.comp (snd.comp snd)))
      (premiseSites_computable.comp (pair (fst.comp snd) (snd.comp snd)))))).of_eq fun _ => rfl

theorem sites_computable : CodeComputable Inputs.schematic.sites := by
  have observed : CodeComputable fun r : RewriteRule => Inputs.schematic.sitesOf r.left r.premises :=
    sitesOf_computable.comp (pair rule_left rule_premises)
  refine (CodeComputable.ite (isEmpty_computable'.comp dependencySites_computable) observed
    (apply (const "") (list_append dependencySites_computable (list_cons observed (const []))))).of_eq fun r => ?_
  simp only [Inputs.sites]
  cases dependencySites r <;> rfl

/-- **The frame at which a rule starts is computable on codes in the rule.** -/
theorem start_computable' : CodeComputable Inputs.schematic.start :=
  (frame_mk.comp (pair sites_computable (pair start_computable (const 0)))).of_eq fun _ => rfl

/-! ## Matching a rule's left side -/

/-- The declared reading of a rule, in terms of the recovered body. -/
def declaredRead (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) (path : List ℕ) (depth : ℕ)
    (value : Pattern) : Option Pattern :=
  (dependencies? spec name).bind fun dependencies => (arguments? rule spec name .left path).bind fun arguments =>
    (recoveredBody dependencies depth arguments (value.looseBVarRange - depth) value).bind fun body =>
      (bindingArguments? rule spec ((captureDepth name 0 rule.left).getD 0) name).bind fun binding =>
        instantiateValue? ⟨dependencies, value.looseBVarRange - depth, body⟩ (value.looseBVarRange - depth)
          ((captureDepth name 0 rule.left).getD 0) binding

theorem declaredReading_eq (rule : RewriteRule) (spec : RuleBindingSpec) (name : String) (path : List ℕ)
    (depth : ℕ) (value : Pattern) :
    declaredReading rule spec name path depth value = declaredRead rule spec name path depth value := by
  simp only [declaredReading, declaredRead, recoverValue?_eq, Option.bind_eq_bind, Option.bind_map]
  rfl

/-- What a left reading reads: the rule and the declaration, then the name, address, depth and value. -/
abbrev LeftInput := (RewriteRule × RuleBindingSpec) × String × List ℕ × ℕ × Pattern

theorem declaredRead_computable :
    CodeComputable fun x : LeftInput => declaredRead x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have reach : CodeComputable fun x : LeftInput => x.2.2.2.2.looseBVarRange - x.2.2.2.1 :=
    nat_sub (EngineCoded.looseBVarRange_computable.comp (snd.comp (snd.comp (snd.comp snd)))) (fst.comp (snd.comp (snd.comp snd)))
  have capture : CodeComputable fun x : LeftInput => (captureDepth x.2.1 0 x.1.1.left).getD 0 :=
    option_getD (captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0)) (rule_left.comp (fst.comp fst))))
      (const 0)
  have instanceStep : CodeComputable fun w : (((LeftInput × List TypeExpr) × List Pattern) × Pattern) × List Pattern =>
      instantiateValue? ⟨w.1.1.1.2, w.1.1.1.1.2.2.2.2.looseBVarRange - w.1.1.1.1.2.2.2.1, w.1.2⟩
        (w.1.1.1.1.2.2.2.2.looseBVarRange - w.1.1.1.1.2.2.2.1) ((captureDepth w.1.1.1.1.2.1 0 w.1.1.1.1.1.1.left).getD 0)
        w.2 :=
    instantiateValue_computable.comp (pair (pair (snd.comp (fst.comp (fst.comp fst))) (pair
      (reach.comp (fst.comp (fst.comp (fst.comp fst)))) (snd.comp fst)))
      (pair (reach.comp (fst.comp (fst.comp (fst.comp fst)))) (pair (capture.comp (fst.comp (fst.comp (fst.comp fst)))) snd)))
  have bindingStep : CodeComputable fun z : ((LeftInput × List TypeExpr) × List Pattern) × Pattern =>
      (bindingArguments? z.1.1.1.1.1 z.1.1.1.1.2 ((captureDepth z.1.1.1.2.1 0 z.1.1.1.1.1.left).getD 0) z.1.1.1.2.1).bind
        fun binding => instantiateValue? ⟨z.1.1.2, z.1.1.1.2.2.2.2.looseBVarRange - z.1.1.1.2.2.2.1, z.2⟩
          (z.1.1.1.2.2.2.2.looseBVarRange - z.1.1.1.2.2.2.1) ((captureDepth z.1.1.1.2.1 0 z.1.1.1.1.1.left).getD 0)
          binding :=
    bindOf (fun (z : ((LeftInput × List TypeExpr) × List Pattern) × Pattern) binding =>
        instantiateValue? ⟨z.1.1.2, z.1.1.1.2.2.2.2.looseBVarRange - z.1.1.1.2.2.2.1, z.2⟩
          (z.1.1.1.2.2.2.2.looseBVarRange - z.1.1.1.2.2.2.1) ((captureDepth z.1.1.1.2.1 0 z.1.1.1.1.1.left).getD 0) binding)
      (bindingArguments_computable.comp (pair (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (pair
        (snd.comp (fst.comp (fst.comp (fst.comp fst)))) (pair (capture.comp (fst.comp (fst.comp fst)))
          (fst.comp (snd.comp (fst.comp (fst.comp fst))))))))
      instanceStep
  have bodyStep : CodeComputable fun y : (LeftInput × List TypeExpr) × List Pattern =>
      (recoveredBody y.1.2 y.1.1.2.2.2.1 y.2 (y.1.1.2.2.2.2.looseBVarRange - y.1.1.2.2.2.1) y.1.1.2.2.2.2).bind
        fun body => (bindingArguments? y.1.1.1.1 y.1.1.1.2 ((captureDepth y.1.1.2.1 0 y.1.1.1.1.left).getD 0)
          y.1.1.2.1).bind fun binding => instantiateValue? ⟨y.1.2, y.1.1.2.2.2.2.looseBVarRange - y.1.1.2.2.2.1, body⟩
            (y.1.1.2.2.2.2.looseBVarRange - y.1.1.2.2.2.1) ((captureDepth y.1.1.2.1 0 y.1.1.1.1.left).getD 0) binding :=
    bindOf (fun (y : (LeftInput × List TypeExpr) × List Pattern) body =>
        (bindingArguments? y.1.1.1.1 y.1.1.1.2 ((captureDepth y.1.1.2.1 0 y.1.1.1.1.left).getD 0) y.1.1.2.1).bind
          fun binding => instantiateValue? ⟨y.1.2, y.1.1.2.2.2.2.looseBVarRange - y.1.1.2.2.2.1, body⟩
            (y.1.1.2.2.2.2.looseBVarRange - y.1.1.2.2.2.1) ((captureDepth y.1.1.2.1 0 y.1.1.1.1.left).getD 0) binding)
      (recoveredBody_computable'.comp (pair (pair (snd.comp fst) (pair (fst.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))
        snd)) (pair (reach.comp (fst.comp fst)) (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst))))))))
      bindingStep
  exact (bindOf (fun (x : LeftInput) dependencies => (arguments? x.1.1 x.1.2 x.2.1 .left x.2.2.1).bind fun arguments =>
      (recoveredBody dependencies x.2.2.2.1 arguments (x.2.2.2.2.looseBVarRange - x.2.2.2.1) x.2.2.2.2).bind fun body =>
        (bindingArguments? x.1.1 x.1.2 ((captureDepth x.2.1 0 x.1.1.left).getD 0) x.2.1).bind fun binding =>
          instantiateValue? ⟨dependencies, x.2.2.2.2.looseBVarRange - x.2.2.2.1, body⟩
            (x.2.2.2.2.looseBVarRange - x.2.2.2.1) ((captureDepth x.2.1 0 x.1.1.left).getD 0) binding)
    (dependencies_computable.comp (pair (snd.comp fst) (fst.comp snd)))
    (bindOf (fun (y : LeftInput × List TypeExpr) arguments =>
        (recoveredBody y.2 y.1.2.2.2.1 arguments (y.1.2.2.2.2.looseBVarRange - y.1.2.2.2.1) y.1.2.2.2.2).bind fun body =>
          (bindingArguments? y.1.1.1 y.1.1.2 ((captureDepth y.1.2.1 0 y.1.1.1.left).getD 0) y.1.2.1).bind fun binding =>
            instantiateValue? ⟨y.2, y.1.2.2.2.2.looseBVarRange - y.1.2.2.2.1, body⟩
              (y.1.2.2.2.2.looseBVarRange - y.1.2.2.2.1) ((captureDepth y.1.2.1 0 y.1.1.1.left).getD 0) binding)
      (arguments_computable.comp (pair (fst.comp (fst.comp fst)) (pair (snd.comp (fst.comp fst)) (pair
        (fst.comp (snd.comp fst)) (pair (const RulePatternSite.left) (fst.comp (snd.comp (snd.comp fst))))))))
      bodyStep)).of_eq fun _ => rfl

/-- The reading of a rule's left side, in terms of its parts. -/
def leftRead (rule : RewriteRule) (name : String) (path : List ℕ) (depth : ℕ) (value : Pattern) : Option Pattern :=
  Option.casesOn (motive := fun _ => Option Pattern) rule.bindings (Inputs.atBinding rule.left name path depth value)
    fun spec => if implicitCapture rule spec name then Inputs.atBinding rule.left name path depth value
      else declaredRead rule spec name path depth value

theorem leftValue_eq (rule : RewriteRule) :
    Inputs.schematic.leftValue rule = leftRead rule := by
  funext name path depth value
  unfold leftRead Inputs.leftValue
  cases bound : rule.bindings with
  | none => rfl
  | some spec =>
      simp only [ruleReading, bound]
      by_cases implicit : implicitCapture rule spec name = true
      · simp only [implicit, ↓reduceIte]
      · simp only [implicit, Bool.false_eq_true, ↓reduceIte, declaredReading_eq]

theorem leftReading : ReadingComputable' (γ := RewriteRule) leftRead := by
  have atLeft : CodeComputable fun x : RewriteRule × String × List ℕ × ℕ × Pattern =>
      Inputs.atBinding x.1.left x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
    atBinding_computable.comp (pair (rule_left.comp fst) snd)
  exact option_casesOn (rule_bindings.comp fst) atLeft
    (CodeComputable.ite (implicitCapture_computable.comp (pair (fst.comp fst) (pair snd (fst.comp (snd.comp fst)))))
      (atLeft.comp fst) (declaredRead_computable.comp (pair (pair (fst.comp fst) snd) (snd.comp fst))))

/-- **Matching a rule's left side in the public reading is computable on codes** in the rule and the source. -/
theorem matchLeft_computable' : CodeComputable₂ Inputs.schematic.matchLeft :=
  ((matchReading_computable (γ := RewriteRule) agrees_computable leftReading).comp
    (pair fst (pair (const []) (pair (const 0) (pair (rule_left.comp fst) snd))))).of_eq fun x => by
    simp only [Inputs.matchLeft, Inputs.equality, leftValue_eq]

#print axioms request_computable'
#print axioms outputs_computable'
#print axioms localSites_computable
#print axioms start_computable'
#print axioms matchLeft_computable'

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
