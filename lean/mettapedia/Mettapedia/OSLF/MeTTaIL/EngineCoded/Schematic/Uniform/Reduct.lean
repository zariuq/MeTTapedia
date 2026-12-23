module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform.Inputs

/-!
# The reduct of a rule in the public reading, on codes, with the rule as an input

The public reduct of a rule (`ReferenceStep.ruleReduct?` read schematically) instantiates the rule's right side at its
final bindings: by the capture convention when the rule declares nothing, by the finished conclusion of its output
frame when its result must be computed from the bindings, and otherwise by the scoped instantiation at the contextual
values of its bindings (`DeclaredInstantiation.declaredReduct?`). Contextual values are coded by their fields. With the
rule and the bindings as inputs, the contextual value of a binding (`contextualValue_computable`), the assignment of a
list of bindings (`assignment_computable`), the scoped instantiation at any assignment (`instantiateWith_computable'`,
`reduct_computable`), whether a declaration reads by capture (`readsSpec_computable`), and the reduct itself
(`ruleReduct_computable'`) are computable on codes.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings captureDepth)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.PatternCode.CodeComputable'
open Mettapedia.OSLF.MeTTaIL.RuleBinding (dependencies? arguments? implicitCapture instantiateValue? recoverValue?
  ContextualValue)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (bindingArguments? contextualValue? assignment support
  lookup_assignment declaredReduct?)
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (Assignment lookup reduct? instantiateWith? instantiateArgsWith?)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (spineOccurrences captureSpine)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame Address Inputs captureSites captureSitesOf captureOf
  readsByCapture computedResult outputFrame premiseSites)
open Mettapedia.OSLF.MeTTaIL.EngineCoded (stringBEq patternBEq captureDepth_computable optionString_casesOn nat_le
  nat_max allSome allSome_computable instantiateBVar_computable getD_map_const spliceInstance?
  spliceInstance?_computable looseBVarRange_computable)
open CodeComputable

/-! ## Contextual values -/

instance : Coded ContextualValue := ⟨fun v => code (v.dependencies, v.ambient, v.body)⟩

theorem contextual_fields : CodeComputable fun v : ContextualValue => (v.dependencies, v.ambient, v.body) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

theorem contextual_mk : CodeComputable fun x : List TypeExpr × ℕ × Pattern =>
    ({ dependencies := x.1, ambient := x.2.1, body := x.2.2 } : ContextualValue) :=
  ⟨fun n => n, Computable.id, fun _ => rfl⟩

/-- **The instance of a contextual value at an occurrence is computable on codes.** -/
theorem instanceOf_computable :
    CodeComputable fun x : ContextualValue × ℕ × ℕ × List Pattern => instantiateValue? x.1 x.2.1 x.2.2.1 x.2.2.2 :=
  (instantiateValue_computable.comp (pair (contextual_fields.comp fst) snd)).of_eq fun x => by
    rcases x with ⟨⟨dependencies, ambient, body⟩, rest⟩
    rfl

/-- The contextual value of a binding, in terms of the body it recovers. -/
def contextualOf (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : ℕ) (name : String)
    (value : Pattern) : Option ContextualValue :=
  if value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient then
    (dependencies? spec name).bind fun dependencies =>
      (bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name).bind fun binding =>
        (recoveredBody dependencies ((captureDepth name 0 sites).getD 0) binding
          (value.looseBVarRange - (captureDepth name 0 sites).getD 0) value).map fun body =>
            ⟨dependencies, ambient, body⟩
  else none

theorem contextualValue_eq (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : ℕ)
    (name : String) (value : Pattern) :
    contextualValue? rule spec sites ambient name value = contextualOf rule spec sites ambient name value := by
  simp only [contextualValue?, contextualOf, recoverValue?_eq, Option.bind_eq_bind]
  by_cases within : value.looseBVarRange - (captureDepth name 0 sites).getD 0 ≤ ambient
  · simp only [within, ↓reduceIte]
    cases dependencies? spec name with
    | none => rfl
    | some dependencies =>
        simp only [Option.bind_some]
        cases bindingArguments? rule spec ((captureDepth name 0 sites).getD 0) name with
        | none => rfl
        | some binding =>
            simp only [Option.bind_some]
            cases recoveredBody dependencies ((captureDepth name 0 sites).getD 0) binding
              (value.looseBVarRange - (captureDepth name 0 sites).getD 0) value <;> rfl
  · simp only [within, ↓reduceIte]

/-- What a contextual value reads: the rule, the declaration, the binding sites, the ambient context, the name and
the value. -/
abbrev ContextualInput := RewriteRule × RuleBindingSpec × Pattern × ℕ × String × Pattern

/-- **The contextual value of a binding is computable on codes in all its data.** -/
theorem contextualValue_computable :
    CodeComputable fun x : ContextualInput => contextualValue? x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2.1 x.2.2.2.2.2 := by
  have capture : CodeComputable fun x : ContextualInput => (captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0 :=
    option_getD (captureDepth_computable.comp (pair (pair (fst.comp (snd.comp (snd.comp (snd.comp snd)))) (const 0))
      (fst.comp (snd.comp snd)))) (const 0)
  have reach : CodeComputable fun x : ContextualInput =>
      x.2.2.2.2.2.looseBVarRange - (captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0 :=
    nat_sub (looseBVarRange_computable.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))) capture
  have recovered : CodeComputable fun z : (ContextualInput × List TypeExpr) × List Pattern =>
      (recoveredBody z.1.2 ((captureDepth z.1.1.2.2.2.2.1 0 z.1.1.2.2.1).getD 0) z.2
        (z.1.1.2.2.2.2.2.looseBVarRange - (captureDepth z.1.1.2.2.2.2.1 0 z.1.1.2.2.1).getD 0) z.1.1.2.2.2.2.2).map
        fun body => (⟨z.1.2, z.1.1.2.2.2.1, body⟩ : ContextualValue) :=
    option_map (image := fun (z : (ContextualInput × List TypeExpr) × List Pattern) (body : Pattern) =>
        (⟨z.1.2, z.1.1.2.2.2.1, body⟩ : ContextualValue))
      (recoveredBody_computable'.comp (pair (pair (snd.comp fst) (pair (capture.comp (fst.comp fst)) snd))
        (pair (reach.comp (fst.comp fst)) (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (fst.comp fst)))))))))
      (contextual_mk.comp (pair (snd.comp (fst.comp fst)) (pair (fst.comp (snd.comp (snd.comp (snd.comp
        (fst.comp (fst.comp fst)))))) snd)))
  have bound : CodeComputable fun y : ContextualInput × List TypeExpr =>
      (bindingArguments? y.1.1 y.1.2.1 ((captureDepth y.1.2.2.2.2.1 0 y.1.2.2.1).getD 0) y.1.2.2.2.2.1).bind fun binding =>
        (recoveredBody y.2 ((captureDepth y.1.2.2.2.2.1 0 y.1.2.2.1).getD 0) binding
          (y.1.2.2.2.2.2.looseBVarRange - (captureDepth y.1.2.2.2.2.1 0 y.1.2.2.1).getD 0) y.1.2.2.2.2.2).map
          fun body => (⟨y.2, y.1.2.2.2.1, body⟩ : ContextualValue) :=
    bindOf (fun (y : ContextualInput × List TypeExpr) binding =>
        (recoveredBody y.2 ((captureDepth y.1.2.2.2.2.1 0 y.1.2.2.1).getD 0) binding
          (y.1.2.2.2.2.2.looseBVarRange - (captureDepth y.1.2.2.2.2.1 0 y.1.2.2.1).getD 0) y.1.2.2.2.2.2).map
          fun body => (⟨y.2, y.1.2.2.2.1, body⟩ : ContextualValue))
      (bindingArguments_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst)) (pair (capture.comp fst)
        (fst.comp (snd.comp (snd.comp (snd.comp (snd.comp fst)))))))))
      recovered
  refine (CodeComputable.ite (nat_le reach (fst.comp (snd.comp (snd.comp snd))))
    (bindOf (fun (x : ContextualInput) dependencies =>
        (bindingArguments? x.1 x.2.1 ((captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0) x.2.2.2.2.1).bind fun binding =>
          (recoveredBody dependencies ((captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0) binding
            (x.2.2.2.2.2.looseBVarRange - (captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0) x.2.2.2.2.2).map
            fun body => (⟨dependencies, x.2.2.2.1, body⟩ : ContextualValue))
      (dependencies_computable.comp (pair (fst.comp snd) (fst.comp (snd.comp (snd.comp (snd.comp snd)))))) bound)
    option_none).of_eq fun x => ?_
  rw [contextualValue_eq]
  unfold contextualOf
  by_cases within : x.2.2.2.2.2.looseBVarRange - (captureDepth x.2.2.2.2.1 0 x.2.2.1).getD 0 ≤ x.2.2.2.1 <;>
    simp [within]

/-! ## Assignments -/

/-- **The value an assignment gives a name is computable on codes.** -/
theorem assignmentLookup_computable : CodeComputable₂ lookup :=
  (option_map (image := fun (_ : Assignment × String) (entry : String × ContextualValue) => entry.2)
    (list_find? (members := fun x : Assignment × String => x.1)
      (test := fun (x : Assignment × String) (entry : String × ContextualValue) => entry.1 == x.2) fst
      (stringBEq.comp (pair (fst.comp snd) (snd.comp fst)))) (snd.comp snd)).of_eq fun _ => rfl

/-- The assignment of a list of bindings, one binding at a time from the last. -/
theorem assignment_foldr (rule : RewriteRule) (spec : RuleBindingSpec) (sites : Pattern) (ambient : ℕ) :
    ∀ bindings : Bindings, assignment rule spec sites ambient bindings =
      bindings.foldr (fun entry later => Option.casesOn (motive := fun _ => Assignment)
        (contextualValue? rule spec sites ambient entry.1 entry.2) (later.filter fun kept => kept.1 != entry.1)
        fun contextual => (entry.1, contextual) :: later.filter fun kept => kept.1 != entry.1) []
  | [] => rfl
  | (name, value) :: rest => by
      simp only [assignment, List.foldr_cons, ← assignment_foldr rule spec sites ambient rest]
      cases contextualValue? rule spec sites ambient name value <;> rfl

/-- **The assignment of the contextual values of bindings is computable on codes in all its data.** -/
theorem assignment_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × Pattern × ℕ × Bindings =>
      assignment x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 := by
  have later : CodeComputable fun y : (RewriteRule × RuleBindingSpec × Pattern × ℕ × Bindings) ×
      (String × Pattern) × Assignment => y.2.2.filter fun kept => kept.1 != y.2.1.1 :=
    list_filter (snd.comp snd) (CodeComputable.not (stringBEq.comp (pair (fst.comp snd) (fst.comp (fst.comp (snd.comp
      fst))))))
  refine (list_foldr (start := fun _ => ([] : Assignment))
    (step := fun (x : RewriteRule × RuleBindingSpec × Pattern × ℕ × Bindings) (entry : String × Pattern)
      (rest : Assignment) => Option.casesOn (motive := fun _ => Assignment)
        (contextualValue? x.1 x.2.1 x.2.2.1 x.2.2.2.1 entry.1 entry.2) (rest.filter fun kept => kept.1 != entry.1)
        fun contextual => (entry.1, contextual) :: rest.filter fun kept => kept.1 != entry.1)
    (snd.comp (snd.comp (snd.comp snd))) (const [])
    (option_casesOn (contextualValue_computable.comp (pair (fst.comp fst) (pair (fst.comp (snd.comp fst))
        (pair (fst.comp (snd.comp (snd.comp fst))) (pair (fst.comp (snd.comp (snd.comp (snd.comp fst))))
          (pair (fst.comp (fst.comp snd)) (snd.comp (fst.comp snd))))))))
      later (list_cons (pair (fst.comp (fst.comp (snd.comp fst))) snd) (later.comp fst)))).of_eq fun x =>
    (assignment_foldr x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2).symm

/-! ## The scoped instantiation at an assignment -/

/-- What a scoped instantiation reads besides the address and the depth: the rule, the declaration, the site, the
ambient context and the assignment. -/
abbrev ReductContext := RewriteRule × RuleBindingSpec × RulePatternSite × ℕ × Assignment

/-- The instance at an occurrence of the value an assignment gives a name. -/
def boundInstance (c : ReductContext) (name : String) (path : List ℕ) (depth : ℕ) : Option Pattern :=
  (lookup c.2.2.2.2 name).bind fun value => (arguments? c.1 c.2.1 name c.2.2.1 path).bind fun arguments =>
    instantiateValue? value c.2.2.2.1 depth arguments

theorem boundInstance_computable :
    CodeComputable fun x : ReductContext × String × List ℕ × ℕ => boundInstance x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have x : CodeComputable fun y : (ReductContext × String × List ℕ × ℕ) × ContextualValue => y.1 := fst
  have rule := fst.comp (fst.comp x)
  have spec := fst.comp (snd.comp (fst.comp x))
  have site := fst.comp (snd.comp (snd.comp (fst.comp x)))
  have ambient := fst.comp (snd.comp (snd.comp (snd.comp (fst.comp x))))
  have name := fst.comp (snd.comp x)
  have path := fst.comp (snd.comp (snd.comp x))
  have depth := snd.comp (snd.comp (snd.comp x))
  exact bindOf (fun (x : ReductContext × String × List ℕ × ℕ) value =>
      (arguments? x.1.1 x.1.2.1 x.2.1 x.1.2.2.1 x.2.2.1).bind fun arguments =>
        instantiateValue? value x.1.2.2.2.1 x.2.2.2 arguments)
    (assignmentLookup_computable.comp (pair (snd.comp (snd.comp (snd.comp (snd.comp fst)))) (fst.comp snd)))
    (bindOf (fun (y : (ReductContext × String × List ℕ × ℕ) × ContextualValue) arguments =>
        instantiateValue? y.2 y.1.1.2.2.2.1 y.1.2.2.2 arguments)
      (arguments_computable.comp (pair rule (pair spec (pair name (pair site path)))))
      (instanceOf_computable.comp (pair (snd.comp fst) (pair (ambient.comp fst) (pair (depth.comp fst) snd)))))

/-- The parameter of a scoped instantiation. -/
abbrev ReductParameter := ReductContext × List ℕ × ℕ

/-- What the combination of a scoped instantiation at a node reads. -/
abbrev ScopedNode := ReductParameter × Pattern × List (Option Pattern)

/-- The scoped instantiation of a pattern at the assignment of a context. -/
def scopedAt (p : ReductParameter) (pattern : Pattern) : Option Pattern :=
  instantiateWith? Substitution.instantiateBVar p.1.1 p.1.2.1 p.1.2.2.2.1 p.1.2.2.1 p.2.1 p.2.2 p.1.2.2.2.2 pattern

theorem instantiateArgsWith_eq (c : ReductContext) (path : List ℕ) (depth : ℕ) (i : ℕ) (patterns : List Pattern) :
    instantiateArgsWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1 c.2.2.1 path depth c.2.2.2.2 i patterns =
      allSome ((List.range patterns.length).map fun j =>
        scopedAt (c, path ++ [i + j], depth) (patterns.getD j (.bvar 0))) :=
  indexed_eq (run := fun i patterns => instantiateArgsWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1
      c.2.2.1 path depth c.2.2.2.2 i patterns)
    (g := fun i pattern => scopedAt (c, path ++ [i], depth) pattern) (fun _ => by simp [instantiateArgsWith?])
    (fun i t ts => by simp only [instantiateArgsWith?]; exact bind_pure_cons _ _) i patterns

/-- The scoped instantiation of a node from those of its parts. -/
def scopedCombine (p : ReductParameter) (pattern : Pattern) (values : List (Option Pattern)) : Option Pattern :=
  @Pattern.casesOn (fun _ => Option Pattern) pattern (fun index => some (.bvar index))
    (fun name => boundInstance p.1 name p.2.1 p.2.2)
    (fun label _ => (allSome values).map (.apply label))
    (fun binder _ => (values.headD none).map (.lambda binder))
    (fun arity binders _ => (values.headD none).map (.multiLambda arity binders))
    (fun _ _ => (values.getD 0 none).bind fun body => (values.getD 1 none).map fun replacement =>
      Substitution.instantiateBVar replacement body)
    (fun kind elements rest => (allSome values).bind fun explicit =>
      Option.casesOn (motive := fun _ => Option Pattern) rest (some (.collection kind explicit none)) fun name =>
        (boundInstance p.1 name (p.2.1 ++ [elements.length]) p.2.2).bind (spliceInstance? kind explicit))

theorem scoped_node (p : ReductParameter) (pattern : Pattern) :
    scopedAt p pattern = scopedCombine p pattern ((placeCalls p pattern).map fun call => scopedAt call.1 call.2) := by
  rcases p with ⟨c, path, depth⟩
  cases pattern with
  | bvar index => simp [scopedAt, instantiateWith?, scopedCombine]
  | fvar name =>
      simp only [scopedAt, instantiateWith?, scopedCombine, boundInstance, Option.bind_eq_bind]
  | apply label arguments =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      rw [scopedAt]
      simp only [instantiateWith?, scopedCombine]
      rw [instantiateArgsWith_eq c path depth 0 arguments]
      simp only [Nat.zero_add, Option.bind_eq_bind]
      cases allSome ((List.range arguments.length).map fun j => scopedAt (c, path ++ [j], depth)
        (arguments.getD j (.bvar 0))) <;> rfl
  | lambda binder body =>
      simp only [scopedAt, instantiateWith?, scopedCombine, placeCalls, parts, partBinders, Option.bind_eq_bind]
      simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.headD_cons]
      cases instantiateWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1 c.2.2.1 (path ++ [0]) (depth + 1)
        c.2.2.2.2 body <;> rfl
  | multiLambda arity binders body =>
      simp only [scopedAt, instantiateWith?, scopedCombine, placeCalls, parts, partBinders, Option.bind_eq_bind]
      simp only [List.length_singleton, List.range_one, List.map_cons, List.map_nil, List.getD_cons_zero,
        List.headD_cons]
      cases instantiateWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1 c.2.2.1 (path ++ [0]) (depth + arity)
        c.2.2.2.2 body <;> rfl
  | subst body replacement =>
      simp only [scopedAt, instantiateWith?, scopedCombine, placeCalls, parts, partBinders, List.length_cons,
        List.length_nil, List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
        List.getD_cons_zero, List.getD_cons_succ, Nat.add_zero, List.cons_append, Option.bind_eq_bind]
      cases instantiateWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1 c.2.2.1 (path ++ [0]) (depth + 1)
          c.2.2.2.2 body <;>
        cases instantiateWith? Substitution.instantiateBVar c.1 c.2.1 c.2.2.2.1 c.2.2.1 (path ++ [1]) depth
          c.2.2.2.2 replacement <;> rfl
  | collection kind elements rest =>
      simp only [placeCalls, parts, partBinders, getD_map_const, Nat.add_zero, List.map_map, Function.comp_def]
      cases rest with
      | none =>
          rw [scopedAt]
          simp only [instantiateWith?, scopedCombine]
          rw [instantiateArgsWith_eq c path depth 0 elements]
          simp only [Nat.zero_add, Option.bind_eq_bind]
      | some name =>
          rw [scopedAt]
          rw [EngineCoded.instantiateWith?_rest, instantiateArgsWith_eq c path depth 0 elements]
          simp only [scopedCombine, boundInstance, Nat.zero_add]

/-- **A rest spliced from its instance is computable on codes** in the kind, the explicit elements and the instance. -/
theorem spliceInstance_computable' :
    CodeComputable fun x : CollType × List Pattern × Pattern => spliceInstance? x.1 x.2.1 x.2.2 := by
  have spliced : CodeComputable fun y : (CollType × List Pattern × Pattern) × CollType × List Pattern × Option String =>
      if (y.2.1 == y.1.1) = true then some (Pattern.collection y.1.1 (y.1.2.1 ++ y.2.2.1) none) else none :=
    CodeComputable.ite (collTypeBEq.comp (pair (fst.comp snd) (fst.comp fst)))
      (option_some (collection (fst.comp fst) (list_append (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd)))
        (const none)))
      option_none
  refine (casesOn (pattern := fun x : CollType × List Pattern × Pattern => x.2.2)
    (onBVar := fun _ _ => (none : Option Pattern)) (onFVar := fun _ _ => none) (onApply := fun _ _ _ => none)
    (onLambda := fun _ _ _ => none) (onMultiLambda := fun _ _ _ _ => none) (onSubst := fun _ _ _ => none)
    (onCollection := fun x actualKind residual rest => Option.casesOn (motive := fun _ => Option Pattern) rest
      (if (actualKind == x.1) = true then some (.collection x.1 (x.2.1 ++ residual) none) else none) fun _ => none)
    (snd.comp snd) (const none) (const none) (const none) (const none) (const none) (const none)
    (optionString_casesOn (snd.comp (snd.comp snd)) spliced (const none))).of_eq fun x => ?_
  rcases x with ⟨kind, explicit, instance'⟩
  cases instance' with
  | collection actualKind residual rest => cases rest <;> rfl
  | _ => rfl

/-- What the collection case of a scoped instantiation reads: the node, then the kind, the explicit elements and the
rest of the collection. -/
abbrev CollectionNode := ScopedNode × CollType × List Pattern × Option String

/-- The collection case of a scoped instantiation, once its explicit elements are instantiated: the rest, if any, is
spliced from its instance. -/
def restAt (y : CollectionNode) (explicit : List Pattern) : Option Pattern :=
  Option.casesOn (motive := fun _ => Option Pattern) y.2.2.2 (some (.collection y.2.1 explicit none)) fun name =>
    (boundInstance y.1.1.1 name (y.1.1.2.1 ++ [y.2.2.1.length]) y.1.1.2.2).bind (spliceInstance? y.2.1 explicit)

/-- The rest of a collection at its instance. -/
def restInstance (w : (CollectionNode × List Pattern) × String) : Option Pattern :=
  (boundInstance w.1.1.1.1.1 w.2 (w.1.1.1.1.2.1 ++ [w.1.1.2.2.1.length]) w.1.1.1.1.2.2).bind
    (spliceInstance? w.1.1.2.1 w.1.2)

theorem restInstance_computable : CodeComputable restInstance :=
  (bindOf (fun (w : (CollectionNode × List Pattern) × String) (instance' : Pattern) =>
      spliceInstance? w.1.1.2.1 w.1.2 instance')
    (boundInstance_computable.comp (pair (fst.comp (fst.comp (fst.comp (fst.comp fst)))) (pair snd (pair
      (list_append (fst.comp (snd.comp (fst.comp (fst.comp (fst.comp fst))))) (list_cons (list_length
        (fst.comp (snd.comp (snd.comp (fst.comp fst))))) (const [])))
      (snd.comp (snd.comp (fst.comp (fst.comp (fst.comp fst)))))))))
    (spliceInstance_computable'.comp (pair (fst.comp (snd.comp (fst.comp (fst.comp fst))))
      (pair (snd.comp (fst.comp fst)) snd)))).of_eq fun _ => rfl

theorem restAt_computable : CodeComputable₂ restAt :=
  (optionString_casesOn (onSome := fun (z : CollectionNode × List Pattern) (name : String) => restInstance (z, name))
    (snd.comp (snd.comp (snd.comp fst)))
    (option_some (collection (fst.comp (snd.comp fst)) snd (const none)))
    (restInstance_computable.comp (pair fst snd))).of_eq fun _ => rfl

theorem scopedCombine_computable :
    CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => scopedCombine x.1 x.2.1 x.2.2 := by
  have c : CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => x.1.1 := fst.comp fst
  have path : CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => x.1.2.1 :=
    fst.comp (snd.comp fst)
  have depth : CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => x.1.2.2 :=
    snd.comp (snd.comp fst)
  have values : CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => x.2.2 := snd.comp snd
  have every := allSome_computable.comp values
  have first : CodeComputable fun x : ReductParameter × Pattern × List (Option Pattern) => x.2.2.headD none :=
    (list_headI values).of_eq fun x => by cases x.2.2 <;> rfl
  have restCase : CodeComputable fun z : CollectionNode × List Pattern => restAt z.1 z.2 := restAt_computable
  exact (casesOn (pattern := fun x : ReductParameter × Pattern × List (Option Pattern) => x.2.1)
    (onBVar := fun _ index => some (Pattern.bvar index))
    (onFVar := fun x name => boundInstance x.1.1 name x.1.2.1 x.1.2.2)
    (onApply := fun x label _ => (allSome x.2.2).map (.apply label))
    (onLambda := fun x binder _ => (x.2.2.headD none).map (.lambda binder))
    (onMultiLambda := fun x arity binders _ => (x.2.2.headD none).map (.multiLambda arity binders))
    (onSubst := fun x _ _ => (x.2.2.getD 0 none).bind fun body => (x.2.2.getD 1 none).map fun replacement =>
      Substitution.instantiateBVar replacement body)
    (onCollection := fun x kind elements rest => (allSome x.2.2).bind fun explicit =>
      Option.casesOn (motive := fun _ => Option Pattern) rest (some (.collection kind explicit none)) fun name =>
        (boundInstance x.1.1 name (x.1.2.1 ++ [elements.length]) x.1.2.2).bind (spliceInstance? kind explicit))
    (fst.comp snd) (option_some (bvar snd))
    (boundInstance_computable.comp (pair (c.comp fst) (pair snd (pair (path.comp fst) (depth.comp fst)))))
    (option_map (image := fun (y : ScopedNode × String × List Pattern) values => Pattern.apply y.2.1 values)
      (every.comp fst) (apply (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : ScopedNode × Option String × Pattern) body => Pattern.lambda y.2.1 body)
      (first.comp fst) (lambda (fst.comp (snd.comp fst)) snd))
    (option_map (image := fun (y : ScopedNode × ℕ × List String × Pattern) body => Pattern.multiLambda y.2.1 y.2.2.1 body)
      (first.comp fst) (multiLambda (fst.comp (snd.comp fst)) (fst.comp (snd.comp (snd.comp fst))) snd))
    (bindOf (fun (y : ScopedNode × Pattern × Pattern) body =>
        (y.1.2.2.getD 1 none).map fun replacement => Substitution.instantiateBVar replacement body)
      (list_getD none (values.comp fst) (const 0))
      (option_map (image := fun (z : (ScopedNode × Pattern × Pattern) × Pattern) replacement =>
          Substitution.instantiateBVar replacement z.2)
        (list_getD none (values.comp (fst.comp fst)) (const 1)) (instantiateBVar_computable.comp (pair snd (snd.comp fst)))))
    (bindOf (fun (y : CollectionNode) (explicit : List Pattern) => restAt y explicit) (every.comp fst) restCase)).of_eq
    fun _ => rfl

/-- **The scoped instantiation at an assignment is computable on codes in all its data.** -/
theorem instantiateWith_computable' : CodeComputable₂ scopedAt :=
  structural (value := scopedAt) (calls := placeCalls) (combine := scopedCombine) scoped_node placeCalls_smaller
    placeCalls_computable scopedCombine_computable

theorem support_computable' : CodeComputable₂ support :=
  list_foldr (start := fun _ => 0)
    (step := fun (x : Pattern × Bindings) (entry : String × Pattern) (reach : ℕ) =>
      max (entry.2.looseBVarRange - (captureDepth entry.1 0 x.1).getD 0) reach) snd
    (const 0) (nat_max (nat_sub (looseBVarRange_computable.comp (snd.comp (fst.comp snd)))
      (option_getD (captureDepth_computable.comp (pair (pair (fst.comp (fst.comp snd)) (const 0)) (fst.comp fst)))
        (const 0))) (snd.comp snd))

/-- **The reduct of a rule at an assignment is computable on codes** in the rule, the declaration, the ambient context
and the assignment. -/
theorem reduct_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × ℕ × Assignment => reduct? x.1 x.2.1 x.2.2.1 x.2.2.2 := by
  have context : CodeComputable fun x : RewriteRule × RuleBindingSpec × ℕ × Assignment =>
      ((x.1, x.2.1, RulePatternSite.right, x.2.2.1, x.2.2.2) : ReductContext) :=
    pair fst (pair (fst.comp snd) (pair (const RulePatternSite.right) (pair (fst.comp (snd.comp snd))
      (snd.comp (snd.comp snd)))))
  exact (instantiateWith_computable'.comp (pair (pair context (pair (const []) (const 0)))
    (rule_right.comp fst))).of_eq fun _ => rfl

/-- **The declared reduct of a rule is computable on codes** in the rule, the declaration, the binding sites, the
ambient context and the bindings. -/
theorem declaredReduct_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × Pattern × ℕ × Bindings =>
      declaredReduct? x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 :=
  (reduct_computable.comp (pair fst (pair (fst.comp snd) (pair (fst.comp (snd.comp (snd.comp snd)))
    assignment_computable)))).of_eq fun _ => rfl

/-! ## Whether a declaration reads by capture -/

theorem captureSites_computable : CodeComputable captureSites :=
  (apply (const "") (list_foldl (start := fun (r : RewriteRule) => [r.left])
    (step := fun (_ : RewriteRule) (sites : List Pattern) (premise : Premise) => sites ++ premiseSites sites premise)
    rule_premises (list_cons rule_left (const [])) (list_append (fst.comp snd) (premiseSites_computable.comp
      (pair (fst.comp snd) (snd.comp snd)))))).of_eq fun _ => rfl

theorem captureOf_computable : CodeComputable₂ captureOf :=
  option_getD (captureDepth_computable.comp (pair (pair snd (const 0)) (captureSites_computable.comp fst))) (const 0)

/-- Whether an optional list of patterns is a given list. -/
theorem optionPatternsBEq : CodeComputable₂ fun (option : Option (List Pattern)) (patterns : List Pattern) =>
    option == some patterns :=
  (option_casesOn (onNone := fun _ => false)
    (onSome := fun (x : Option (List Pattern) × List Pattern) (found : List Pattern) => decide (found = x.2)) fst
    (const false)
    ((beq_of_injective (list_code_injective patternCode_injective')).comp (pair snd (snd.comp fst)))).of_eq
    fun x => by
    rcases x with ⟨option, patterns⟩
    cases option with
    | none => rfl
    | some found => exact Bool.eq_iff_iff.mpr (by simp)

/-- The test of an occurrence of a rule's right side reading by capture. -/
def placeTest (rule : RewriteRule) (spec : RuleBindingSpec) (place : String × List ℕ × ℕ) : Bool :=
  arguments? rule spec place.1 .right place.2.1 == some (captureSpine (captureOf rule place.1) place.2.2) &&
    bindingArguments? rule spec (captureOf rule place.1) place.1 ==
      some (captureSpine (captureOf rule place.1) (captureOf rule place.1)) &&
    (captureDepth place.1 0 (captureSites rule)).isSome &&
    decide (captureOf rule place.1 ≤ place.2.2)

/-- Whether a declaration reads by capture, as the test on the places of the right side's occurrences. -/
def readsSpec (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  ((spineOccurrences (fun _ => 0) .right [] 0 rule.right).map placeOf).all (placeTest rule spec)

theorem readsByCapture_of {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec) :
    readsByCapture rule = readsSpec rule spec := by
  unfold readsByCapture readsSpec
  rw [declared]
  simp only []
  rw [← places_capture (captureOf rule) (fun _ => 0) (patternCode rule.right + 1) (.right, [], 0) rule.right
    (Nat.lt_succ_self _), List.all_map]
  rfl

theorem placeTest_computable :
    CodeComputable fun x : (RewriteRule × RuleBindingSpec) × String × List ℕ × ℕ => placeTest x.1.1 x.1.2 x.2 := by
  have capture : CodeComputable fun x : (RewriteRule × RuleBindingSpec) × String × List ℕ × ℕ =>
      captureOf x.1.1 x.2.1 := captureOf_computable.comp (pair (fst.comp fst) (fst.comp snd))
  exact CodeComputable.and (CodeComputable.and (CodeComputable.and
    (optionPatternsBEq.comp (pair (arguments_computable.comp (pair (fst.comp fst) (pair (snd.comp fst) (pair
      (fst.comp snd) (pair (const RulePatternSite.right) (fst.comp (snd.comp snd)))))))
      (captureSpine_computable.comp (pair capture (snd.comp (snd.comp snd))))))
    (optionPatternsBEq.comp (pair (bindingArguments_computable.comp (pair (fst.comp fst) (pair (snd.comp fst)
      (pair capture (fst.comp snd))))) (captureSpine_computable.comp (pair capture capture)))))
    (option_isSome (captureDepth_computable.comp (pair (pair (fst.comp snd) (const 0))
      (captureSites_computable.comp (fst.comp fst))))))
    (nat_le capture (snd.comp (snd.comp snd)))

/-- **Whether a declaration reads by capture is computable on codes** in the rule and the declaration. -/
theorem readsSpec_computable : CodeComputable₂ readsSpec :=
  list_all (places_computable.comp (pair (const (RulePatternSite.right, ([] : List ℕ), (0 : ℕ))) (rule_right.comp fst)))
    placeTest_computable

/-- Whether a declared result is computed from the bindings, for a rule with that declaration. -/
def computedSpec (rule : RewriteRule) (spec : RuleBindingSpec) : Bool :=
  !readsSpec rule spec && (rule.right.freeFvarNames.any (implicitCapture rule spec) ||
    spec.occurrences.any fun u => u.site == .right && u.arguments.any fun p => !p.freeFvarNames.isEmpty)

theorem computedResult_of {rule : RewriteRule} {spec : RuleBindingSpec} (declared : rule.bindings = some spec) :
    computedResult rule spec = computedSpec rule spec := by
  unfold computedResult computedSpec
  rw [readsByCapture_of declared]

theorem computedSpec_computable : CodeComputable₂ computedSpec :=
  CodeComputable.and (CodeComputable.not readsSpec_computable)
    (CodeComputable.or (list_any (test := fun (x : RewriteRule × RuleBindingSpec) name => implicitCapture x.1 x.2 name)
        (freeFvarNames_computable.comp (rule_right.comp fst))
        (implicitCapture_computable.comp (pair (fst.comp fst) (pair (snd.comp fst) snd))))
      (list_any (test := fun (_ : RewriteRule × RuleBindingSpec) (u : MetavariableOccurrence) =>
          u.site == .right && u.arguments.any fun p => !p.freeFvarNames.isEmpty)
        (spec_occurrences.comp snd)
        (CodeComputable.and (siteBEq.comp (pair (occurrence_site.comp snd) (const RulePatternSite.right)))
          (list_any (occurrence_arguments.comp snd)
            (CodeComputable.not (isEmpty_computable'.comp (freeFvarNames_computable.comp snd)))))))

/-! ## The reduct of a rule -/

/-- The reduct of a rule with a declaration. -/
def declaredResult (rule : RewriteRule) (spec : RuleBindingSpec) (bindings : Bindings) : Option Pattern :=
  if computedSpec rule spec then (outputFrame rule spec).finish bindings [] 0 rule.right
  else declaredReduct? rule spec (Inputs.schematic.sites rule)
    (support (Inputs.schematic.sites rule) bindings) bindings

theorem ruleReduct_eq (rule : RewriteRule) (bindings : Bindings) :
    ReferenceStep.ruleReduct? rule bindings .schematic =
      Option.casesOn (motive := fun _ => Option Pattern) rule.bindings
        (ReferenceStep.applyBindingsMoved? (Inputs.schematic.sites rule) bindings 0 rule.right)
        fun spec => declaredResult rule spec bindings := by
  unfold ReferenceStep.ruleReduct?
  cases declared : rule.bindings with
  | none => rfl
  | some spec =>
      simp only [declaredResult, computedResult_of declared]

theorem outputFrame_computable : CodeComputable₂ outputFrame :=
  (frame_mk.comp (pair (sites_computable.comp fst) (pair (option_some (address_mk.comp (pair fst (pair snd (pair
    (const 0) (pair (const 0) (pair (const []) (const ReferenceStep.BindingPlace.occurrence)))))))) (const 0)))).of_eq
    fun _ => rfl

theorem declaredResult_computable :
    CodeComputable fun x : RewriteRule × RuleBindingSpec × Bindings => declaredResult x.1 x.2.1 x.2.2 :=
  CodeComputable.ite (computedSpec_computable.comp (pair fst (fst.comp snd)))
    (finish_computable'.comp (pair (outputFrame_computable.comp (pair fst (fst.comp snd))) (pair (snd.comp snd)
      (pair (const []) (pair (const 0) (rule_right.comp fst))))))
    (declaredReduct_computable.comp (pair fst (pair (fst.comp snd) (pair (sites_computable.comp fst) (pair
      (support_computable'.comp (pair (sites_computable.comp fst) (snd.comp snd))) (snd.comp snd))))))

/-- **The public reduct of a rule is computable on codes in the rule and the bindings.** -/
theorem ruleReduct_computable' :
    CodeComputable₂ fun (rule : RewriteRule) (bindings : Bindings) => ReferenceStep.ruleReduct? rule bindings .schematic :=
  (option_casesOn (onNone := fun x => ReferenceStep.applyBindingsMoved? (Inputs.schematic.sites x.1) x.2 0 x.1.right)
    (onSome := fun (x : RewriteRule × Bindings) spec => declaredResult x.1 spec x.2) (rule_bindings.comp fst)
    (applyBindingsMoved_computable'.comp (pair (sites_computable.comp fst) (pair snd (pair (const 0)
      (rule_right.comp fst)))))
    (declaredResult_computable.comp (pair (fst.comp fst) (pair snd (snd.comp fst))))).of_eq fun x =>
    (ruleReduct_eq x.1 x.2).symm

#print axioms contextualValue_computable
#print axioms instantiateWith_computable'
#print axioms readsSpec_computable
#print axioms ruleReduct_computable'

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Uniform
