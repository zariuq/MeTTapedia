module

public import Mettapedia.OSLF.Framework.FiniteModelContextual
public import Mettapedia.OSLF.MeTTaIL.DeclaredMatching
public import Mettapedia.OSLF.MeTTaIL.ScopedMatchInstances

/-!
# The value of a rule whose metavariables are applied to arguments

A rule with a binding declaration applies each of its metavariables to arguments. In

    infer(lam(a, x. b[x]))  ~>  under(a, x. infer(b[local(x)]))

the metavariable `b` is a function of one argument: the left side uses it at the bound variable, and the
right side at `local(x)`. In a model such a metavariable therefore denotes a function of values, and a
side of the rule is evaluated by applying that function, at each occurrence, to the values of the
arguments written there (`evalAt`, `applied`). This is the interpretation of second-order equations in a
model with binding.

* **An instance has the value of its schema** (`eval_instantiateValue`, `eval_instantiateWith`): the
  scoped instantiation of a side at captured operands evaluates as the side does when each metavariable
  denotes the function that its captured body defines.
* **A match recovers the operands** (`eval_of_matches`): a term that the scoped matcher matches against a
  side evaluates as the side does at the captured operands, for every model whose unordered collections
  are commutative.
* **A rule step preserves the value** (`eval_of_scopedStep`), in every model in which the two sides have
  the same value for all operands, and in every environment of values for the variables around the redex.
* **The capture convention is a special case** (`sideValue_of_captures`): when every occurrence is applied to
  the outermost binders around it, in their order, applying a metavariable is reading it in the environment.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.Framework.FiniteModels

open Mettapedia.OSLF.MeTTaIL
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Substitution
open Mettapedia.OSLF.MeTTaIL.RuleBinding
open Mettapedia.OSLF.MeTTaIL.ScopedRuleMatching (lookup instantiateWith? instantiateArgsWith? matchRuleAt reduct?
  capture? captureRest?)
open Mettapedia.OSLF.MeTTaIL.GeneralScopedMatch (Matches Arguments Bag Extends capture_interpretation written)
open Mettapedia.OSLF.MeTTaIL.ContextSubstitution (substitute substituteList_eq_map lift)
open Mettapedia.OSLF.MeTTaIL.DeclaredInstantiation (instantiateValue?_eq_some)
open Mettapedia.OSLF.MeTTaIL.CaptureBindingSpec (SpineOccurrence spineOccurrences spineOccurrencesList captureSpine)

variable {A : Type} (model : FiniteModel A)

/-! ## Simultaneous substitution -/

/-- **The substitution lemma for all variables at once**: substituting terms for the variables of a
pattern evaluates as the pattern does where each variable has the value of its term. -/
theorem eval_substitute {model : FiniteModel A} {valuation : Valuation A} (independent : Independent valuation)
    (pattern : Pattern) :
    ∀ (assignment : ContextSubstitution.Assignment) (source target : List A),
      (∀ index, eval model valuation target (assignment index) = source.getD index model.junk) →
      eval model valuation target (substitute assignment pattern) = eval model valuation source pattern := by
  induction pattern using Pattern.inductionOn with
  | hbvar index =>
    intro assignment source target agree
    simpa only [substitute, eval] using agree index
  | hfvar name =>
    intro _ _ _ _
    exact independent name _ _
  | happly label arguments ih =>
    intro assignment source target agree
    simp only [substitute, substituteList_eq_map, eval, evalList_eq_map, List.map_map]
    congr 1
    exact List.map_congr_left fun argument member => ih argument member assignment source target agree
  | hlambda name body ih =>
    intro assignment source target agree
    simp only [substitute, eval]
    congr 1
    funext value
    refine ih (lift 1 assignment) (value :: source) (value :: target) fun index => ?_
    cases index with
    | zero => simp [lift, eval]
    | succ index =>
      simp only [lift, Nat.succ_lt_succ_iff, Nat.not_lt_zero, ite_false, Nat.add_sub_cancel]
      rw [eval_liftBVars independent, dropAt_zero]
      simpa using agree index
  | hmultiLambda arity names body ih =>
    intro assignment source target agree
    simp only [substitute, eval]
    congr 1
    funext values
    refine ih (lift arity assignment) (List.ofFn values ++ source) (List.ofFn values ++ target) fun index => ?_
    by_cases inside : index < arity
    · simp only [lift, inside, ite_true, eval, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by simpa using inside), List.getElem?_append_left (by simpa using inside)]
    · simp only [lift, inside, ite_false]
      rw [eval_liftBVars independent, dropAt_zero, List.drop_append_of_le_length (by simp),
        List.drop_of_length_le (by simp), List.nil_append, agree]
      simp only [List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt inside), List.length_ofFn]
  | hsubst body replacement bodyIh replacementIh =>
    intro assignment source target agree
    simp only [substitute, eval]
    rw [replacementIh assignment source target agree]
    refine bodyIh (lift 1 assignment) (_ :: source) (_ :: target) fun index => ?_
    cases index with
    | zero => simp [lift, eval]
    | succ index =>
      simp only [lift, Nat.succ_lt_succ_iff, Nat.not_lt_zero, ite_false, Nat.add_sub_cancel]
      rw [eval_liftBVars independent, dropAt_zero]
      simpa using agree index
  | hcollection kind elements rest ih =>
    intro assignment source target agree
    simp only [substitute, substituteList_eq_map, eval, evalList_eq_map, List.map_map]
    congr 1
    · cases rest with
      | none => rfl
      | some name => exact independent name _ _
    · exact List.map_congr_left fun element member => ih element member assignment source target agree

/-! ## Evaluating a side whose metavariables are applied -/

mutual
/-- **Evaluate a side of a rule** in which each occurrence of a metavariable has its own reading:
`operands path name env` is the value of the occurrence of `name` at the address `path` of the side,
under binders with the values `env`. -/
def evalAt (operands : List ℕ → Valuation A) : List ℕ → List A → Pattern → A
  | _, env, .bvar index => env.getD index model.junk
  | path, env, .fvar name => operands path name env
  | path, env, .apply label arguments => model.operation label (evalListAt operands path 0 env arguments)
  | path, env, .lambda _ body => model.lam fun value => evalAt operands (path ++ [0]) (value :: env) body
  | path, env, .multiLambda arity _ body =>
      model.lamMulti arity fun values => evalAt operands (path ++ [0]) (List.ofFn values ++ env) body
  | path, env, .subst body replacement =>
      evalAt operands (path ++ [0]) (evalAt operands (path ++ [1]) env replacement :: env) body
  | path, env, .collection kind elements rest =>
      (evalListAt operands path 0 env elements).foldr (model.collectionJoin kind)
        (restValue model (operands (path ++ [elements.length])) env kind rest)

/-- The values of a row of patterns, the first at child address `index`. -/
def evalListAt (operands : List ℕ → Valuation A) : List ℕ → ℕ → List A → List Pattern → List A
  | _, _, _, [] => []
  | path, index, env, pattern :: patterns =>
      evalAt operands (path ++ [index]) env pattern :: evalListAt operands path (index + 1) env patterns
end

mutual
/-- When every occurrence reads its metavariable alike, this is ordinary evaluation. -/
@[simp] theorem evalAt_const (valuation : Valuation A) :
    ∀ (path : List ℕ) (env : List A) (pattern : Pattern),
      evalAt model (fun _ => valuation) path env pattern = eval model valuation env pattern
  | _, _, .bvar _ => rfl
  | _, _, .fvar _ => rfl
  | path, env, .apply label arguments => by
      simp only [evalAt, eval, evalListAt_const valuation path 0 env arguments]
  | path, env, .lambda _ body => by
      simp only [evalAt, eval, evalAt_const valuation (path ++ [0]) _ body]
  | path, env, .multiLambda _ _ body => by
      simp only [evalAt, eval, evalAt_const valuation (path ++ [0]) _ body]
  | path, env, .subst body replacement => by
      simp only [evalAt, eval, evalAt_const valuation (path ++ [1]) env replacement,
        evalAt_const valuation (path ++ [0]) _ body]
  | path, env, .collection _ elements _ => by
      simp only [evalAt, eval, evalListAt_const valuation path 0 env elements]

theorem evalListAt_const (valuation : Valuation A) :
    ∀ (path : List ℕ) (index : ℕ) (env : List A) (patterns : List Pattern),
      evalListAt model (fun _ => valuation) path index env patterns = evalList model valuation env patterns
  | _, _, _, [] => rfl
  | path, index, env, pattern :: patterns => by
      simp only [evalListAt, evalList, evalAt_const valuation (path ++ [index]) env pattern,
        evalListAt_const valuation path (index + 1) env patterns]
end

/-- **Metavariables applied to their arguments**: where the declaration writes `name[t, …]`, the function
that `name` denotes is applied to the values of `t, …` under the binders around that occurrence. -/
def applied (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (operands : Valuation A) :
    List ℕ → Valuation A := fun path name env =>
  operands name ((written rule spec site path name).map (eval model (stateValuation model) env))

/-- **The functions that captured operands denote.** A captured body depends on its declared arguments and on
the variables around the redex, which have the values `outer`. -/
def captured (assignment : ScopedRuleMatching.Assignment) (outer : List A) : Valuation A := fun name arguments =>
  match lookup assignment name with
  | some value => eval model (stateValuation model) (arguments ++ outer) value.body
  | none => model.junk

theorem captured_of_lookup {assignment : ScopedRuleMatching.Assignment} {name : String} {value : ContextualValue}
    (found : lookup assignment name = some value) (outer arguments : List A) :
    captured model assignment outer name arguments =
      eval model (stateValuation model) (arguments ++ outer) value.body := by
  simp only [captured, found]

/-! ## Instances -/

/-- **An operand used at its arguments** has the value of its body where the dependencies have the values of
the arguments. -/
theorem eval_instantiateValue {value : ContextualValue} {ambient : ℕ} {arguments : List Pattern} {result : Pattern}
    (inner outer : List A) (local' : arguments.all (fun argument => argument.isWellScopedAt inner.length) = true)
    (made : instantiateValue? value ambient inner.length arguments = some result) :
    eval model (stateValuation model) (inner ++ outer) result =
      eval model (stateValuation model)
        (arguments.map (eval model (stateValuation model) inner) ++ outer) value.body := by
  obtain ⟨lengths, rfl⟩ := instantiateValue?_eq_some made
  refine eval_substitute (stateValuation_independent model) value.body _ _ _ fun index => ?_
  simp only [occurrenceAssignment]
  by_cases dependency : index < value.dependencies.length
  · have inside : index < arguments.length := by omega
    have here : (arguments[index]).isWellScopedAt inner.length = true :=
      List.all_eq_true.mp local' _ (List.getElem_mem inside)
    rw [ite_eq_left dependency]
    simp only [List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_left (by simpa using inside), List.getElem?_map, List.getElem?_eq_getElem inside]
    simp only [Option.getD_some, Option.map_some]
    rw [eval_take (stateValuation_independent model) _ _ _ here, List.take_append_of_le_length (Nat.le_refl _),
      List.take_length]
  · rw [ite_eq_right dependency]
    simp only [eval, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by simp; omega)]
    simp only [List.length_map, lengths, Nat.add_sub_cancel_left]

section Sides

variable {rule : RewriteRule} {spec : RuleBindingSpec} {ambient : ℕ} {site : RulePatternSite}

/-- At an occurrence of an admitted rule, the instance of a captured operand has the operand's value at the
arguments written there. -/
theorem eval_occurrence (admitted : admittedFor rule spec = true) {assignment : ScopedRuleMatching.Assignment}
    {path : List ℕ} {name : String} {arguments : List Pattern} {value : ContextualValue} {result : Pattern}
    (inner outer : List A) (deep : occurrenceDepthAtSite? rule site path = some inner.length)
    (supplied : arguments? rule spec name site path = some arguments)
    (found : lookup assignment name = some value)
    (made : instantiateValue? value ambient inner.length arguments = some result) :
    eval model (stateValuation model) (inner ++ outer) result =
      applied model rule spec site (captured model assignment outer) path name inner := by
  rw [eval_instantiateValue model inner outer (arguments?_local admitted supplied deep) made]
  simp only [applied, written, supplied, Option.getD_some, captured_of_lookup model found]

mutual
/-- **An instance of a side evaluates as the side** at the operands it instantiates. -/
theorem eval_instantiateWith (admitted : admittedFor rule spec = true)
    {assignment : ScopedRuleMatching.Assignment} (outer : List A) :
    ∀ (path : List ℕ) (inner : List A) (pattern : Pattern) {result : Pattern},
      DepthCoherent rule site path inner.length pattern → pattern.isWellScopedAt inner.length = true →
      instantiateWith? instantiateBVar rule spec ambient site path inner.length assignment pattern = some result →
      eval model (stateValuation model) (inner ++ outer) result =
        evalAt model (applied model rule spec site (captured model assignment outer)) path inner pattern
  | _, inner, .bvar index, _, _, inScope, made => by
      simp only [instantiateWith?, Option.some.injEq] at made
      subst made
      simp only [Pattern.isWellScopedAt, decide_eq_true_eq] at inScope
      simp only [eval, evalAt, List.getD_eq_getElem?_getD, List.getElem?_append_left inScope]
  | path, inner, .fvar name, _, coherent, _, made => by
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at made
      obtain ⟨value, found, arguments, supplied, made⟩ := made
      exact eval_occurrence model admitted inner outer coherent.fvar supplied found made
  | path, inner, .apply label arguments, _, coherent, inScope, made => by
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨results, made, rfl⟩ := made
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
      simp only [eval, evalAt, evalList_eq_map]
      rw [eval_instantiateArgsWith admitted outer path 0 inner arguments coherent.constructorArguments inScope made]
  | path, inner, .lambda _ body, _, coherent, inScope, made => by
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨result, made, rfl⟩ := made
      simp only [eval, evalAt]
      congr 1
      funext value
      exact eval_instantiateWith admitted outer (path ++ [0]) (value :: inner) body coherent.lambda
        (by simpa [Pattern.isWellScopedAt] using inScope) made
  | path, inner, .multiLambda arity _ body, _, coherent, inScope, made => by
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨result, made, rfl⟩ := made
      simp only [eval, evalAt]
      congr 1
      funext values
      have deep : (List.ofFn values ++ inner).length = inner.length + arity := by simp [Nat.add_comm]
      rw [← List.append_assoc]
      exact eval_instantiateWith admitted outer (path ++ [0]) (List.ofFn values ++ inner) body
        (by rw [deep]; exact coherent.multiLambda) (by rw [deep]; simpa [Pattern.isWellScopedAt] using inScope)
        (by rw [deep]; exact made)
  | path, inner, .subst body replacement, _, coherent, inScope, made => by
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨body', madeBody, replacement', madeReplacement, rfl⟩ := made
      simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at inScope
      simp only [evalAt]
      rw [eval_instantiateBVar (stateValuation_independent model),
        eval_instantiateWith admitted outer (path ++ [1]) inner replacement coherent.substitutionReplacement
          inScope.2 madeReplacement]
      exact eval_instantiateWith admitted outer (path ++ [0]) (_ :: inner) body coherent.substitutionBody
        (by simpa using inScope.1) madeBody
  | path, inner, .collection kind elements rest, _, coherent, inScope, made => by
      simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
      simp only [instantiateWith?, Option.bind_eq_bind, Option.bind_eq_some_iff] at made
      obtain ⟨explicit, madeElements, made⟩ := made
      have elementsValue := eval_instantiateArgsWith admitted outer path 0 inner elements
        coherent.collectionArguments inScope madeElements
      cases rest with
      | none =>
        simp only [Option.some.injEq] at made
        subst made
        simp only [eval, evalAt, evalList_eq_map, elementsValue, restValue]
      | some name =>
        simp only [Option.bind_eq_some_iff] at made
        obtain ⟨value, found, arguments, supplied, whole, madeRest, made⟩ := made
        have restIs := eval_occurrence model admitted inner outer coherent.collectionRest supplied found madeRest
        cases whole with
        | collection actualKind residual tail =>
          cases tail with
          | some _ => cases made
          | none =>
            by_cases same : actualKind = kind
            · subst same
              simp only [beq_self_eq_true, ite_true, Option.some.injEq] at made
              subst made
              simp only [eval, evalList_eq_map, restValue] at restIs
              simp only [eval, evalAt, evalList_eq_map, List.map_append, List.foldr_append, elementsValue, restValue,
                restIs]
            · simp [same] at made
        | _ => cases made

/-- The ordered companion. -/
theorem eval_instantiateArgsWith (admitted : admittedFor rule spec = true)
    {assignment : ScopedRuleMatching.Assignment} (outer : List A) :
    ∀ (path : List ℕ) (index : ℕ) (inner : List A) (patterns : List Pattern) {results : List Pattern},
      ArgumentsDepthCoherent rule site path inner.length index patterns →
      (∀ pattern ∈ patterns, pattern.isWellScopedAt inner.length = true) →
      instantiateArgsWith? instantiateBVar rule spec ambient site path inner.length assignment index patterns =
        some results →
      results.map (eval model (stateValuation model) (inner ++ outer)) =
        evalListAt model (applied model rule spec site (captured model assignment outer)) path index inner patterns
  | _, _, _, [], _, _, _, made => by
      simp only [instantiateArgsWith?, Option.some.injEq] at made
      subst made
      rfl
  | path, index, inner, pattern :: patterns, _, coherent, inScope, made => by
      simp only [instantiateArgsWith?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.some.injEq] at made
      obtain ⟨head, madeHead, tail, madeTail, rfl⟩ := made
      simp only [List.map_cons, evalListAt]
      rw [eval_instantiateWith admitted outer (path ++ [index]) inner pattern coherent.head
          (inScope pattern List.mem_cons_self) madeHead,
        eval_instantiateArgsWith admitted outer path (index + 1) inner patterns coherent.tail
          (fun other member => inScope other (List.mem_cons_of_mem _ member)) madeTail]
end

/-! ## Matches -/

/-- A captured occurrence has the value of what it captured. -/
theorem eval_of_capture (admitted : admittedFor rule spec = true) {path : List ℕ}
    {initial final extended : ScopedRuleMatching.Assignment} {name : String} {target : Pattern}
    (inner outer : List A) (deep : occurrenceDepthAtSite? rule site path = some inner.length)
    (found : capture? rule spec ambient inner.length site path initial name target = some final)
    (extends' : Extends final extended) :
    eval model (stateValuation model) (inner ++ outer) target =
      applied model rule spec site (captured model extended outer) path name inner := by
  obtain ⟨_, _, _, _, supplied, _, stored, made, _⟩ := capture_interpretation found
  exact eval_occurrence model admitted inner outer deep supplied (extends' _ _ stored) made

mutual
/-- **A matched term evaluates as the side it matches**, at the captured operands. -/
theorem eval_of_matches (commutes : LeftCommutes model) (admitted : admittedFor rule spec = true) (outer : List A)
    {path : List ℕ} {depth : ℕ} {initial final : ScopedRuleMatching.Assignment} {pattern target : Pattern}
    (matched : Matches rule spec ambient site path depth initial pattern target final) :
    ∀ inner : List A, inner.length = depth → DepthCoherent rule site path depth pattern →
      pattern.isWellScopedAt depth = true → ∀ extended, Extends final extended →
      eval model (stateValuation model) (inner ++ outer) target =
        evalAt model (applied model rule spec site (captured model extended outer)) path inner pattern := by
  intro inner length coherent inScope extended extension
  subst length
  cases matched with
  | capture found => exact eval_of_capture model admitted inner outer coherent.fvar found extension
  | bound =>
    simp only [Pattern.isWellScopedAt, decide_eq_true_eq] at inScope
    simp only [eval, evalAt, List.getD_eq_getElem?_getD, List.getElem?_append_left inScope]
  | constructor arguments =>
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
    simp only [eval, evalAt, evalList_eq_map]
    rw [eval_of_matchedArguments commutes admitted outer arguments inner rfl coherent.constructorArguments inScope
      extended extension]
  | binder body =>
    simp only [eval, evalAt]
    congr 1
    funext value
    exact eval_of_matches commutes admitted outer body (value :: inner) rfl coherent.lambda
      (by simpa [Pattern.isWellScopedAt] using inScope) extended extension
  | @binders _ _ _ arity _ _ _ _ _ body =>
    simp only [eval, evalAt]
    congr 1
    funext values
    rw [← List.append_assoc]
    exact eval_of_matches commutes admitted outer body (List.ofFn values ++ inner) (by simp [Nat.add_comm])
      coherent.multiLambda (by simpa [Pattern.isWellScopedAt] using inScope) extended extension
  | substitution body replacement =>
    simp only [Pattern.isWellScopedAt, Bool.and_eq_true] at inScope
    simp only [eval, evalAt]
    rw [eval_of_matches commutes admitted outer replacement inner rfl coherent.substitutionReplacement inScope.2
      extended extension]
    exact eval_of_matches commutes admitted outer body (_ :: inner) rfl coherent.substitutionBody inScope.1 extended
      (replacement.extends.trans extension)
  | bag notVec bag =>
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
    simp only [eval, evalAt, evalList_eq_map, restValue]
    refine (eval_of_matchedBag commutes admitted outer bag notVec inner rfl coherent.collectionArguments
      (fun name present => ?_) inScope extended extension).trans (by simp only [Nat.zero_add]; rfl)
    subst present
    simpa only [Nat.zero_add] using coherent.collectionRest
  | vector arguments =>
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
    simp only [eval, evalAt, evalList_eq_map, restValue]
    rw [eval_of_matchedArguments commutes admitted outer arguments inner rfl coherent.collectionArguments inScope
      extended extension]
  | vectorRest arguments found =>
    simp only [Pattern.isWellScopedAt, ScopedPattern.isWellScopedListAt_eq_true_iff] at inScope
    have restIs := eval_of_capture model admitted inner outer coherent.collectionRest found extension
    simp only [eval, evalList_eq_map, restValue] at restIs
    simp only [eval, evalAt, evalList_eq_map, restValue]
    rw [← restIs, ← eval_of_matchedArguments commutes admitted outer arguments inner rfl coherent.collectionArguments
      inScope extended ((GeneralScopedMatch.capture_extends found).trans extension), ← List.foldr_append,
      ← List.map_append, List.take_append_drop]
termination_by sizeOf pattern

/-- The ordered companion. -/
theorem eval_of_matchedArguments (commutes : LeftCommutes model) (admitted : admittedFor rule spec = true)
    (outer : List A) {path : List ℕ} {depth index : ℕ} {initial final : ScopedRuleMatching.Assignment}
    {patterns targets : List Pattern}
    (matched : Arguments rule spec ambient site path depth initial index patterns targets final) :
    ∀ inner : List A, inner.length = depth → ArgumentsDepthCoherent rule site path depth index patterns →
      (∀ pattern ∈ patterns, pattern.isWellScopedAt depth = true) → ∀ extended, Extends final extended →
      targets.map (eval model (stateValuation model) (inner ++ outer)) =
        evalListAt model (applied model rule spec site (captured model extended outer)) path index inner patterns := by
  intro inner length coherent inScope extended extension
  cases matched with
  | nil => rfl
  | cons head tail =>
    simp only [List.map_cons, evalListAt]
    rw [eval_of_matches commutes admitted outer head inner length coherent.head (inScope _ List.mem_cons_self)
        extended (tail.extends.trans extension),
      eval_of_matchedArguments commutes admitted outer tail inner length coherent.tail
        (fun other member => inScope other (List.mem_cons_of_mem _ member)) extended extension]
termination_by sizeOf patterns

/-- The unordered companion: the selected elements and the rest are joined in another order, which a
commutative join does not see. -/
theorem eval_of_matchedBag (commutes : LeftCommutes model) (admitted : admittedFor rule spec = true)
    (outer : List A) {path : List ℕ} {depth index : ℕ} {initial final : ScopedRuleMatching.Assignment}
    {patterns targets : List Pattern} {rest : Option String} {kind : CollType}
    (matched : Bag rule spec ambient site path depth initial index patterns rest kind targets final)
    (notVec : kind ≠ .vec) :
    ∀ inner : List A, inner.length = depth → ArgumentsDepthCoherent rule site path depth index patterns →
      (∀ name, rest = some name →
        occurrenceDepthAtSite? rule site (path ++ [index + patterns.length]) = some depth) →
      (∀ pattern ∈ patterns, pattern.isWellScopedAt depth = true) → ∀ extended, Extends final extended →
      (targets.map (eval model (stateValuation model) (inner ++ outer))).foldr (model.collectionJoin kind)
          (model.collectionUnit kind) =
        (evalListAt model (applied model rule spec site (captured model extended outer)) path index inner
            patterns).foldr (model.collectionJoin kind)
          (restValue model (applied model rule spec site (captured model extended outer)
            (path ++ [index + patterns.length])) inner kind rest) := by
  intro inner length coherent restDeep inScope extended extension
  cases matched with
  | nil => rfl
  | rest found =>
    subst length
    have restIs := eval_of_capture model admitted inner outer (by simpa using restDeep _ rfl) found extension
    simp only [eval, evalList_eq_map, restValue] at restIs
    simpa only [evalListAt, List.foldr_nil, restValue, List.length_nil, Nat.add_zero] using restIs
  | cons selected within head tail =>
    have later := eval_of_matchedBag commutes admitted outer tail notVec inner length coherent.tail
      (fun name present => by
        simpa only [List.length_cons, Nat.add_assoc, Nat.add_comm 1] using restDeep name present)
      (fun other member => inScope other (List.mem_cons_of_mem _ member)) extended extension
    have here := eval_of_matches commutes admitted outer head inner length coherent.head
      (inScope _ List.mem_cons_self) extended (tail.extends.trans extension)
    simp only [evalListAt, List.foldr_cons, List.length_cons]
    rw [← here, show ∀ n : ℕ, index + (n + 1) = index + 1 + n from fun n => by omega, ← later,
      ← List.foldr_cons (f := model.collectionJoin kind), ← List.map_cons]
    exact (List.Perm.foldr_eq' ((List.getElem_cons_eraseIdx_perm within).map _)
      (fun first _ second _ rest => commutes kind notVec second first rest) _).symm
termination_by sizeOf patterns
end

end Sides

/-! ## Steps -/

/-- The value of a side of a rule at the given operands, each applied to the arguments written at its
occurrences. -/
def sideValue (rule : RewriteRule) (spec : RuleBindingSpec) (site : RulePatternSite) (operands : Valuation A)
    (side : Pattern) : A :=
  evalAt model (applied model rule spec site operands) [] [] side

/-- **A rule step preserves the value** in every model in which the two sides of the rule have the same value for
all operands, whatever the values of the variables around the redex. -/
theorem eval_of_scopedStep {rule : RewriteRule} {spec : RuleBindingSpec} (commutes : LeftCommutes model)
    (admitted : admittedFor rule spec = true) (left : rule.left.isWellScopedAt 0 = true)
    (right : rule.right.isWellScopedAt 0 = true)
    (same : ∀ operands, sideValue model rule spec .left operands rule.left =
      sideValue model rule spec .right operands rule.right)
    {ambient : ℕ} {source target : Pattern} {assignment : ScopedRuleMatching.Assignment}
    (matched : assignment ∈ matchRuleAt rule spec ambient source)
    (reduced : reduct? rule spec ambient assignment = some target) (outer : List A) :
    eval model (stateValuation model) outer source = eval model (stateValuation model) outer target := by
  have sourceValue := eval_of_matches model commutes admitted outer
    (GeneralScopedMatch.matchRuleAt_iff.mp matched) [] rfl (depthCoherent_left rule) left assignment (Extends.refl _)
  have targetValue := eval_instantiateWith model (ambient := ambient) admitted (assignment := assignment) outer [] []
    rule.right (depthCoherent_right rule) right reduced
  simp only [List.nil_append] at sourceValue targetValue
  rw [sourceValue, targetValue]
  exact same _

/-! ## The capture convention -/

/-- The values of the outermost `capture` binders are the end of the environment. -/
theorem map_eval_captureSpine {capture : ℕ} {env : List A} (within : capture ≤ env.length) :
    (captureSpine capture env.length).map (eval model (stateValuation model) env) =
      env.drop (env.length - capture) := by
  refine List.ext_getElem (by simp; omega) fun index left right => ?_
  simp only [captureSpine, List.length_map, List.length_range] at left
  simp only [captureSpine, List.map_map, List.getElem_map, List.getElem_range, Function.comp_apply, eval,
    List.getElem_drop, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_getElem (by omega), Option.getD_some]

mutual
/-- **Evaluation reads each occurrence of a metavariable at its own address and depth**, and nothing else of the
operands. -/
theorem evalAt_congr {first second : List ℕ → Valuation A} (capture : String → ℕ) (site : RulePatternSite) :
    ∀ (path : List ℕ) (env : List A) (pattern : Pattern),
      (∀ entry ∈ spineOccurrences capture site path env.length pattern, ∀ inner : List A,
        inner.length = entry.depth →
        first entry.occurrence.path entry.occurrence.name inner =
          second entry.occurrence.path entry.occurrence.name inner) →
      evalAt model first path env pattern = evalAt model second path env pattern
  | _, _, .bvar _, _ => rfl
  | path, env, .fvar name, agree => by
      simp only [spineOccurrences, List.mem_singleton, forall_eq] at agree
      simpa only [evalAt] using agree env rfl
  | path, env, .apply _ arguments, agree => by
      simp only [spineOccurrences] at agree
      simp only [evalAt, evalListAt_congr capture site path 0 env arguments agree]
  | path, env, .lambda _ body, agree => by
      simp only [spineOccurrences] at agree
      simp only [evalAt]
      congr 1
      funext value
      exact evalAt_congr capture site (path ++ [0]) (value :: env) body agree
  | path, env, .multiLambda arity _ body, agree => by
      simp only [spineOccurrences] at agree
      simp only [evalAt]
      congr 1
      funext values
      exact evalAt_congr capture site (path ++ [0]) (List.ofFn values ++ env) body
        (by rwa [show (List.ofFn values ++ env).length = env.length + arity by simp [Nat.add_comm]])
  | path, env, .subst body replacement, agree => by
      simp only [spineOccurrences, List.mem_append] at agree
      simp only [evalAt]
      rw [evalAt_congr capture site (path ++ [1]) env replacement fun entry inside => agree entry (.inr inside)]
      exact evalAt_congr capture site (path ++ [0]) (_ :: env) body fun entry inside => agree entry (.inl inside)
  | path, env, .collection kind elements rest, agree => by
      simp only [spineOccurrences, List.mem_append] at agree
      simp only [evalAt]
      rw [evalListAt_congr capture site path 0 env elements fun entry inside => agree entry (.inl inside)]
      congr 1
      cases rest with
      | none => rfl
      | some name =>
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.mem_singleton, or_imp, forall_and,
          forall_eq] at agree
        simpa only [restValue] using agree.2 env rfl

/-- The ordered companion. -/
theorem evalListAt_congr {first second : List ℕ → Valuation A} (capture : String → ℕ) (site : RulePatternSite) :
    ∀ (path : List ℕ) (index : ℕ) (env : List A) (patterns : List Pattern),
      (∀ entry ∈ spineOccurrencesList capture site path env.length index patterns, ∀ inner : List A,
        inner.length = entry.depth →
        first entry.occurrence.path entry.occurrence.name inner =
          second entry.occurrence.path entry.occurrence.name inner) →
      evalListAt model first path index env patterns = evalListAt model second path index env patterns
  | _, _, _, [], _ => rfl
  | path, index, env, pattern :: patterns, agree => by
      simp only [spineOccurrencesList, List.mem_append] at agree
      simp only [evalListAt]
      rw [evalAt_congr capture site (path ++ [index]) env pattern fun entry inside => agree entry (.inl inside),
        evalListAt_congr capture site path (index + 1) env patterns fun entry inside => agree entry (.inr inside)]
end

/-- Every occurrence on a side is applied to the outermost binders around it, as many as `capture` gives its
metavariable, in their order. -/
def captures (rule : RewriteRule) (spec : RuleBindingSpec) (capture : String → ℕ) (site : RulePatternSite)
    (side : Pattern) : Bool :=
  (spineOccurrences capture site [] 0 side).all fun entry =>
    written rule spec site entry.occurrence.path entry.occurrence.name == entry.occurrence.arguments &&
      decide (capture entry.occurrence.name ≤ entry.depth)

/-- **Applying a metavariable to the binders above it is reading it in the environment**: a side read by the capture
convention has the ordinary value, in which a metavariable sees the outermost binders around it. -/
theorem sideValue_of_captures {rule : RewriteRule} {spec : RuleBindingSpec} {capture : String → ℕ}
    {site : RulePatternSite} {side : Pattern} (shape : captures rule spec capture site side = true)
    (operands : Valuation A) :
    sideValue model rule spec site operands side = eval model (outerValuation capture operands) [] side := by
  rw [sideValue, ← evalAt_const model (outerValuation capture operands) [] [] side]
  refine evalAt_congr model capture site [] [] side fun entry inside inner length => ?_
  have here := List.all_eq_true.mp shape entry inside
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at here
  simp only [applied, here.1, CaptureBindingSpec.spineOccurrences_spine capture site [] 0 side entry inside,
    outerValuation, ← length]
  rw [map_eval_captureSpine model (by rw [length]; exact here.2)]

/-- A side that applies its metavariables to nothing reads one value for each of them. -/
theorem outerValuation_zero (operands : Valuation A) :
    outerValuation (fun _ => 0) operands = fun name _ => operands name [] := by
  funext name env
  simp only [outerValuation, Nat.sub_zero, List.drop_length]

/-! ## Controls -/

namespace DeclaredControls

/-- `ask(λx. b[x])  ~>  λu. λx. b[next(x)]`: the right side uses `b` under two binders, at a term built from the
inner one. -/
def rule : RewriteRule where
  name := "shift"
  typeContext := [("b", .base "T")]
  premises := []
  left := .apply "ask" [.lambda none (.fvar "b")]
  right := .lambda none (.lambda none (.fvar "b"))
  bindings := some spec
where
  /-- The arguments of the two occurrences of `b`. -/
  spec : RuleBindingSpec :=
    { dependencies := [("b", [.base "T"])]
      occurrences := [⟨"b", .left, [0, 0], [.bvar 0]⟩, ⟨"b", .right, [0, 0], [.apply "next" [.bvar 0]]⟩] }

/-- A model that records the values of a function at zero and one as two decimal digits, so that the two binders
can be told apart. -/
def digits : FiniteModel ℕ where
  junk := 0
  lam f := 10 * f 0 + f 1
  operation
    | "next", [n] => n + 1
    | _, _ => 0

/-- The operand that returns its first argument. -/
def first : Valuation ℕ := fun _ arguments => arguments.headD 0

/-- **The operand reads the argument written there**: `next(x)`, for the inner binder `x`. -/
theorem applied_reads_inner : sideValue digits rule rule.spec .right first rule.right = 132 := by decide +kernel

/-- **The capture convention would read the outer binder**, and gives another value: it does not express this
rule, and the test for it fails. -/
theorem capture_reads_outer : eval digits (outerValuation (fun _ => 1) first) [] rule.right = 11 ∧
    captures rule rule.spec (fun _ => 1) .right rule.right = false := by decide +kernel

/-- `ask(λx. pair(x, y))  ~>  λu. λx. pair(next(x), y)`, below a variable `y` bound outside the redex. -/
theorem steps :
    matchRuleAt rule rule.spec 1 (.apply "ask" [.lambda none (.apply "pair" [.bvar 0, .bvar 1])]) =
        [[("b", ⟨[.base "T"], 1, .apply "pair" [.bvar 0, .bvar 1]⟩)]] ∧
      reduct? rule rule.spec 1 [("b", ⟨[.base "T"], 1, .apply "pair" [.bvar 0, .bvar 1]⟩)] =
        some (.lambda none (.lambda none (.apply "pair" [.apply "next" [.bvar 0], .bvar 2]))) := by decide +kernel

/-- A model in which a function denotes its value at zero, and `next` always gives one. -/
def constant : FiniteModel ℕ where
  junk := 0
  lam f := f 0
  operation
    | "next", _ => 1
    | "ask", [n] => n
    | "pair", [m, n] => 10 * m + n
    | _, _ => 0

/-- **The two sides must have the same value for every operand.** In this model they have it when `b` is constant, and
not when `b` returns its argument, so a step may change a value there. -/
theorem value_changes : sideValue constant rule rule.spec .left (fun _ _ => 7) rule.left =
      sideValue constant rule rule.spec .right (fun _ _ => 7) rule.right ∧
    sideValue constant rule rule.spec .left first rule.left ≠
      sideValue constant rule rule.spec .right first rule.right := by decide +kernel

end DeclaredControls

end Mettapedia.OSLF.Framework.FiniteModels
