module

public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.RewriteSchemas
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.Firings

/-!
# Value-headed patterns: readiness without value-sorted unknowns

The values of an evaluation declaration are the terms headed by a value constructor, with any arguments. A
pattern whose unknowns range over every tree and whose root is a constructor has a fixed number of arguments.

* `values_not_finitely_presented`: **no finite set of patterns has exactly the values as instances** under
  arbitrary substitutions, when the declaration has a value constructor: a value wider than every pattern is an
  instance of none, and a pattern that is an unknown has every tree as an instance.
* `valuePatterns_exact`: given an arity for each value constructor, the instances of one pattern per value
  constructor are exactly the values of the declared arity; `valuePatterns_miss` is the negative half.
* `elaboratedSides`, `elaboratedClauses`: **the elaboration of a rewrite**, one in-place clause per assignment of
  value constructors to its strict variables, each value-sorted unknown replaced by the pattern of the values
  headed by its constructor. `elaboratedSides_length`: the count is the number of value constructors to the
  power of the number of strict variables.
* `elaborated_iff`: **the meaning of the elaboration.** On the encoding of a term whose values at the strict
  positions of its head have their declared arities (`sized`, a computation), the instances of the elaborated
  sides under arbitrary substitutions are exactly the contractions of ready redexes by the language's root step.
  `elaborated_sound` needs no arities; `elaborated_complete` needs them.
* `elaborated_plain`: the elaborated sides hold no value-sorted unknown.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts

open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Substitution (freeVars)
open Mettapedia.GSLT.Control (Declaration TermView)
open Mettapedia.GSLT.Control.AuthoredEvaluation (Spec Root)
open Mettapedia.GSLT.Compilation.EvaluationMetagraphValues
open Mettapedia.GSLT.Compilation.PositionedEvaluation (reaction)
open Mettapedia.GSLT.Compilation.RootRewritesOnTheStep (compile_origins exists_schema)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax.Metagraph.RuleDomains (Clause)

/-- The number of children of the root of a tree. -/
def width : Tree → Nat
  | .leaf _ => 0
  | .node _ xs => xs.length

theorem width_le_sum : ∀ (patterns : List Tree) (p : Tree), p ∈ patterns → width p ≤ (patterns.map width).sum
  | [], _, member => by cases member
  | q :: rest, p, member => by
      rcases List.mem_cons.mp member with rfl | inRest
      · simp
      · have bound := width_le_sum rest p inRest
        simp only [List.map_cons, List.sum_cons]
        omega

variable (d : Declaration TermView.ofPattern)

/-- **No finite set of patterns has exactly the values as instances.** The unknowns range over every tree. -/
theorem values_not_finitely_presented {c : String} (value : c ∈ d.values) (patterns : List Tree) :
    ¬ ∀ t : Pattern, d.isValue t = true ↔
        ∃ p ∈ patterns, ∃ τ : Bool → List Tree → Tree, instantiate τ p = tree t := by
  intro presented
  have nonValue : d.isValue (.fvar "x") = false := rfl
  have wide : d.isValue (.apply c (List.replicate ((patterns.map width).sum + 1) (.apply c []))) = true := by
    rw [isValue_apply]
    exact decide_eq_true value
  obtain ⟨p, member, τ, same⟩ := (presented _).mp wide
  rw [tree_apply] at same
  cases p with
  | leaf w =>
      rw [instantiate_leaf] at same
      cases same
  | node tg xs =>
      by_cases any : tg = [true]
      · subst any
        have other := (presented (.fvar "x")).mpr
          ⟨_, member, fun _ _ => tree (.fvar "x"), instantiate_unknown _ true xs⟩
        rw [nonValue] at other
        cases other
      · by_cases val : tg = [false]
        · subst val
          have other := (presented (.fvar "x")).mpr
            ⟨_, member, fun _ _ => tree (.fvar "x"), instantiate_unknown _ false xs⟩
          rw [nonValue] at other
          cases other
        · have shape : instantiate τ (.node tg xs) = .node tg (xs.map (instantiate τ)) := by
            simp [instantiate, any, val, instantiateList_eq]
          rw [shape] at same
          have lengths := congrArg List.length (node_inj same).2
          simp only [List.length_map, List.length_replicate] at lengths
          have bound := width_le_sum patterns _ member
          simp only [width] at bound
          omega

/-- The pattern of the terms headed by `c` with `arity` arguments: the constructor applied to distinct unknowns
that range over every tree. -/
def valuePattern (c : String) (arity : Nat) (n : List Tree) : Tree :=
  .node (tag c) ((List.range arity).map fun j => unknown true (.leaf (List.replicate j true) :: n))

/-- The value-headed patterns under an arity table: one per value constructor. -/
def valuePatterns (arity : String → Nat) (n : List Tree) : List Tree :=
  d.values.map fun c => valuePattern c (arity c) n

/-- **The count**: one pattern per value constructor. -/
theorem valuePatterns_length (arity : String → Nat) (n : List Tree) :
    (valuePatterns d arity n).length = d.values.length := by
  simp [valuePatterns]

/-- **The instances of the value-headed patterns are the values of the declared arity.** -/
theorem valuePatterns_exact (arity : String → Nat) (n : List Tree) (t : Pattern) :
    (∃ p ∈ valuePatterns d arity n, ∃ τ : Bool → List Tree → Tree, instantiate τ p = tree t) ↔
      ∃ c args, t = .apply c args ∧ c ∈ d.values ∧ args.length = arity c := by
  constructor
  · rintro ⟨p, member, τ, same⟩
    obtain ⟨c, value, rfl⟩ := List.mem_map.mp member
    rw [valuePattern, instantiate_node] at same
    cases t with
    | apply c' args =>
        rw [tree_apply] at same
        obtain ⟨sameTag, sameArgs⟩ := node_inj same
        obtain rfl := tag_injective sameTag
        have lengths := congrArg List.length sameArgs
        simp only [List.length_map, List.length_range] at lengths
        exact ⟨c, args, rfl, value, lengths.symm⟩
    | _ => simp [tree] at same
  · rintro ⟨c, args, rfl, value, arityIs⟩
    refine ⟨valuePattern c (arity c) n, List.mem_map.mpr ⟨c, value, rfl⟩,
      fun _ m => match m with
        | .leaf w :: _ => tree (args.getD w.length (.apply c []))
        | _ => .leaf [], ?_⟩
    rw [valuePattern, instantiate_node, tree_apply, List.map_map, ← arityIs]
    congr 1
    refine List.ext_getElem (by simp) fun i inLeft inRight => ?_
    simp only [List.length_map] at inRight
    simp [inRight]

/-- Negative: a value whose arity is not the declared one is an instance of no value-headed pattern. -/
theorem valuePatterns_miss (arity : String → Nat) (n : List Tree) {c : String} {args : List Pattern}
    (other : args.length ≠ arity c) :
    ¬ ∃ p ∈ valuePatterns d arity n, ∃ τ : Bool → List Tree → Tree, instantiate τ p = tree (.apply c args) := by
  intro matched
  obtain ⟨c', args', same, -, arityIs⟩ := (valuePatterns_exact d arity n _).mp matched
  cases same
  exact other arityIs


/-! ## The elaboration of a rewrite -/

theorem instantiate_valuePattern (τ : Bool → List Tree → Tree) (c : String) (arity : Nat) (n : List Tree) :
    instantiate τ (valuePattern c arity n) =
      .node (tag c) ((List.range arity).map fun j => τ true (.leaf (List.replicate j true) :: n)) := by
  rw [valuePattern, instantiate_node, List.map_map]
  exact congrArg _ (List.map_congr_left fun j _ => instantiate_unknown τ true _)

/-- A value-headed pattern instantiates to a value when its unknowns hold the arguments. -/
theorem instantiate_value (τ : Bool → List Tree → Tree) (c : String) (args : List Pattern) (n : List Tree)
    (assigned : ∀ (j : Nat) (inRange : j < args.length),
      τ true (.leaf (List.replicate j true) :: n) = tree args[j]) :
    instantiate τ (valuePattern c args.length n) = tree (.apply c args) := by
  rw [instantiate_valuePattern, tree_apply]
  congr 1
  refine List.ext_getElem (by simp) fun i inLeft inRight => ?_
  simp only [List.length_map] at inRight
  simp only [List.getElem_map, List.getElem_range]
  exact assigned i inRight

theorem valueLike_value {c : String} (value : c ∈ d.values) (xs : List Tree) :
    valueLike d (.node (tag c) xs) = true := by
  simp only [valueLike, Bool.or_eq_true, List.any_eq_true, beq_iff_eq]
  exact Or.inr ⟨c, value, rfl⟩

/-- The head constructor of an application. -/
def headOf : Pattern → String
  | .apply c _ => c
  | _ => ""

/-- The arguments of an application. -/
def argumentsOf : Pattern → List Pattern
  | .apply _ args => args
  | _ => []

theorem value_shape {v : Pattern} (value : d.isValue v = true) :
    v = .apply (headOf v) (argumentsOf v) ∧ headOf v ∈ d.values := by
  cases v with
  | apply c args =>
      rw [isValue_apply] at value
      exact ⟨rfl, of_decide_eq_true value⟩
  | _ => exact absurd (show (false : Bool) = true from value) (by decide)

/-- The assignments of constructors to variables. -/
def assignments (constructors : List String) : List String → List (String → String)
  | [] => [fun _ => ""]
  | x :: xs => constructors.flatMap fun c => (assignments constructors xs).map fun κ => Function.update κ x c

theorem length_flatMap_const {α β : Type} (f : α → List β) (k : Nat) (same : ∀ a, (f a).length = k) :
    ∀ l : List α, (l.flatMap f).length = l.length * k
  | [] => by simp
  | a :: l => by
      rw [List.flatMap_cons, List.length_append, same a, length_flatMap_const f k same l, List.length_cons,
        Nat.succ_mul]
      omega

/-- **The number of assignments**: the number of constructors to the power of the number of variables. -/
theorem assignments_length (constructors : List String) : ∀ xs : List String,
    (assignments constructors xs).length = constructors.length ^ xs.length
  | [] => rfl
  | x :: xs => by
      rw [assignments, length_flatMap_const _ (constructors.length ^ xs.length)
        (fun c => by rw [List.length_map, assignments_length constructors xs]), List.length_cons]
      exact (pow_succ' _ _).symm

theorem assignment_values {constructors : List String} : ∀ {xs : List String} {κ : String → String},
    κ ∈ assignments constructors xs → ∀ x ∈ xs, κ x ∈ constructors
  | [], _, _, _, member => by cases member
  | y :: ys, κ, inList, x, member => by
      rw [assignments, List.mem_flatMap] at inList
      obtain ⟨c, value, inMap⟩ := inList
      obtain ⟨κ₀, earlier, rfl⟩ := List.mem_map.mp inMap
      by_cases same : x = y
      · subst same
        rw [Function.update_self]
        exact value
      · rw [Function.update_of_ne same]
        exact assignment_values earlier x ((List.mem_cons.mp member).resolve_left same)

theorem exists_assignment {constructors : List String} (κ : String → String) : ∀ xs : List String,
    (∀ x ∈ xs, κ x ∈ constructors) → ∃ κ' ∈ assignments constructors xs, ∀ x ∈ xs, κ' x = κ x
  | [], _ => ⟨fun _ => "", by simp [assignments], by simp⟩
  | y :: ys, values => by
      obtain ⟨κ₀, earlier, agree⟩ :=
        exists_assignment κ ys (fun x member => values x (List.mem_cons_of_mem _ member))
      refine ⟨Function.update κ₀ y (κ y), ?_, fun x member => ?_⟩
      · rw [assignments, List.mem_flatMap]
        exact ⟨κ y, values y (by simp), List.mem_map.mpr ⟨κ₀, earlier, rfl⟩⟩
      · by_cases same : x = y
        · subst same
          exact Function.update_self ..
        · rw [Function.update_of_ne same]
          exact agree x ((List.mem_cons.mp member).resolve_left same)

/-- **The expansion of an assignment**: the value-sorted unknown of a strict variable becomes the pattern of the
values headed by its constructor; every other unknown stays. -/
def expand (arity : String → Nat) (strict : List String) (κ : String → String) : Bool → List Tree → Tree
  | true, n => unknown true n
  | false, n =>
      match n with
      | [.leaf w] =>
          match name w with
          | some x => if x ∈ strict then valuePattern (κ x) (arity (κ x)) n else unknown false n
          | none => unknown false n
      | _ => unknown false n

theorem expand_strict (arity : String → Nat) {strict : List String} (κ : String → String) {x : String}
    (member : x ∈ strict) :
    expand arity strict κ false [.leaf (tag x)] = valuePattern (κ x) (arity (κ x)) [.leaf (tag x)] := by
  simp [expand, member]

/-- The composite of a substitution with an expansion, kept sorted: a value-sorted unknown whose image is no
value stays. -/
def composite (τ ε : Bool → List Tree → Tree) : Bool → List Tree → Tree
  | true, n => instantiate τ (ε true n)
  | false, n => if valueLike d (instantiate τ (ε false n)) then instantiate τ (ε false n) else unknown false n

theorem composite_sorted (τ ε : Bool → List Tree → Tree) : Sorted d (composite d τ ε) := by
  intro n
  simp only [composite]
  split
  · assumption
  · exact sorted_unknown d n

theorem composite_agree (arity : String → Nat) {left : Pattern} {κ : String → String}
    (values : ∀ x ∈ strictVariables d left, κ x ∈ d.values) (τ : Bool → List Tree → Tree) (x : String) :
    composite d τ (expand arity (strictVariables d left) κ) (sortOf d left x) [.leaf (tag x)] =
      instantiate τ (expand arity (strictVariables d left) κ (sortOf d left x) [.leaf (tag x)]) := by
  cases sorted : sortOf d left x with
  | true => rfl
  | false =>
      have inStrict : x ∈ strictVariables d left := by simpa [sortOf] using sorted
      have isValue : valueLike d (instantiate τ (expand arity (strictVariables d left) κ false [.leaf (tag x)])) =
          true := by
        rw [expand_strict arity κ inStrict, instantiate_valuePattern]
        exact valueLike_value d (values x inStrict) _
      simp only [composite, isValue, ite_true]

/-- The substitution that reads the arguments of the values bound to strict variables. -/
def argumentSub (σ : Bool → List Tree → Tree) (valueOf : String → Pattern) : Bool → List Tree → Tree
  | true, [.leaf w] => σ true [.leaf w]
  | true, [.leaf w, .leaf w'] =>
      match name w' with
      | some x => tree ((argumentsOf (valueOf x)).getD w.length (.apply "" []))
      | none => .leaf []
  | _, _ => .leaf []

theorem argumentSub_argument (σ : Bool → List Tree → Tree) (valueOf : String → Pattern) (j : Nat) (x : String) :
    argumentSub σ valueOf true (.leaf (List.replicate j true) :: [.leaf (tag x)]) =
      tree ((argumentsOf (valueOf x)).getD j (.apply "" [])) := by
  simp [argumentSub]

/-- **Every value at a strict position of a term's head has its declared arity**, as a computation. -/
def sized (arity : String → Nat) (r : Pattern) : Bool :=
  (d.strict (headOf r)).all fun q =>
    match (argumentsOf r)[q]? with
    | some (.apply c args) => !decide (c ∈ d.values) || args.length == arity c
    | _ => true

theorem sized_apply (arity : String → Nat) {c₀ : String} {arguments : List Pattern}
    (fits : sized d arity (.apply c₀ arguments) = true) {q : Nat} (strictPosition : q ∈ d.strict c₀)
    {c : String} {args : List Pattern} (at' : arguments[q]? = some (.apply c args)) (value : c ∈ d.values) :
    args.length = arity c := by
  unfold sized at fits
  have checked := List.all_eq_true.mp fits q strictPosition
  simp only [argumentsOf, at'] at checked
  simpa [value] using checked

variable (arity : String → Nat)

/-- **The elaborated sides of a rewrite**: one pair per assignment of value constructors to its strict variables,
with each value-sorted unknown replaced by the pattern of the values headed by its constructor. -/
def elaboratedSides (rule : RewriteRule) : List (Tree × Tree) :=
  (assignments d.values (strictVariables d rule.left)).map fun κ =>
    (instantiate (expand arity (strictVariables d rule.left) κ) (schema (sortOf d rule.left) rule.left),
      instantiate (expand arity (strictVariables d rule.left) κ) (schema (sortOf d rule.left) rule.right))

/-- **The clause count of the elaboration**: the number of value constructors to the power of the number of
strict variables of the rewrite. -/
theorem elaboratedSides_length (rule : RewriteRule) :
    (elaboratedSides d arity rule).length = d.values.length ^ (strictVariables d rule.left).length := by
  rw [elaboratedSides, List.length_map, assignments_length]

/-- **The elaborated clauses of a rewrite**: its elaborated sides, replaced in place. -/
def elaboratedClauses (rule : RewriteRule) : List (Clause Unit) :=
  (elaboratedSides d arity rule).map fun sides => inPlace sides.1 sides.2

theorem elaboratedClauses_length (rule : RewriteRule) :
    (elaboratedClauses d arity rule).length = d.values.length ^ (strictVariables d rule.left).length := by
  rw [elaboratedClauses, List.length_map, elaboratedSides_length]

/-- **The root contraction of the elaboration**: an instance of the elaborated sides of a live rewrite under an
arbitrary substitution. -/
def ContractsElaborated (lang : LanguageDef.Source) (a b : Tree) : Prop :=
  ∃ rule ∈ lang.rewrites, live d rule.left = true ∧ ∃ sides ∈ elaboratedSides d arity rule,
    ∃ τ : Bool → List Tree → Tree, instantiate τ sides.1 = a ∧ instantiate τ sides.2 = b

/-- **Every contraction of the elaboration is a contraction of the sorted schemas.** -/
theorem elaborated_sound {lang : LanguageDef.Source} (ok : Admitted lang) {a b : Tree}
    (contracts : ContractsElaborated d arity lang a b) : Contracts d lang a b := by
  obtain ⟨rule, member, alive, sides, inSides, τ, met, made⟩ := contracts
  obtain ⟨κ, assigned, rfl⟩ := List.mem_map.mp inSides
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  obtain ⟨_, _, origin⟩ := exists_schema (compile_origins compiled) member
  have values := assignment_values assigned
  have met' : instantiate τ (instantiate (expand arity (strictVariables d rule.left) κ)
      (schema (sortOf d rule.left) rule.left)) = a := met
  have made' : instantiate τ (instantiate (expand arity (strictVariables d rule.left) κ)
      (schema (sortOf d rule.left) rule.right)) = b := made
  refine ⟨rule, member, alive,
    ⟨composite d τ (expand arity (strictVariables d rule.left) κ), composite_sorted d τ _⟩, ?_, ?_⟩
  · rw [← met', ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.left (fun x _ => composite_agree d arity values τ x)
  · rw [← made', ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.right (fun x _ => composite_agree d arity values τ x)

/-- **Every contraction of the sorted schemas at a redex whose strict values have their declared arities is a
contraction of the elaboration.** -/
theorem elaborated_complete {lang : LanguageDef.Source} (ok : Admitted lang) {r : Pattern} {b : Tree}
    (fits : sized d arity r = true) (contracts : Contracts d lang (tree r) b) :
    ContractsElaborated d arity lang (tree r) b := by
  obtain ⟨rule, member, alive, σ, met, made⟩ := contracts
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  obtain ⟨_, _, origin⟩ := exists_schema (compile_origins compiled) member
  obtain ⟨c₀, arguments, isApp⟩ := ok.headed rule member
  obtain ⟨bindings, bound⟩ := exists_bindings σ.1 (sortOf d rule.left) (freeVars rule.left)
    (captures_schema σ.1 (sortOf d rule.left) rule.left _ r origin.left met)
  have redex : r = applyBindings bindings rule.left := tree_injective
    (met.symm.trans (instantiate_schema σ.1 (sortOf d rule.left) bindings rule.left _ origin.left bound))
  have strictValue : ∀ x ∈ strictVariables d rule.left,
      d.isValue (applyBindings bindings (.fvar x)) = true := by
    intro x inStrict
    have sorted : sortOf d rule.left x = false := by simp [sortOf, inStrict]
    have holds := bound x (strictVariables_subset d inStrict)
    rw [sorted] at holds
    rw [← valueLike_tree, ← holds]
    exact σ.2 _
  have strictShape : ∀ x ∈ strictVariables d rule.left, ∃ c args,
      applyBindings bindings (.fvar x) = .apply c args ∧ c ∈ d.values ∧ args.length = arity c := by
    intro x inStrict
    obtain ⟨shape, value⟩ := value_shape d (strictValue x inStrict)
    refine ⟨_, _, shape, value, ?_⟩
    rw [isApp] at inStrict
    obtain ⟨q, strictPosition, at'⟩ := (mem_strictVariables d).mp inStrict
    have fits' : sized d arity (.apply c₀ (arguments.map (applyBindings bindings))) = true := by
      rw [← applyBindings_apply, ← isApp, ← redex]
      exact fits
    refine sized_apply d arity fits' strictPosition ?_ value
    rw [List.getElem?_map, at', Option.map_some]
    exact congrArg some shape
  obtain ⟨κ, assigned, agree⟩ := exists_assignment (constructors := d.values)
    (fun x => headOf (applyBindings bindings (.fvar x))) (strictVariables d rule.left)
    (fun x inStrict => (value_shape d (strictValue x inStrict)).2)
  have agreeAll : ∀ x ∈ freeVars rule.left,
      instantiate (argumentSub σ.1 fun x => applyBindings bindings (.fvar x))
          (expand arity (strictVariables d rule.left) κ (sortOf d rule.left x) [.leaf (tag x)]) =
        σ.1 (sortOf d rule.left x) [.leaf (tag x)] := by
    intro x inLeft
    cases sorted : sortOf d rule.left x with
    | true =>
        show instantiate _ (unknown true [.leaf (tag x)]) = _
        rw [instantiate_unknown]
        rfl
    | false =>
        have inStrict : x ∈ strictVariables d rule.left := by simpa [sortOf] using sorted
        have holds := bound x inLeft
        rw [sorted] at holds
        obtain ⟨c, args, shape, -, arityIs⟩ := strictShape x inStrict
        have headIs : κ x = c := by rw [agree x inStrict, shape]; rfl
        rw [expand_strict arity κ inStrict, headIs, holds, shape, ← arityIs]
        refine instantiate_value _ c args _ fun j inRange => ?_
        rw [argumentSub_argument, shape]
        simp [argumentsOf, inRange]
  have allAgree : ∀ x ∈ freeVars rule.right,
      instantiate (argumentSub σ.1 fun x => applyBindings bindings (.fvar x))
          (expand arity (strictVariables d rule.left) κ (sortOf d rule.left x) [.leaf (tag x)]) =
        σ.1 (sortOf d rule.left x) [.leaf (tag x)] := fun x inRight => agreeAll x (origin.bound x inRight)
  refine ⟨rule, member, alive, _, List.mem_map.mpr ⟨κ, assigned, rfl⟩,
    argumentSub σ.1 fun x => applyBindings bindings (.fvar x), ?_, ?_⟩
  · show instantiate _ (instantiate (expand arity (strictVariables d rule.left) κ)
      (schema (sortOf d rule.left) rule.left)) = tree r
    rw [← met, ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.left agreeAll
  · show instantiate _ (instantiate (expand arity (strictVariables d rule.left) κ)
      (schema (sortOf d rule.left) rule.right)) = b
    rw [← made, ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.right allAgree

/-- **The meaning of the elaboration.** On the encoding of a term whose strict values have their declared
arities, the instances of the elaborated sides under arbitrary substitutions are exactly the contractions of
ready redexes by the language's root step. -/
theorem elaborated_iff (env : RelationEnv) {lang : LanguageDef.Source} (spec : Spec) (ok : Admitted lang) (r : Pattern)
    (b : Tree) (fits : sized spec.declaration arity r = true) :
    ContractsElaborated spec.declaration arity lang (tree r) b ↔
      reaction spec.declaration (Root env lang spec) (tree r) b :=
  ⟨fun contracts => (contracts_iff env spec ok r b).mp (elaborated_sound spec.declaration arity ok contracts),
    fun reacts => elaborated_complete spec.declaration arity ok fits ((contracts_iff env spec ok r b).mpr reacts)⟩

/-- **The elaborated sides hold no value-sorted unknown**: their instances depend only on the unknowns that range
over every tree. -/
theorem elaborated_plain {lang : LanguageDef.Source} (ok : Admitted lang) {rule : RewriteRule}
    (member : rule ∈ lang.rewrites) {sides : Tree × Tree} (inSides : sides ∈ elaboratedSides d arity rule)
    (τ τ' : Bool → List Tree → Tree) (same : ∀ n, τ true n = τ' true n) :
    instantiate τ sides.1 = instantiate τ' sides.1 ∧ instantiate τ sides.2 = instantiate τ' sides.2 := by
  obtain ⟨κ, assigned, rfl⟩ := List.mem_map.mp inSides
  obtain ⟨compiledSchemas, compiled⟩ := ok.compiled
  obtain ⟨_, _, origin⟩ := exists_schema (compile_origins compiled) member
  have agreeAll : ∀ x : String,
      instantiate τ (expand arity (strictVariables d rule.left) κ (sortOf d rule.left x) [.leaf (tag x)]) =
        instantiate τ' (expand arity (strictVariables d rule.left) κ (sortOf d rule.left x) [.leaf (tag x)]) := by
    intro x
    cases sorted : sortOf d rule.left x with
    | true =>
        show instantiate τ (unknown true [.leaf (tag x)]) = instantiate τ' (unknown true [.leaf (tag x)])
        rw [instantiate_unknown, instantiate_unknown]
        exact same _
    | false =>
        have inStrict : x ∈ strictVariables d rule.left := by simpa [sortOf] using sorted
        rw [expand_strict arity κ inStrict, instantiate_valuePattern, instantiate_valuePattern]
        exact congrArg _ (List.map_congr_left fun j _ => same _)
  constructor
  · show instantiate τ (instantiate _ (schema (sortOf d rule.left) rule.left)) =
      instantiate τ' (instantiate _ (schema (sortOf d rule.left) rule.left))
    rw [← instantiate_comp, ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.left (fun x _ => agreeAll x)
  · show instantiate τ (instantiate _ (schema (sortOf d rule.left) rule.right)) =
      instantiate τ' (instantiate _ (schema (sortOf d rule.left) rule.right))
    rw [← instantiate_comp, ← instantiate_comp]
    exact schema_congr _ _ _ _ _ origin.right (fun x _ => agreeAll x)

#print axioms values_not_finitely_presented
#print axioms valuePatterns_exact
#print axioms valuePatterns_miss
#print axioms elaboratedClauses_length
#print axioms elaborated_sound
#print axioms elaborated_complete
#print axioms elaborated_iff
#print axioms elaborated_plain

end Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts
