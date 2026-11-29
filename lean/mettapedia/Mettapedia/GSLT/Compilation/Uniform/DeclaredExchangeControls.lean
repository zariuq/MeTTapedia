import Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus
import Mettapedia.OSLF.Syntax.RestrictionExchangeControls

/-!
# Controls: π's restriction exchange under its declaration and under the capture convention

* **Positive: the written exchange, then communication.** In `ν x. ν y. {y(w). 0, y<x>}` the exchange under its
  declaration exchanges the references of the body to the two restricted names, giving `ν x. ν y. {x(w). 0, x<y>}`,
  which communicates to `ν x. ν y. {0}`. The compiled run of π with its exchange declared moves from the first row to
  the second by an equation move, from there to the third by a step move, and reaches the third
  (`exchange_communicates`).
* **Negative: the capture convention reads the exchange as the identity.** π's canonical presentation reads the
  exchange by the capture convention (`piCanonical`). Every sorted equation instance from `ν x. ν y. y<x>`, at every
  place, is the term itself (`capture_instances_identity`): the exchange is the one equation whose matched side
  matches it, and its two sides are one pattern. Under the declaration the instance exchanges the two names, to
  `ν x. ν y. x<y>` (`declared_instance_exchanges`), and the declared run moves there in one move
  (`declared_exchanges`).
* **Negative: the capture convention never reaches the exchanged term.** A term is in order (`inOrder`) when it holds
  no input and each output on two bound names outputs a name bound outside the binder of its channel. Read by the
  capture convention, every equation of π is premise-free with sides of no input, output or explicit substitution,
  each holding the metavariables of the other, so an instance keeps a term in order: its matched values are in order
  exactly when the matched term is, and the produced term holds each value lifted, which keeps the order of bound
  indices (`rule_inOrder`, `inOrder_lift`). The laws of parallel composition permute, splice and drop components and
  keep the order too, and so every equation step does (`equationStep_inOrder`). A term in order takes no sorted step:
  it holds no input (`inOrder_no_sortedStepAt`). So the compiled run of the canonical presentation from the row of
  `ν x. ν y. y<x>` reaches exactly the rows of the processes equal to it modulo the equations, never the row of
  `ν x. ν y. x<y>`, which is not in order, and no move takes it there (`capture_never_exchanges`,
  `capture_no_exchange_move`); the declared run moves there in one move.
-/

set_option autoImplicit false
set_option maxRecDepth 16384

namespace Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match
open Mettapedia.OSLF.MeTTaIL.MatchSpec (MatchRel MatchArgsRel MatchBagRel matchPattern_sound
  mergeBindings_subsumed_left mergeBindings_subsumed_right)
open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.Substitution (liftBVars liftBVarsList_eq_map)
open Mettapedia.OSLF.MeTTaIL.ContextualStep (engineBasePremises mem_rewriteAt_iff_stepAt)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (ReferenceProfile)
open Mettapedia.OSLF.MeTTaIL.ReflectiveCanonical (matchPatternForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ReflectiveSubstitution (applyBindingsForRule applyBindingsForRule_eq_syntactic)
open Mettapedia.OSLF.MeTTaIL.ScopedEquationExecution (orientedRule)
open Mettapedia.OSLF.MeTTaIL.DerivedContexts (OneHoleContext)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.LanguageDef.SortedRewriting
open Mettapedia.GSLT.LanguageDef.EquationSemantics (SortedEquationInstance SortedEquationInstanceAt
  SortedEquationGenerator SortedEquationContextStep SortedDerivedInstance AlgebraRule readsRaw)
open Mettapedia.GSLT.LanguageDef.EquationSortInference (orientationScope)
open Mettapedia.GSLT.LanguageDef.DeclaredSchemaTypingCheck (declaredTyping_of_check)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)
open Mettapedia.OSLF.Binding.RestrictionExchangeControls (exchangeSource exchangedSource)
open DemandTransformation (Moves)
open DemandRules (premiseRelations)
open EquationRules (clausesOf moves placeRow)
open TypedEquations
open TypedCorrespondenceControls (empty_rows empty_builtinRows)
open TypedCorrespondenceModules (procSort)
open TypedCorrespondenceProcessCalculi (pi typesRedexesOn_proc)
open MatchesAndInstances (mem_of_mergeBindings)
open TypedEquationsPiCalculus
open scoped Mettapedia.GSLT.LanguageDef.ModuleSource.ComputedViews

/-! ## Positive: the written exchange, then communication -/

def piNil : Pattern := .apply "PiNil" []

/-- A restriction. -/
def piNu (body : Pattern) : Pattern := .apply "PiNu" [.lambda none body]

/-- A parallel composition. -/
def piPar (elements : List Pattern) : Pattern := .collection .hashBag elements none

/-- `x(w). P`, an input on the name bound `channel` binders above. -/
def piInp (channel : ℕ) (body : Pattern) : Pattern := .apply "PiInp" [.bvar channel, .lambda none body]

/-- `x<z>`, an output of the name bound `datum` binders above on the one bound `channel` binders above. -/
def piOut (channel datum : ℕ) : Pattern := .apply "PiOut" [.bvar channel, .bvar datum]

/-- `ν x. ν y. {y(w). 0, y<x>}`. -/
def written : Pattern := piNu (piNu (piPar [piInp 0 piNil, piOut 0 1]))

/-- `ν x. ν y. {x(w). 0, x<y>}`: the body with its references to the two restricted names exchanged. -/
def swapped : Pattern := piNu (piNu (piPar [piInp 1 piNil, piOut 1 0]))

/-- `ν x. ν y. {0}`, the reduct of the communication. -/
def communicated : Pattern := piNu (piNu (piPar [piNil]))

/-- π's restriction exchange, carrying its declaration. -/
def exchangeEquation : Equation := piDeclaredCanonical.equations[1]'(by decide +kernel)

def writtenObject : ObjectTerm piDeclaredCanonical [] procSort :=
  ⟨written, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def swappedObject : ObjectTerm piDeclaredCanonical [] procSort :=
  ⟨swapped, checkOpenPatternWellSorted_sound (by decide +kernel)⟩
def communicatedObject : ObjectTerm piDeclaredCanonical [] procSort :=
  ⟨communicated, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **The exchange under its declaration**: `ν x. ν y. {y(w). 0, y<x>} = ν x. ν y. {x(w). 0, x<y>}`, the declaration
giving `P` its two binders exchanged on the right. -/
theorem exchange_instance :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort written swapped :=
  ⟨0, .declared (equation := exchangeEquation) (orientation := .forward)
    (scope := orientationScope piDeclaredCanonical exchangeEquation .forward procSort)
    (spec := (orientedRule exchangeEquation .forward).bindings.get (by decide +kernel))
    (bindings := [("P", piPar [piInp 0 piNil, piOut 0 1])]) (List.getElem_mem _) (by decide +kernel)
    (by decide +kernel) (Option.some_get _).symm writtenObject.2 (by decide +kernel)
    (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **The exchange step at the root.** -/
theorem exchange_step :
    SortedEquationContextStep (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort written swapped :=
  .inContext .hole (.here writtenObject.2.1) (representationCompatible_apply "PiNu" "PiNu" _ _)
    (.inl exchange_instance)

/-- **The communication**: `ν x. ν y. {x(w). 0, x<y>}` steps to `ν x. ν y. {0}` by `Comm` under both restrictions,
sorted at `Proc`. -/
theorem swapped_sortedStep :
    SortedStep (engineBasePremises RelationEnv.empty) piDeclaredCanonical FreeTypeContext.empty [] procSort swapped
      communicated :=
  (TypesRedexesAt.step_iff_sortedStep ⟨{procSort}, Set.mem_singleton _, piDeclaredCanonical_typesRedexesOn⟩
    piDeclaredCanonical_valid piDeclaredCanonical_choice
    (engineBasePremises_sorted (empty_rows piDeclaredCanonical _) (empty_builtinRows piDeclaredCanonical _))
    nil_mem_collectionFreeContexts_empty swappedObject.2).mp
    ⟨3, mem_rewriteAt_iff_stepAt.mp (by decide +kernel)⟩

/-- **Positive: the written exchange, then communication.** In the sorted GSLT of π with its exchange declared,
`ν x. ν y. {y(w). 0, y<x>}` rewrites to `ν x. ν y. {0}` through its representative `ν x. ν y. {x(w). 0, x<y>}`,
which the exchange gives and which communicates. The compiled run moves from the first row to the row of that
representative by an equation move, from there to the row of `ν x. ν y. {0}` by a step move, and reaches it, as
`pi_compiledGSLT` states. -/
theorem exchange_communicates : ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
    (objectGSLT (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort).Step writtenObject
      communicatedObject ∧
    Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves (placeRow [] procSort written)
      (placeRow [] procSort swapped) ∧
    Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves (placeRow [] procSort swapped)
      (placeRow [] procSort communicated) ∧
    Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves)
      (placeRow [] procSort written) (placeRow [] procSort communicated) := by
  obtain ⟨program, computed, compiled⟩ := pi_compiledGSLT
  obtain ⟨move, -⟩ := compiled nil_mem_collectionFreeContexts_empty
  have rewritten : (objectGSLT (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort).Step
      writtenObject communicatedObject :=
    ⟨swappedObject, communicatedObject, Relation.EqvGen.rel _ _ exchange_step, swapped_sortedStep,
      Relation.EqvGen.refl _⟩
  have exchanged := (move writtenObject _).mpr ⟨swappedObject, rfl, .inr (.inl exchange_step)⟩
  have reacted := (move swappedObject _).mpr ⟨communicatedObject, rfl, .inl swapped_sortedStep⟩
  exact ⟨program, computed, rewritten, exchanged, reacted, (Relation.ReflTransGen.single exchanged).tail reacted⟩

/-! ## The capture convention -/

/-- **π's canonical presentation**, which reads the restriction exchange by the capture convention. -/
def piCanonical : LanguageDef := module_language_view% (some pi.eraseBinderMetadata)

theorem pi_canonical : pi.eraseBinderMetadata = piCanonical := by decide_cbv

theorem piCanonical_valid : piCanonical.validate = [] := by decide_cbv

theorem piCanonical_choice : CollectionChoiceDeterministic piCanonical :=
  collectionChoiceDeterministic_of_check (by decide +kernel)

theorem piCanonical_aligned : ReferenceProfile piCanonical := by
  unfold ReferenceProfile
  decide +kernel

theorem piCanonical_typesRedexesOn :
    TypesRedexesOn [] piCanonical FreeTypeContext.empty (collectionFreeContexts FreeTypeContext.empty) {procSort} :=
  typesRedexesOn_proc piCanonical_valid (by decide +kernel) (by decide_cbv) (by decide_cbv)

theorem piCanonical_readPlainly : ∀ e ∈ piCanonical.equations, EquationReadPlainly e := by decide_cbv

theorem piCanonical_bindersClosed :
    BindersClosed piCanonical procSort (collectionFreeContexts FreeTypeContext.empty) :=
  bindersClosed_collectionFree (by decide_cbv)

theorem piCanonical_compiles : ∃ program, clausesOf piCanonical [] = .ok program := by
  have compiles : (clausesOf piCanonical []).isOk = true := by decide +kernel
  cases outcome : clausesOf piCanonical [] with
  | ok program => exact ⟨program, rfl⟩
  | error _ => rw [outcome] at compiles; cases compiles

/-- `ν x. ν y. y<x>`, a process of the canonical presentation. -/
def sourceObject : ObjectTerm piCanonical [] procSort :=
  ⟨exchangeSource, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- `ν x. ν y. x<y>`, a process of the canonical presentation. -/
def exchangedObject : ObjectTerm piCanonical [] procSort :=
  ⟨exchangedSource, checkOpenPatternWellSorted_sound (by decide +kernel)⟩

/-- **The equations of the canonical presentation are read by the capture convention**, premise-free, and from
`ν x. ν y. y<x>` each orientation of each returns the term itself. -/
theorem capture_reducts : ∀ e ∈ piCanonical.equations, readsRaw e = true ∧ e.premises = [] ∧
    (∀ bindings ∈ matchPattern (orientedRule e .forward).left exchangeSource,
      applyBindingsForRule piCanonical (orientedRule e .forward) bindings = exchangeSource) ∧
    ∀ bindings ∈ matchPattern (orientedRule e .reverse).left exchangeSource,
      applyBindingsForRule piCanonical (orientedRule e .reverse) bindings = exchangeSource := by
  decide +kernel

/-- **Negative: under the capture convention every sorted equation instance from `ν x. ν y. y<x>` is the
identity**, at every place: the restriction exchange is the one equation whose matched side matches it, and its two
sides, their binder names erased, are one pattern. -/
theorem capture_instances_identity {bound : List TypeExpr} {type : TypeExpr} {target : Pattern}
    (instance' : SortedEquationInstance (engineBasePremises RelationEnv.empty) piCanonical bound type exchangeSource
      target) :
    target = exchangeSource := by
  obtain ⟨_, instance'⟩ := instance'
  cases instance' with
  | oriented member _raw _object matched premises _typed _sortedBindings _spliced applied =>
      rename_i equation orientation _scope initial final
      obtain ⟨-, premiseFree, forward, reverse⟩ := capture_reducts equation member
      rw [premiseFree] at premises
      cases premises
      rw [← applied]
      cases orientation with
      | forward => exact forward initial matched
      | reverse => exact reverse initial matched
  | declared member notRaw => exact absurd (capture_reducts _ member).1 (by simp [notRaw])

/-- **The declared instance exchanges the two names**: `ν x. ν y. y<x> = ν x. ν y. x<y>`. -/
theorem declared_instance_exchanges :
    SortedEquationInstance (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort exchangeSource
      exchangedSource :=
  ⟨0, .declared (equation := exchangeEquation) (orientation := .forward)
    (scope := orientationScope piDeclaredCanonical exchangeEquation .forward procSort)
    (spec := (orientedRule exchangeEquation .forward).bindings.get (by decide +kernel))
    (bindings := [("P", piOut 0 1)]) (List.getElem_mem _) (by decide +kernel)
    (by decide +kernel) (Option.some_get _).symm (checkOpenPatternWellSorted_sound (by decide +kernel))
    (by decide +kernel) (declaredTyping_of_check (by decide +kernel)) (sortedBindings_of_check (by decide +kernel))
    (restsSpliced_of_check (by decide +kernel)) (by decide +kernel)⟩

/-- **The declared run exchanges the two names in one move**: its compiled run moves from the row of
`ν x. ν y. y<x>` to the row of `ν x. ν y. x<y>`, by the exchange at the root. -/
theorem declared_exchanges : ∃ program, clausesOf piDeclaredCanonical [] = .ok program ∧
    Moves (premiseRelations RelationEnv.empty piDeclaredCanonical) program moves (placeRow [] procSort exchangeSource)
      (placeRow [] procSort exchangedSource) := by
  obtain ⟨program, computed, compiled⟩ := pi_compiledGSLT
  have source : OpenPatternWellSorted piDeclaredCanonical FreeTypeContext.empty [] procSort exchangeSource :=
    checkOpenPatternWellSorted_sound (by decide +kernel)
  have step : SortedEquationContextStep (engineBasePremises RelationEnv.empty) piDeclaredCanonical [] procSort
      exchangeSource exchangedSource :=
    .inContext .hole (.here source.1) (representationCompatible_apply "PiNu" "PiNu" _ _)
      (.inl declared_instance_exchanges)
  exact ⟨program, computed, ((compiled nil_mem_collectionFreeContexts_empty).1 ⟨_, source⟩ _).mpr
    ⟨⟨exchangedSource, checkOpenPatternWellSorted_sound (by decide +kernel)⟩, rfl, .inr (.inl step)⟩⟩

/-! ## Terms in order

A term is in order when it holds no input and each output on two bound names outputs a name bound outside the binder
of its channel. -/

/-- **Arguments in order**: two bound names, the first bound inside the binder of the second. Any other list of
arguments is in order. -/
def pairInOrder (arguments : List Pattern) : Bool :=
  match arguments with
  | [channel, datum] =>
      match channel, datum with
      | .bvar channel, .bvar datum => decide (channel < datum)
      | _, _ => true
  | _ => true

/-- **A node in order**: no input, and an output whose arguments are in order. -/
def nodeInOrder (label : String) (arguments : List Pattern) : Bool :=
  label != "PiInp" && (label != "PiOut" || pairInOrder arguments)

mutual
  /-- **A term in order**: every node of it is in order. -/
  def inOrder : Pattern → Bool
    | .bvar _ => true
    | .fvar _ => true
    | .apply label arguments => nodeInOrder label arguments && inOrderList arguments
    | .lambda _ body => inOrder body
    | .multiLambda _ _ body => inOrder body
    | .subst body replacement => inOrder body && inOrder replacement
    | .collection _ elements _ => inOrderList elements

  def inOrderList : List Pattern → Bool
    | [] => true
    | pattern :: patterns => inOrder pattern && inOrderList patterns
end

theorem inOrderList_iff : ∀ patterns : List Pattern,
    inOrderList patterns = true ↔ ∀ p ∈ patterns, inOrder p = true
  | [] => by simp [inOrderList]
  | _ :: patterns => by simp [inOrderList, inOrderList_iff patterns]

theorem inOrderList_append : ∀ first second : List Pattern,
    inOrderList (first ++ second) = (inOrderList first && inOrderList second)
  | [], _ => by simp [inOrderList]
  | _ :: first, second => by simp [inOrderList, inOrderList_append first second, Bool.and_assoc]

theorem inOrderList_perm {first second : List Pattern} (permutation : first.Perm second) :
    inOrderList first = inOrderList second :=
  Bool.eq_iff_iff.mpr (by
    rw [inOrderList_iff, inOrderList_iff]
    exact ⟨fun all p inside => all p (permutation.mem_iff.mpr inside),
      fun all p inside => all p (permutation.mem_iff.mp inside)⟩)

/-- **A lift keeps arguments in order**: it shifts the bound indices at or above its cutoff, which keeps their
order. -/
theorem pairInOrder_lift (cutoff shift : ℕ) (arguments : List Pattern) :
    pairInOrder (arguments.map (liftBVars cutoff shift)) = pairInOrder arguments := by
  rcases arguments with _ | ⟨channel, _ | ⟨datum, _ | ⟨_, _⟩⟩⟩
  · rfl
  · rfl
  · cases channel <;> cases datum <;> simp only [List.map_cons, List.map_nil, liftBVars] <;> (try split_ifs) <;>
      simp only [pairInOrder] <;> (simp only [decide_eq_decide]; omega)
  · rfl

mutual
  /-- **A lift keeps a term in order.** -/
  theorem inOrder_lift (cutoff shift : ℕ) : ∀ pattern : Pattern,
      inOrder (liftBVars cutoff shift pattern) = inOrder pattern
    | .bvar _ => by simp only [liftBVars]; split <;> rfl
    | .fvar _ => rfl
    | .apply label arguments => by
        simp only [liftBVars, liftBVarsList_eq_map, inOrder, nodeInOrder, pairInOrder_lift,
          inOrderList_lift cutoff shift arguments]
    | .lambda _ body => by simp only [liftBVars, inOrder, inOrder_lift (cutoff + 1) shift body]
    | .multiLambda arity _ body => by simp only [liftBVars, inOrder, inOrder_lift (cutoff + arity) shift body]
    | .subst body replacement => by
        simp only [liftBVars, inOrder, inOrder_lift (cutoff + 1) shift body, inOrder_lift cutoff shift replacement]
    | .collection _ elements _ => by
        simp only [liftBVars, liftBVarsList_eq_map, inOrder, inOrderList_lift cutoff shift elements]

  theorem inOrderList_lift (cutoff shift : ℕ) : ∀ patterns : List Pattern,
      inOrderList (patterns.map (liftBVars cutoff shift)) = inOrderList patterns
    | [] => rfl
    | pattern :: patterns => by
        simp only [List.map_cons, inOrderList, inOrder_lift cutoff shift pattern,
          inOrderList_lift cutoff shift patterns]
end

/-- A term that is a bound variable. -/
def isBVar : Pattern → Bool
  | .bvar _ => true
  | _ => false

theorem fill_isBVar {pattern : Pattern} (notBVar : isBVar pattern = false) :
    ∀ context : OneHoleContext, isBVar (context.fill pattern) = false
  | .hole => notBVar
  | .apply .. | .lambda .. | .multiLambda .. | .substBody .. | .substReplacement .. | .collection .. => rfl

/-- **Arguments with an element that is no bound variable are in order.** -/
theorem pairInOrder_of_not_bvar {before after : List Pattern} {inner : Pattern} (notBVar : isBVar inner = false) :
    pairInOrder (before ++ inner :: after) = true := by
  rcases before with _ | ⟨first, _ | ⟨second, rest⟩⟩
  · rcases after with _ | ⟨datum, _ | ⟨third, rest⟩⟩
    · rfl
    · cases inner <;> simp_all [isBVar, pairInOrder]
    · rfl
  · rcases after with _ | ⟨_, _⟩
    · cases first <;> cases inner <;> simp_all [isBVar, pairInOrder]
    · rfl
  · cases rest <;> rfl

/-- **A replacement of no bound variable by no bound variable that keeps the order keeps that of every filling.** -/
theorem fill_inOrder {first second : Pattern} (same : inOrder first = inOrder second)
    (firstFree : isBVar first = false) (secondFree : isBVar second = false) :
    ∀ context : OneHoleContext, inOrder (context.fill first) = inOrder (context.fill second)
  | .hole => same
  | .apply label before inner after => by
      have innerSame := fill_inOrder same firstFree secondFree inner
      simp only [OneHoleContext.fill, inOrder, nodeInOrder,
        pairInOrder_of_not_bvar (before := before) (after := after) (fill_isBVar firstFree inner),
        pairInOrder_of_not_bvar (before := before) (after := after) (fill_isBVar secondFree inner),
        inOrderList_append, inOrderList, innerSame]
  | .lambda _ inner => by
      simpa only [OneHoleContext.fill, inOrder] using fill_inOrder same firstFree secondFree inner
  | .multiLambda _ _ inner => by
      simpa only [OneHoleContext.fill, inOrder] using fill_inOrder same firstFree secondFree inner
  | .substBody inner _ => by
      simp only [OneHoleContext.fill, inOrder, fill_inOrder same firstFree secondFree inner]
  | .substReplacement _ inner => by
      simp only [OneHoleContext.fill, inOrder, fill_inOrder same firstFree secondFree inner]
  | .collection _ before inner after _ => by
      simp only [OneHoleContext.fill, inOrder, inOrderList_append, inOrderList,
        fill_inOrder same firstFree secondFree inner]

/-! ## Instances read by the capture convention keep terms in order -/

mutual
  /-- **A silent schema**: no input, no output, no explicit substitution and no vector. -/
  def silent : Pattern → Bool
    | .bvar _ => true
    | .fvar _ => true
    | .apply label arguments => label != "PiInp" && label != "PiOut" && silentList arguments
    | .lambda _ body => silent body
    | .multiLambda _ _ body => silent body
    | .subst _ _ => false
    | .collection kind elements _ => kind != .vec && silentList elements

  def silentList : List Pattern → Bool
    | [] => true
    | pattern :: patterns => silent pattern && silentList patterns
end

mutual
  /-- **The metavariables of a schema**: each element metavariable with none, each rest with the kind of its
  collection. -/
  def metavariables : Pattern → List (String × Option CollType)
    | .bvar _ => []
    | .fvar name => [(name, none)]
    | .apply _ arguments => metavariablesList arguments
    | .lambda _ body => metavariables body
    | .multiLambda _ _ body => metavariables body
    | .subst body replacement => metavariables body ++ metavariables replacement
    | .collection kind elements rest => metavariablesList elements ++ (rest.map fun name => (name, some kind)).toList

  def metavariablesList : List Pattern → List (String × Option CollType)
    | [] => []
    | pattern :: patterns => metavariables pattern ++ metavariablesList patterns
end

/-- A schema headed by a constructor or a collection. -/
def headed : Pattern → Bool
  | .apply .. => true
  | .collection .. => true
  | _ => false

/-- **An entry keyed by a metavariable**: an element metavariable, or a rest bound to a collection of its kind. -/
def Keyed (occurring : List (String × Option CollType)) (name : String) (value : Pattern) : Prop :=
  (name, none) ∈ occurring ∨ ∃ kind elements, (name, some kind) ∈ occurring ∧ value = .collection kind elements none

theorem Keyed.mono {first second : List (String × Option CollType)} (included : ∀ x ∈ first, x ∈ second)
    {name : String} {value : Pattern} (keyed : Keyed first name value) : Keyed second name value :=
  keyed.imp (included _) fun ⟨kind, elements, inside, shape⟩ => ⟨kind, elements, included _ inside, shape⟩

mutual
  /-- **The entries a silent schema matches**: each is keyed by a metavariable of the schema, and in order when the
  matched term is. -/
  theorem matchRel_entries {schema target : Pattern} {bindings : Bindings} (matched : MatchRel schema target bindings)
      (schemaSilent : silent schema = true) :
      ∀ entry ∈ bindings, Keyed (metavariables schema) entry.1 entry.2 ∧
        (inOrder target = true → inOrder entry.2 = true) := by
    cases matched with
    | fvar =>
        intro entry inside
        rw [List.mem_singleton.mp inside]
        exact ⟨.inl (by simp [metavariables]), id⟩
    | bvar => intro _ inside; cases inside
    | apply argumentsMatched _ =>
        simp only [silent, Bool.and_eq_true] at schemaSilent
        intro entry inside
        obtain ⟨keyed, ordered⟩ := matchArgs_entries argumentsMatched schemaSilent.2 entry inside
        refine ⟨by simpa only [metavariables] using keyed, fun targetInOrder => ordered ?_⟩
        simp only [inOrder, Bool.and_eq_true] at targetInOrder
        exact targetInOrder.2
    | lambda bodyMatched =>
        simp only [silent] at schemaSilent
        intro entry inside
        obtain ⟨keyed, ordered⟩ := matchRel_entries bodyMatched schemaSilent entry inside
        exact ⟨by simpa only [metavariables] using keyed, fun targetInOrder => ordered (by
          simpa only [inOrder] using targetInOrder)⟩
    | multiLambda bodyMatched =>
        simp only [silent] at schemaSilent
        intro entry inside
        obtain ⟨keyed, ordered⟩ := matchRel_entries bodyMatched schemaSilent entry inside
        exact ⟨by simpa only [metavariables] using keyed, fun targetInOrder => ordered (by
          simpa only [inOrder] using targetInOrder)⟩
    | collection _ bagMatched =>
        simp only [silent, Bool.and_eq_true] at schemaSilent
        intro entry inside
        obtain ⟨keyed, ordered⟩ := matchBag_entries bagMatched schemaSilent.2 entry inside
        exact ⟨by simpa only [metavariables] using keyed, fun targetInOrder => ordered (by
          simpa only [inOrder] using targetInOrder)⟩
    | vector => simp [silent] at schemaSilent
    | vectorRest => simp [silent] at schemaSilent
    | subst => simp [silent] at schemaSilent
  termination_by sizeOf schema

  theorem matchArgs_entries {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) (schemasSilent : silentList schemas = true) :
      ∀ entry ∈ bindings, Keyed (metavariablesList schemas) entry.1 entry.2 ∧
        (inOrderList targets = true → inOrder entry.2 = true) := by
    cases matched with
    | nil => intro _ inside; cases inside
    | cons headMatched tailMatched merged =>
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        intro entry inside
        rcases mem_of_mergeBindings merged inside with fromHead | fromTail
        · obtain ⟨keyed, ordered⟩ := matchRel_entries headMatched schemasSilent.1 entry fromHead
          refine ⟨keyed.mono fun _ member => by simp [metavariablesList, member], fun targetsInOrder => ordered ?_⟩
          simp only [inOrderList, Bool.and_eq_true] at targetsInOrder
          exact targetsInOrder.1
        · obtain ⟨keyed, ordered⟩ := matchArgs_entries tailMatched schemasSilent.2 entry fromTail
          refine ⟨keyed.mono fun _ member => by simp [metavariablesList, member], fun targetsInOrder => ordered ?_⟩
          simp only [inOrderList, Bool.and_eq_true] at targetsInOrder
          exact targetsInOrder.2
  termination_by sizeOf schemas

  theorem matchBag_entries {schemas : List Pattern} {rest : Option String} {kind : CollType}
      {targets : List Pattern} {bindings : Bindings} (matched : MatchBagRel schemas rest kind targets bindings)
      (schemasSilent : silentList schemas = true) :
      ∀ entry ∈ bindings,
        Keyed (metavariablesList schemas ++ (rest.map fun name => (name, some kind)).toList) entry.1 entry.2 ∧
          (inOrderList targets = true → inOrder entry.2 = true) := by
    cases matched with
    | nilNoRest => intro _ inside; cases inside
    | nilRest =>
        intro entry inside
        rw [List.mem_singleton.mp inside]
        exact ⟨.inr ⟨kind, targets, by simp [metavariablesList], rfl⟩, id⟩
    | cons index inBounds headMatched tailMatched merged =>
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        intro entry inside
        rcases mem_of_mergeBindings merged inside with fromHead | fromTail
        · obtain ⟨keyed, ordered⟩ := matchRel_entries headMatched schemasSilent.1 entry fromHead
          exact ⟨keyed.mono fun _ member => by simp [metavariablesList, member], fun targetsInOrder =>
            ordered ((inOrderList_iff _).mp targetsInOrder _ (List.getElem_mem inBounds))⟩
        · obtain ⟨keyed, ordered⟩ := matchBag_entries tailMatched schemasSilent.2 entry fromTail
          refine ⟨keyed.mono fun x member => ?_, fun targetsInOrder => ordered ((inOrderList_iff _).mpr
            fun p member => (inOrderList_iff _).mp targetsInOrder p (List.mem_of_mem_eraseIdx member))⟩
          simp only [metavariablesList, List.mem_append] at member ⊢
          rcases member with element | restName
          · exact .inl (.inr element)
          · exact .inr restName
  termination_by sizeOf schemas
end

mutual
  /-- **A term a silent schema matches is in order when its values are.** -/
  theorem matchRel_inOrder {schema target : Pattern} {bindings : Bindings} (matched : MatchRel schema target bindings)
      (schemaSilent : silent schema = true)
      (values : ∀ name value, bindings.find? (·.1 == name) = some (name, value) → inOrder value = true) :
      inOrder target = true := by
    cases matched with
    | @fvar name _ => exact values name _ (by simp)
    | bvar => rfl
    | apply argumentsMatched _ =>
        simp only [silent, Bool.and_eq_true] at schemaSilent
        obtain ⟨⟨notInput, notOutput⟩, argumentsSilent⟩ := schemaSilent
        simp only [inOrder, nodeInOrder, notInput, notOutput, Bool.true_and, Bool.true_or]
        exact matchArgs_inOrder argumentsMatched argumentsSilent values
    | lambda bodyMatched =>
        simp only [silent] at schemaSilent
        simp only [inOrder]
        exact matchRel_inOrder bodyMatched schemaSilent values
    | multiLambda bodyMatched =>
        simp only [silent] at schemaSilent
        simp only [inOrder]
        exact matchRel_inOrder bodyMatched schemaSilent values
    | collection _ bagMatched =>
        simp only [silent, Bool.and_eq_true] at schemaSilent
        simp only [inOrder]
        exact matchBag_inOrder bagMatched schemaSilent.2 values
    | vector => simp [silent] at schemaSilent
    | vectorRest => simp [silent] at schemaSilent
    | subst => simp [silent] at schemaSilent
  termination_by sizeOf schema

  theorem matchArgs_inOrder {schemas targets : List Pattern} {bindings : Bindings}
      (matched : MatchArgsRel schemas targets bindings) (schemasSilent : silentList schemas = true)
      (values : ∀ name value, bindings.find? (·.1 == name) = some (name, value) → inOrder value = true) :
      inOrderList targets = true := by
    cases matched with
    | nil => rfl
    | cons headMatched tailMatched merged =>
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        simp only [inOrderList, Bool.and_eq_true]
        exact ⟨matchRel_inOrder headMatched schemasSilent.1
            fun name value found => values name value (mergeBindings_subsumed_left merged found),
          matchArgs_inOrder tailMatched schemasSilent.2
            fun name value found => values name value (mergeBindings_subsumed_right merged found)⟩
  termination_by sizeOf schemas

  theorem matchBag_inOrder {schemas : List Pattern} {rest : Option String} {kind : CollType}
      {targets : List Pattern} {bindings : Bindings} (matched : MatchBagRel schemas rest kind targets bindings)
      (schemasSilent : silentList schemas = true)
      (values : ∀ name value, bindings.find? (·.1 == name) = some (name, value) → inOrder value = true) :
      inOrderList targets = true := by
    cases matched with
    | nilNoRest => rfl
    | @nilRest name _ _ => exact values name (.collection kind targets none) (by simp)
    | cons index inBounds headMatched tailMatched merged =>
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        have head := matchRel_inOrder headMatched schemasSilent.1
          fun name value found => values name value (mergeBindings_subsumed_left merged found)
        have tail := matchBag_inOrder tailMatched schemasSilent.2
          fun name value found => values name value (mergeBindings_subsumed_right merged found)
        rw [← inOrderList_perm (List.getElem_cons_eraseIdx_perm inBounds)]
        simp only [inOrderList, head, tail, Bool.and_self]
  termination_by sizeOf schemas
end

/-- **A rest splices values in order** when every value is in order. -/
theorem restSplice_inOrder (lhs : Pattern) {bindings : Bindings} (depth : ℕ) (kind : CollType)
    (values : ∀ entry ∈ bindings, inOrder entry.2 = true) :
    ∀ rest : Option String, inOrderList (restSplice lhs bindings depth kind rest).1 = true
  | none => rfl
  | some _ => by
      simp only [restSplice]
      split
      · next _ boundKind boundElements found =>
          have boundInOrder : inOrderList boundElements = true := values _ (List.mem_of_find?_eq_some found)
          split
          · split
            · simpa only [inOrderList_lift] using boundInOrder
            · exact boundInOrder
          · rfl
      · rfl

/-- **A rest bound to a collection of its kind splices its elements**, lifted, so they are in order exactly when the
elements are. -/
theorem restSplice_collection {lhs : Pattern} {bindings : Bindings} {depth : ℕ} {kind : CollType} {name : String}
    {elements : List Pattern} (found : bindings.find? (·.1 == name) = some (name, .collection kind elements none)) :
    inOrderList (restSplice lhs bindings depth kind (some name)).1 = inOrderList elements := by
  simp only [restSplice, found]
  split
  · split
    · simp only [inOrderList_lift]
    · rfl
  · next different => exact absurd (beq_self_eq_true kind) different

mutual
  /-- **The scope-correct applier puts values in order into a silent schema in order.** -/
  theorem applyScoped_inOrder (lhs : Pattern) {bindings : Bindings}
      (values : ∀ entry ∈ bindings, inOrder entry.2 = true) :
      ∀ (depth : ℕ) (schema : Pattern), silent schema = true →
        inOrder (applyBindingsScoped lhs bindings depth schema) = true
    | depth, .fvar name, _ => by
        cases found : bindings.find? (fun entry => entry.1 == name) with
        | none => simp only [applyBindingsScoped, found, inOrder]
        | some entry =>
            obtain ⟨key, value⟩ := entry
            have valueInOrder : inOrder value = true := values _ (List.mem_of_find?_eq_some found)
            cases captured : captureDepth name 0 lhs with
            | none => simpa only [applyBindingsScoped, found, captured] using valueInOrder
            | some _ => simpa only [applyBindingsScoped, found, captured, inOrder_lift] using valueInOrder
    | _, .bvar _, _ => rfl
    | depth, .apply label arguments, schemaSilent => by
        simp only [silent, Bool.and_eq_true] at schemaSilent
        obtain ⟨⟨notInput, notOutput⟩, argumentsSilent⟩ := schemaSilent
        simp only [applyBindingsScoped, inOrder, nodeInOrder, notInput, notOutput, Bool.true_and, Bool.true_or]
        exact applyScopedList_inOrder lhs values depth arguments argumentsSilent
    | depth, .lambda _ body, schemaSilent => by
        simp only [applyBindingsScoped, inOrder]
        exact applyScoped_inOrder lhs values (depth + 1) body schemaSilent
    | depth, .multiLambda arity _ body, schemaSilent => by
        simp only [applyBindingsScoped, inOrder]
        exact applyScoped_inOrder lhs values (depth + arity) body schemaSilent
    | _, .subst _ _, schemaSilent => by simp [silent] at schemaSilent
    | depth, .collection kind elements rest, schemaSilent => by
        simp only [silent, Bool.and_eq_true] at schemaSilent
        simp only [applyBindingsScoped, inOrder, inOrderList_append,
          applyScopedList_inOrder lhs values depth elements schemaSilent.2,
          restSplice_inOrder lhs depth kind values rest, Bool.and_self]

  theorem applyScopedList_inOrder (lhs : Pattern) {bindings : Bindings}
      (values : ∀ entry ∈ bindings, inOrder entry.2 = true) :
      ∀ (depth : ℕ) (schemas : List Pattern), silentList schemas = true →
        inOrderList (applyBindingsScopedList lhs bindings depth schemas) = true
    | _, [], _ => rfl
    | depth, schema :: schemas, schemasSilent => by
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        simp only [applyBindingsScopedList, inOrderList, applyScoped_inOrder lhs values depth schema schemasSilent.1,
          applyScopedList_inOrder lhs values depth schemas schemasSilent.2, Bool.and_self]
end

/-- **A metavariable held in order**: the value of an element metavariable is in order, and a rest bound to a
collection of its kind has its elements in order. -/
def Held (bindings : Bindings) (name : String) (kind : Option CollType) : Prop :=
  ∀ value, bindings.find? (·.1 == name) = some (name, value) →
    (kind = none → inOrder value = true) ∧
      ∀ collectionKind elements, kind = some collectionKind → value = .collection collectionKind elements none →
        inOrderList elements = true

mutual
  /-- **A silent schema the applier fills in order holds its metavariables in order.** -/
  theorem applyScoped_held (lhs : Pattern) (bindings : Bindings) :
      ∀ (depth : ℕ) (schema : Pattern), silent schema = true →
        inOrder (applyBindingsScoped lhs bindings depth schema) = true →
        ∀ name kind, (name, kind) ∈ metavariables schema → Held bindings name kind
    | depth, .fvar _, _, produced, name, kind, inside => by
        simp only [metavariables, List.mem_singleton, Prod.mk.injEq] at inside
        obtain ⟨rfl, rfl⟩ := inside
        intro value found
        refine ⟨fun _ => ?_, fun _ _ => nofun⟩
        cases captured : captureDepth name 0 lhs with
        | none => simpa only [applyBindingsScoped, found, captured] using produced
        | some _ => simpa only [applyBindingsScoped, found, captured, inOrder_lift] using produced
    | _, .bvar _, _, _, _, _, inside => by simp [metavariables] at inside
    | depth, .apply _ arguments, schemaSilent, produced, name, kind, inside => by
        simp only [silent, Bool.and_eq_true] at schemaSilent
        simp only [applyBindingsScoped, inOrder, Bool.and_eq_true] at produced
        exact applyScopedList_held lhs bindings depth arguments schemaSilent.2 produced.2 name kind
          (by simpa only [metavariables] using inside)
    | depth, .lambda _ body, schemaSilent, produced, name, kind, inside =>
        applyScoped_held lhs bindings (depth + 1) body schemaSilent
          (by simpa only [applyBindingsScoped, inOrder] using produced) name kind
          (by simpa only [metavariables] using inside)
    | depth, .multiLambda arity _ body, schemaSilent, produced, name, kind, inside =>
        applyScoped_held lhs bindings (depth + arity) body schemaSilent
          (by simpa only [applyBindingsScoped, inOrder] using produced) name kind
          (by simpa only [metavariables] using inside)
    | _, .subst _ _, schemaSilent, _, _, _, _ => by simp [silent] at schemaSilent
    | depth, .collection collectionKind elements rest, schemaSilent, produced, name, kind, inside => by
        simp only [silent, Bool.and_eq_true] at schemaSilent
        simp only [applyBindingsScoped, inOrder, inOrderList_append, Bool.and_eq_true] at produced
        simp only [metavariables, List.mem_append] at inside
        rcases inside with element | restName
        · exact applyScopedList_held lhs bindings depth elements schemaSilent.2 produced.1 name kind element
        · cases rest with
          | none => simp at restName
          | some restVariable =>
              simp only [Option.map_some, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at restName
              obtain ⟨rfl, rfl⟩ := restName
              intro value found
              refine ⟨nofun, fun boundKind boundElements kindIs valueIs => ?_⟩
              cases kindIs
              subst valueIs
              rw [← restSplice_collection (lhs := lhs) (depth := depth) found]
              exact produced.2

  theorem applyScopedList_held (lhs : Pattern) (bindings : Bindings) :
      ∀ (depth : ℕ) (schemas : List Pattern), silentList schemas = true →
        inOrderList (applyBindingsScopedList lhs bindings depth schemas) = true →
        ∀ name kind, (name, kind) ∈ metavariablesList schemas → Held bindings name kind
    | _, [], _, _, _, _, inside => by simp [metavariablesList] at inside
    | depth, schema :: schemas, schemasSilent, produced, name, kind, inside => by
        simp only [silentList, Bool.and_eq_true] at schemasSilent
        simp only [applyBindingsScopedList, inOrderList, Bool.and_eq_true] at produced
        simp only [metavariablesList, List.mem_append] at inside
        rcases inside with here | later
        · exact applyScoped_held lhs bindings depth schema schemasSilent.1 produced.1 name kind here
        · exact applyScopedList_held lhs bindings depth schemas schemasSilent.2 produced.2 name kind later
end

/-- **An orientation read by the capture convention keeps a term in order** when both its sides are silent and its
produced side holds every metavariable of its matched side: the values the matched side binds are in order exactly
when the matched term is, and the produced term holds each value, lifted. -/
theorem rule_inOrder {rule : RewriteRule} {source : Pattern} {bindings : Bindings}
    (matched : MatchRel rule.left source bindings) (leftSilent : silent rule.left = true)
    (rightSilent : silent rule.right = true)
    (covered : ∀ occurrence ∈ metavariables rule.left, occurrence ∈ metavariables rule.right) :
    inOrder source = inOrder (applyBindingsScoped rule.left bindings 0 rule.right) := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro sourceInOrder
    exact applyScoped_inOrder rule.left (fun entry inside => (matchRel_entries matched leftSilent entry inside).2
      sourceInOrder) 0 rule.right rightSilent
  · intro producedInOrder
    have held := applyScoped_held rule.left bindings 0 rule.right rightSilent producedInOrder
    refine matchRel_inOrder matched leftSilent fun name value found => ?_
    rcases (matchRel_entries matched leftSilent (name, value) (List.mem_of_find?_eq_some found)).1 with
      element | ⟨kind, elements, restName, rfl⟩
    · exact (held name none (covered _ element) value found).1 rfl
    · exact (held name (some kind) (covered _ restName) _ found).2 kind elements rfl rfl

/-! ## The equation steps of the capture convention keep processes in order -/

/-- **π's equations, read by the capture convention**: by the ordinary matcher, premise-free, with silent sides
headed by a constructor or a collection, each holding the metavariables of the other. -/
theorem capture_equations : ∀ e ∈ piCanonical.equations, readsRaw e = true ∧ e.premises = [] ∧
    silent e.left = true ∧ silent e.right = true ∧ headed e.left = true ∧ headed e.right = true ∧
    (∀ occurrence ∈ metavariables e.left, occurrence ∈ metavariables e.right) ∧
    ∀ occurrence ∈ metavariables e.right, occurrence ∈ metavariables e.left := by
  decide +kernel

/-- **A term a headed schema matches is no bound variable.** -/
theorem matchRel_not_bvar {schema target : Pattern} {bindings : Bindings} (matched : MatchRel schema target bindings)
    (schemaHeaded : headed schema = true) : isBVar target = false := by
  cases matched <;> first | rfl | simp [headed] at schemaHeaded

/-- **The applier fills a headed schema with no bound variable.** -/
theorem applyScoped_not_bvar (lhs : Pattern) (bindings : Bindings) (depth : ℕ) {schema : Pattern}
    (schemaHeaded : headed schema = true) : isBVar (applyBindingsScoped lhs bindings depth schema) = false := by
  cases schema <;> first | rfl | simp [headed] at schemaHeaded

/-- **An instance read by the capture convention keeps a term in order**, and relates no bound variables. -/
theorem instance_inOrder {bound : List TypeExpr} {type : TypeExpr} {fuel : ℕ} {redex contractum : Pattern}
    (instance' : SortedEquationInstanceAt (engineBasePremises RelationEnv.empty) piCanonical bound type fuel redex
      contractum) :
    inOrder redex = inOrder contractum ∧ isBVar redex = false ∧ isBVar contractum = false := by
  cases instance' with
  | oriented member _raw _object matched premises _typed _sortedBindings _spliced applied =>
      rename_i equation orientation _scope initial final
      obtain ⟨-, premiseFree, leftSilent, rightSilent, leftHeaded, rightHeaded, forward, backward⟩ :=
        capture_equations equation member
      rw [premiseFree] at premises
      cases premises
      have matchedRel := matchPattern_sound matched
      subst applied
      rw [applyBindingsForRule_eq_syntactic]
      cases orientation with
      | forward =>
          exact ⟨rule_inOrder matchedRel leftSilent rightSilent forward, matchRel_not_bvar matchedRel leftHeaded,
            applyScoped_not_bvar _ _ _ rightHeaded⟩
      | reverse =>
          exact ⟨rule_inOrder matchedRel rightSilent leftSilent backward, matchRel_not_bvar matchedRel rightHeaded,
            applyScoped_not_bvar _ _ _ leftHeaded⟩
  | declared member notRaw => exact absurd (capture_equations _ member).1 (by simp [notRaw])

/-- **π's grammar**: its nullary constructors are no input, and its collection algebra is not of the names. -/
theorem capture_grammar : (∀ rule ∈ piCanonical.terms, rule.params = [] → rule.label ≠ "PiInp") ∧
    ∀ rule ∈ piCanonical.terms, rule.algebra?.isSome = true → rule.category ≠ "Name" := by
  decide +kernel

/-- A term of a sort other than `Name`, in a context of names, is no bound variable. -/
theorem not_bvar_of_typed {bound : List TypeExpr} {element : Pattern} {category : String}
    (names : ∀ binder ∈ bound, binder = .base "Name") (other : category ≠ "Name")
    (typed : HasType piCanonical FreeTypeContext.empty bound element (.base category)) : isBVar element = false := by
  cases element with
  | bvar index =>
      cases typed with
      | bvar lookup =>
          have named := names _ (List.mem_of_getElem? lookup)
          simp only [TypeExpr.base.injEq] at named
          exact absurd named other
  | _ => rfl

/-- The unit of π's collection algebra is a node in order. -/
theorem unit_inOrder {rule : GrammarRule} {kind : CollType} {algebra : CollectionAlgebra} {unit : String}
    (algebraRule : AlgebraRule piCanonical rule kind algebra) (declared : algebra.unit = some unit) :
    nodeInOrder unit [] = true := by
  obtain ⟨unitRule, member, labelIs, -, parameters⟩ := algebraRule.unitAuthored unit declared
  have notInput := capture_grammar.1 unitRule member parameters
  rw [labelIs] at notInput
  simp [nodeInOrder, notInput, pairInOrder]

/-- **A law of parallel composition keeps a term in order**, and relates no bound variables in a context of names. -/
theorem derived_inOrder {holeBound : List TypeExpr} {holeType : TypeExpr} {redex contractum : Pattern}
    (names : ∀ binder ∈ holeBound, binder = .base "Name")
    (derived : SortedDerivedInstance piCanonical holeBound holeType redex contractum) :
    inOrder redex = inOrder contractum ∧ isBVar redex = false ∧ isBVar contractum = false := by
  cases derived with
  | bagPerm _ _ permutation => exact ⟨by simp only [inOrder]; exact inOrderList_perm permutation, rfl, rfl⟩
  | setPerm _ _ permutation => exact ⟨by simp only [inOrder]; exact inOrderList_perm permutation, rfl, rfl⟩
  | setDedup _ _ => exact ⟨by simp only [inOrder, inOrderList, ← Bool.and_assoc, Bool.and_self], rfl, rfl⟩
  | flatten _ _ _ _ => exact ⟨by simp only [inOrder, inOrderList_append, inOrderList, Bool.and_assoc], rfl, rfl⟩
  | singleton algebraRule _ _ typed =>
      exact ⟨by simp only [inOrder, inOrderList, Bool.and_true], rfl,
        not_bvar_of_typed names (capture_grammar.2 _ algebraRule.authored (by simp [algebraRule.declared])) typed⟩
  | unitElim algebraRule declared _ _ =>
      exact ⟨by simp only [inOrder, inOrderList_append, inOrderList, unit_inOrder algebraRule declared,
        Bool.and_true, Bool.true_and], rfl, rfl⟩
  | emptyUnit algebraRule declared _ =>
      exact ⟨by simp only [inOrder, inOrderList, Bool.and_true, unit_inOrder algebraRule declared], rfl, rfl⟩

/-- **A generator of the capture convention keeps a term in order**, in a context of names. -/
theorem generator_inOrder {holeBound : List TypeExpr} {holeType : TypeExpr} {redex contractum : Pattern}
    (names : ∀ binder ∈ holeBound, binder = .base "Name")
    (generator : SortedEquationGenerator (engineBasePremises RelationEnv.empty) piCanonical holeBound holeType redex
      contractum) :
    inOrder redex = inOrder contractum ∧ isBVar redex = false ∧ isBVar contractum = false := by
  rcases generator with ⟨_, instance'⟩ | derived
  · exact instance_inOrder instance'
  · exact derived_inOrder names derived

/-- The binders of the processes and of π's grammar are names. -/
theorem capture_binders :
    ∀ binder ∈ binderTypes procSort ++ grammarBinderTypes piCanonical, binder = .base "Name" := by
  decide +kernel

/-- **Every equation step of the capture convention keeps a process in order**: the place of the step is under
binders of names, and the generator there keeps the order of its redex and is no bound variable. -/
theorem equationStep_inOrder {source target : Pattern}
    (step : SortedEquationContextStep (engineBasePremises RelationEnv.empty) piCanonical [] procSort source target)
    (object : isObjectPattern source = true) : inOrder source = inOrder target := by
  cases step with
  | inContext context selected _ generator =>
      obtain ⟨binders, rfl, declared⟩ := binderPrefix_declared selected object
      obtain ⟨same, redexFree, contractumFree⟩ := generator_inOrder (fun binder inside =>
        capture_binders binder (declared binder (by simpa using inside))) generator
      exact fill_inOrder same redexFree contractumFree context

/-- **The equations of the capture convention keep processes in order.** -/
theorem equivalent_inOrder {first second : ObjectTerm piCanonical [] procSort}
    (equivalent : (objectEquations (engineBasePremises RelationEnv.empty) piCanonical [] procSort).r first second) :
    inOrder first.1 = inOrder second.1 := by
  induction equivalent with
  | rel x _ step => exact equationStep_inOrder step x.2.2.2.1
  | refl => rfl
  | symm _ _ _ inductionHypothesis => exact inductionHypothesis.symm
  | trans _ _ _ _ _ first second => exact first.trans second

/-! ## Terms in order take no step -/

/-- π's rules: `Comm`, premise-free, and the congruences `ParCong` and `ResCong`, which step a component or the body
of a restriction. -/
theorem capture_rules : ∀ rule ∈ piCanonical.rewrites,
    rule.left = .collection .hashBag [.apply "PiInp" [.fvar "x", .lambda none (.fvar "body")],
        .apply "PiOut" [.fvar "x", .fvar "z"]] (some "rest") ∨
      ((rule.left = .collection .hashBag [.fvar "S"] (some "rest") ∨
          rule.left = .apply "PiNu" [.lambda none (.fvar "S")]) ∧
        rule.premises = [.congruence (.fvar "S") (.fvar "T")]) := by
  decide +kernel

/-- A term a constructor schema matches is built by the constructor. -/
theorem matchRel_apply {label : String} {schemas : List Pattern} {target : Pattern} {bindings : Bindings}
    (matched : MatchRel (.apply label schemas) target bindings) : ∃ arguments, target = .apply label arguments := by
  cases matched with
  | apply _ _ => exact ⟨_, rfl⟩

/-- The head schema of a matched bag matches one of its elements, with captures the bag's bindings keep. -/
theorem matchBag_head {schema : Pattern} {schemas : List Pattern} {rest : Option String} {kind : CollType}
    {targets : List Pattern} {bindings : Bindings}
    (matched : MatchBagRel (schema :: schemas) rest kind targets bindings) :
    ∃ target ∈ targets, ∃ captures, MatchRel schema target captures ∧
      ∀ name value, captures.find? (·.1 == name) = some (name, value) →
        bindings.find? (·.1 == name) = some (name, value) := by
  cases matched with
  | cons index inBounds headMatched _ merged =>
      exact ⟨_, List.getElem_mem inBounds, _, headMatched, fun _ _ found => mergeBindings_subsumed_left merged found⟩

/-- **A term in order takes no sorted step**: `Comm` asks an input, and the congruences ask a step of a component or
of the body of a restriction, which is in order too. -/
theorem inOrder_no_sortedStepAt : ∀ (fuel : ℕ) {bound : List TypeExpr} {type : TypeExpr} {source target : Pattern},
    inOrder source = true →
      ¬ SortedStepAt (engineBasePremises RelationEnv.empty) piCanonical FreeTypeContext.empty fuel bound type source
        target := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ step; cases step
  | succ fuel inductionHypothesis =>
      intro bound type source target sourceInOrder step
      cases step with
      | rule member matched premises _typed _sortedBindings _spliced _applied =>
          rename_i rule _scope initial _final
          rw [matchPatternForRule_eq_syntactic] at matched
          have matchedRel := matchPattern_sound matched
          rcases capture_rules rule member with communication | ⟨shapes, premisesIs⟩
          · rw [communication] at matchedRel
            cases matchedRel with
            | collection _ bag =>
                obtain ⟨receive, inside, _, receiveMatched, -⟩ := matchBag_head bag
                obtain ⟨arguments, rfl⟩ := matchRel_apply receiveMatched
                simp only [inOrder] at sourceInOrder
                have receiveInOrder := (inOrderList_iff _).mp sourceInOrder _ inside
                simp [inOrder, nodeInOrder] at receiveInOrder
          · obtain ⟨component, componentInOrder, componentIs⟩ : ∃ component, inOrder component = true ∧
                applyBindings initial (.fvar "S") = component := by
              rcases shapes with bagShape | restrictionShape
              · rw [bagShape] at matchedRel
                cases matchedRel with
                | collection _ bag =>
                    obtain ⟨component, inside, _, componentMatched, kept⟩ := matchBag_head bag
                    have found : initial.find? (·.1 == "S") = some ("S", component) := by
                      cases componentMatched
                      exact kept _ _ (by simp)
                    simp only [inOrder] at sourceInOrder
                    exact ⟨component, (inOrderList_iff _).mp sourceInOrder _ inside, by
                      simp [applyBindings, found]⟩
              · rw [restrictionShape] at matchedRel
                cases matchedRel with
                | apply argumentsMatched _ =>
                    cases argumentsMatched with
                    | cons bodyMatched tailMatched merged =>
                        cases tailMatched
                        cases bodyMatched with
                        | lambda innerMatched =>
                            cases innerMatched
                            simp only [mergeBindings, List.foldlM_nil, Option.pure_def, Option.some.injEq] at merged
                            subst merged
                            simp only [inOrder, inOrderList, Bool.and_true, Bool.and_eq_true] at sourceInOrder
                            exact ⟨_, sourceInOrder.2, by simp [applyBindings]⟩
            rw [premisesIs] at premises
            cases premises with
            | cons first _ =>
                cases first with
                | congruence inner _ _ =>
                    rw [componentIs] at inner
                    exact inductionHypothesis componentInOrder inner

/-! ## Negative: the capture convention never exchanges the restricted names -/

/-- **Negative: the capture convention never exchanges the restricted names.** The compiled run of π's canonical
presentation from the row of `ν x. ν y. y<x>` reaches exactly the rows of the processes equal to it modulo the
equations: every term equal to it is in order, so none takes a sorted step, and the sorted GSLT takes no rewrite from
it. It never reaches the row of `ν x. ν y. x<y>`, whose output is not in order, while the declared run moves there in
one move (`declared_exchanges`). -/
theorem capture_never_exchanges : ∃ program, clausesOf piCanonical [] = .ok program ∧
    (∀ t : ObjectTerm piCanonical [] procSort,
      Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piCanonical) program moves)
          (placeRow [] procSort exchangeSource) (placeRow [] procSort t.1) ↔
        (objectEquations (engineBasePremises RelationEnv.empty) piCanonical [] procSort).r sourceObject t) ∧
    ¬ Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piCanonical) program moves)
      (placeRow [] procSort exchangeSource) (placeRow [] procSort exchangedSource) := by
  have sourceInOrder : inOrder exchangeSource = true := by decide +kernel
  have noRewrite : ∀ u,
      ¬ (objectGSLT (engineBasePremises RelationEnv.empty) piCanonical [] procSort).Step sourceObject u := by
    rintro u ⟨redex, _, equivalent, ⟨fuel, sorted⟩, _⟩
    have redexInOrder : inOrder redex.1 = true := by
      rw [← equivalent_inOrder equivalent]
      exact sourceInOrder
    exact inOrder_no_sortedStepAt fuel redexInOrder sorted
  have stays : ∀ u,
      Relation.ReflTransGen (objectGSLT (engineBasePremises RelationEnv.empty) piCanonical [] procSort).Step
        sourceObject u → u = sourceObject := by
    intro u path
    induction path with
    | refl => rfl
    | tail _ rewritten inductionHypothesis =>
        subst inductionHypothesis
        exact absurd rewritten (noRewrite _)
  obtain ⟨program, computed⟩ := piCanonical_compiles
  have reaches : ∀ t : ObjectTerm piCanonical [] procSort,
      Relation.ReflTransGen (Moves (premiseRelations RelationEnv.empty piCanonical) program moves)
          (placeRow [] procSort exchangeSource) (placeRow [] procSort t.1) ↔
        (objectEquations (engineBasePremises RelationEnv.empty) piCanonical [] procSort).r sourceObject t := by
    intro t
    refine (compiledReach_iff (signatures := []) piCanonical_valid piCanonical_choice piCanonical_aligned
      (empty_rows _ _) (empty_builtinRows _ _) (EquationRules.Controls.empty_dataRows _) piCanonical_typesRedexesOn
      (onObjects_of_readPlainly piCanonical_readPlainly) (suppliesChoices_of_readPlainly piCanonical_readPlainly [])
      computed nil_mem_collectionFreeContexts_empty (Set.mem_singleton _) piCanonical_bindersClosed
      (s := sourceObject) (t := t)).trans
      ⟨fun ⟨u, path, equivalent⟩ => ?_, fun equivalent => ⟨sourceObject, .refl, equivalent⟩⟩
    obtain rfl := stays u path
    exact equivalent
  refine ⟨program, computed, reaches, fun reached => ?_⟩
  have kept := equivalent_inOrder ((reaches exchangedObject).mp reached)
  revert kept
  decide +kernel

/-- **Negative: no compiled move of the capture convention exchanges the restricted names**, from the row of
`ν x. ν y. y<x>` to the row of `ν x. ν y. x<y>`. -/
theorem capture_no_exchange_move : ∃ program, clausesOf piCanonical [] = .ok program ∧
    ¬ Moves (premiseRelations RelationEnv.empty piCanonical) program moves (placeRow [] procSort exchangeSource)
      (placeRow [] procSort exchangedSource) := by
  obtain ⟨program, computed, -, never⟩ := capture_never_exchanges
  exact ⟨program, computed, fun moved => never (.single moved)⟩

end Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls

#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.piCore_canonical
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.piDeclaredCanonical_declarations
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.piDeclaredCanonical_compiles
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.pi_compiledGSLT
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.pi_compile
#print axioms Mettapedia.GSLT.Compilation.Uniform.TypedEquationsPiCalculus.pi_transformStep
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.exchange_instance
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.swapped_sortedStep
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.exchange_communicates
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.capture_instances_identity
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.declared_instance_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.declared_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.inOrder_lift
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.rule_inOrder
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.equationStep_inOrder
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.inOrder_no_sortedStepAt
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.capture_never_exchanges
#print axioms Mettapedia.GSLT.Compilation.Uniform.DeclaredExchangeControls.capture_no_exchange_move
