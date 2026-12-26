module

public import Mettapedia.Languages.MeTTa.HE.HOLContract.DependentChecker
public import Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation

/-!
# Dependently typed HE MeTTa

HE types an application by matching its arguments' types against the head's arrow type and
instantiating the result type. `DependentTyped` reads that as λΠ's application rule for
declared telescopes, on closed terms and without conversion. `Typed` is the typing relation that
HE's `get-type`, automatic type checking and the interpreter's checks share, as HE's
specification states it under "Typing", for its strict fragment:

* **Declared types** (`Typed.constant`, `Typed.declared`): a constant has an instance of its
  declared type. An expression instance substitutes into the declaration's subject and type.
* **Variables** (`Typed.var`): a variable has the one type its context gives it at every
  occurrence.
* **Tuples** (`Typed.tuple`): a non-empty expression whose parts have types has the tuple of
  their types. A symbol declared with a telescope has no type of its own, so an application is
  not a tuple.
* **Applications** (`Typed.application`): a telescope position `(: $x A)` names its argument, so
  the result type mentions the argument itself: `(: Refl (-> (: $x $a) (Equal $x $x)))` gives
  `(Refl fact)` the type `(Equal fact fact)`. Variables of a declaration that no binder names,
  such as `$a` here, are implicit and are instantiated freely. Each domain uses the prefix
  of the telescope before its binder.
* **Conversion** (`Typed.conversion`): types are equal up to the program's equations. `Conv` is
  the equivalence closure of rewriting by equation instances, at the root or below it.
* **Equations** (`EquationChecked`): an equation is checked when its body has its pattern's type,
  with the pattern's variables and its head's type variables held fixed: the body must work for
  every value of them, as the declaration promises.
* **Let** (`let_pattern_as_application`): a let is the application of a fresh function whose
  equation has the let's pattern as its argument. A variable let exposes the value in its
  result type. Destructuring lets report field-dependent result indices as unknown.

## Results
* `Typed.of_dependentTyped`: the dependent route embeds for well-scoped telescopes.
* `Typed.subst`: a typing in a context survives substituting typed terms for its variables.
* `Conv.subst_pointwise`: substituting convertible terms gives convertible types. This lets an
  argument step under a result type that mentions it.
* `subject_reduction`: a rewrite step preserves every type when root steps do.
* `rootPreserving_of_checked`: a checked equation whose pattern typing is principal preserves
  types at the root. `flat_pattern_principal` proves this property for flat patterns with
  determined telescopes. Arbitrary expression rows require coherence under interior steps.
* `Conv.joinable_of_confluent`, `Conv.eq_of_normal`: coherence. For a confluent program,
  convertible types share a reduct, so distinct normal types such as `(Equal 1 1)` and
  `(Equal 1 2)` never convert; HE converts a type by its unique normal form.
* `let_as_application`: the let rule is the application and equation rules of the lifted
  function, whose equation is the let's step.
* Golden derivations of the probe programs: `refl_fact`, `h_Z` by conversion, `drop_checked`,
  `needA_tuple` and `swap_checked`; and the refutations `dep_Z_not_checked`,
  `poly_Z_not_checked` and `swap_same_not_checked`.

The soundness claims concern this strict fragment: HE's `%Undefined%` and `Atom` are gradual and
match anything, and its nondeterministic types are outside `Confluent`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.DependentTyping

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.HE.HOLContract
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Spec.Type.RuntimeRefinement
open Mettapedia.Languages.MeTTa.HE.Spec.Bindings.ScopeObservation (applyTypeValuation_comp)

/-! ## Substitution -/

private theorem atom_size_pos (atom : Atom) : 0 < sizeOf atom := by
  cases atom <;> simp

private theorem atom_size_lt_of_mem {atom : Atom} :
    ∀ {atoms : List Atom}, atom ∈ atoms → sizeOf atom < sizeOf atoms
  | head :: tail, hmem => by
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp
        omega
      · have hlt := atom_size_lt_of_mem htail
        simp
        omega

/-- The valuation of a telescope applied to arguments: each binder names its argument, and
every other variable of the declaration is instantiated by `implicit`. -/
def telescopeValuation (implicit : String → Atom) :
    List (String × Atom) → List Atom → String → Atom
  | (bound, _) :: binders, argument :: arguments, other =>
      if other = bound then argument else telescopeValuation implicit binders arguments other
  | _, _, other => implicit other

/-- The valuation in the domain at `index`, before introducing its binder. -/
def domainValuation (implicit : String → Atom) (binders : List (String × Atom))
    (arguments : List Atom) (index : Nat) : String → Atom :=
  telescopeValuation implicit (binders.take index) (arguments.take index)

/-- Later arguments cannot affect an earlier domain of a scoped telescope. -/
def TelescopeScoped (binders : List (String × Atom)) : Prop :=
  ∀ (implicit : String → Atom) (arguments : List Atom) (index : Nat)
    (inBinders : index < binders.length),
    applyTypeValuation (telescopeValuation implicit binders arguments) binders[index].2 =
      applyTypeValuation (domainValuation implicit binders arguments index) binders[index].2

theorem forward_reference_not_scoped :
    ¬ TelescopeScoped [("x", .var "later"), ("later", .symbol "Nat")] := by
  intro wellScoped
  have disagrees := wellScoped (fun name => .var name) [.symbol "arg", .symbol "Z"] 0 (by decide)
  simp [domainValuation, telescopeValuation, applyTypeValuation] at disagrees

/-- With implicit variables left as they are, the telescope valuation is the dependent route's. -/
theorem telescopeValuation_var :
    ∀ (binders : List (String × Atom)) (arguments : List Atom),
      telescopeValuation (fun name => .var name) binders arguments =
        argumentValuation binders arguments
  | (bound, _) :: binders, argument :: arguments => by
      funext other
      simp only [telescopeValuation, argumentValuation]
      rw [telescopeValuation_var binders arguments]
  | [], _ => by funext other; simp [telescopeValuation, argumentValuation]
  | _ :: _, [] => by funext other; simp [telescopeValuation, argumentValuation]

/-- Substituting into a telescope's instance instantiates it at the substituted arguments. -/
theorem applyTypeValuation_telescopeValuation (valuation implicit : String → Atom) :
    ∀ (binders : List (String × Atom)) (arguments : List Atom) (name : String),
      applyTypeValuation valuation (telescopeValuation implicit binders arguments name) =
        telescopeValuation (fun other => applyTypeValuation valuation (implicit other)) binders
          (arguments.map (applyTypeValuation valuation)) name
  | (bound, _) :: binders, argument :: arguments, name => by
      simp only [telescopeValuation, List.map_cons]
      split
      · rfl
      · exact applyTypeValuation_telescopeValuation valuation implicit binders arguments name
  | [], _, name => by simp [telescopeValuation]
  | _ :: _, [], name => by simp [telescopeValuation]

/-! ## Conversion -/

/-- An equation `(= lhs rhs)` of the program. -/
abbrev Equation := Atom × Atom

/-- A root rewrite: an instance of an equation of the program. -/
def RootStep (equations : List Equation) (term result : Atom) : Prop :=
  ∃ equation ∈ equations, ∃ valuation : String → Atom,
    term = applyTypeValuation valuation equation.1 ∧
      result = applyTypeValuation valuation equation.2

/-- One rewrite step, at the root or at one position below it. -/
inductive Step (equations : List Equation) : Atom → Atom → Prop where
  | root {term result : Atom} : RootStep equations term result → Step equations term result
  | inside {items : List Atom} {index : Nat} {result : Atom} (inItems : index < items.length) :
      Step equations items[index] result →
        Step equations (.expression items) (.expression (items.set index result))

/-- **Conversion**: equality of types up to the program's equations. -/
inductive Conv (equations : List Equation) : Atom → Atom → Prop where
  | step {left right : Atom} : Step equations left right → Conv equations left right
  | refl (atom : Atom) : Conv equations atom atom
  | symm {left right : Atom} : Conv equations left right → Conv equations right left
  | trans {left middle right : Atom} :
      Conv equations left middle → Conv equations middle right → Conv equations left right

/-! ## Typing -/

/-- Symbol declarations and expression rows of the strict typing fragment. -/
structure Declarations where
  symbol : String → Option DependentDeclaration
  rows : List (List Atom × Atom) := []

instance : Coe (String → Option DependentDeclaration) Declarations where
  coe symbol := ⟨symbol, []⟩

instance : CoeFun Declarations (fun _ => String → Option DependentDeclaration) where
  coe := Declarations.symbol

@[simp] theorem Declarations.coe_lookup (lookup : String → Option DependentDeclaration) (name : String) :
    (lookup : Declarations) name = lookup name := rfl

/-- An expression's declared type comes from instantiating a row. Only the
row's variables are instantiated. -/
def ExpressionDeclared (declarations : Declarations) (items : List Atom) (type : Atom) : Prop :=
  ∃ row ∈ declarations.rows, ∃ valuation : String → Atom,
    items = row.1.map (applyTypeValuation valuation) ∧ type = applyTypeValuation valuation row.2

theorem ExpressionDeclared.not_of_empty {declarations : Declarations} {items : List Atom} {type : Atom}
    (emptyRows : declarations.rows = []) : ¬ ExpressionDeclared declarations items type := by
  rintro ⟨_, member, _⟩
  simp [emptyRows] at member

theorem ExpressionDeclared.subst {declarations : Declarations} {items : List Atom} {type : Atom}
    (isDeclared : ExpressionDeclared declarations items type) (valuation : String → Atom) :
    ExpressionDeclared declarations (items.map (applyTypeValuation valuation))
      (applyTypeValuation valuation type) := by
  rcases isDeclared with ⟨row, member, instanceValuation, rfl, rfl⟩
  refine ⟨row, member, fun name => applyTypeValuation valuation (instanceValuation name), ?_, ?_⟩
  · simp [List.map_map, Function.comp_def, applyTypeValuation_comp]
  · exact applyTypeValuation_comp valuation instanceValuation row.2

variable (declarations : Declarations) (equations : List Equation)

/-- **Dependent typing of HE MeTTa**, one constructor per rule. -/
inductive Typed (context : String → Option Atom) : Atom → Atom → Prop where
  /-- Rule 3: a variable has the type its context gives it. -/
  | var {name : String} {type : Atom} :
      context name = some type → Typed context (.var name) type
  /-- A constant has an instance of its declared type. -/
  | constant {name : String} {type : Atom} (implicit : String → Atom) :
      declarations name = some (.plain type) →
        Typed context (.symbol name) (applyTypeValuation implicit type)
  | declared {items : List Atom} {type : Atom} :
      ExpressionDeclared declarations items type → Typed context (.expression items) type
  /-- Rule 1: an application has its telescope's result with the arguments substituted for the
  binders, when each argument has its binder's type under the same substitution. -/
  | application {name : String} {binders : List (String × Atom)} {result : Atom}
      {arguments : List Atom} (implicit : String → Atom) :
      declarations name = some (.telescope binders result) →
      binders.length = arguments.length →
      (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
        Typed context arguments[index]
          (applyTypeValuation (domainValuation implicit binders arguments index) binders[index].2)) →
      Typed context (.expression (.symbol name :: arguments))
        (applyTypeValuation (telescopeValuation implicit binders arguments) result)
  /-- A non-empty expression whose parts have types has the tuple of their types. One context
  types all the parts, so they agree about their variables. -/
  | tuple {items types : List Atom} :
      items ≠ [] →
      items.length = types.length →
      (∀ (index : Nat) (inItems : index < items.length) (inTypes : index < types.length),
        Typed context items[index] types[index]) →
      Typed context (.expression items) (.expression types)
  /-- Rule 2: a term has every type its type converts to. -/
  | conversion {term type type' : Atom} :
      Typed context term type → Conv equations type type' → Typed context term type'

/-- The empty context, of closed terms. -/
def closed : String → Option Atom := fun _ => none

/-! ## Conservativity -/

/-- **Conservativity.** Every typing of the dependent route, λΠ's application rule without
conversion or variables, is a typing of closed terms here. -/
theorem Typed.of_dependentTyped {term type : Atom}
    (wellScoped : ∀ name binders result, declarations name = some (.telescope binders result) →
      TelescopeScoped binders)
    (typed : DependentTyped declarations.symbol term type) :
    Typed declarations equations closed term type := by
  induction typed with
  | constant lookup =>
      have := Typed.constant (declarations := declarations) (equations := equations)
        (context := closed) (fun name => .var name) lookup
      simpa using this
  | @application name binders result arguments lookup lengths _ ih =>
      have := Typed.application (declarations := declarations) (equations := equations)
        (context := closed) (fun name => .var name) lookup lengths
        (by
          intro index inBinders inArguments
          rw [← wellScoped name binders result lookup _ _ index inBinders]
          rw [telescopeValuation_var]
          exact ih index inBinders inArguments)
      rwa [telescopeValuation_var] at this

/-! ## Substitution preserves typing -/

variable {declarations equations}

/-- Substituting into a step gives a step. -/
theorem Step.subst (valuation : String → Atom) {term result : Atom}
    (step : Step equations term result) :
    Step equations (applyTypeValuation valuation term) (applyTypeValuation valuation result) := by
  induction step with
  | root root =>
      obtain ⟨equation, member, inner, rfl, rfl⟩ := root
      exact .root ⟨equation, member, fun name => applyTypeValuation valuation (inner name),
        applyTypeValuation_comp _ _ _, applyTypeValuation_comp _ _ _⟩
  | @inside items index result inItems _ ih =>
      simp only [applyTypeValuation, List.map_set]
      have inMapped : index < (items.map (applyTypeValuation valuation)).length := by simpa using inItems
      have := Step.inside (equations := equations) inMapped (by simpa using ih)
      simpa using this

/-- Substituting into a conversion gives a conversion. -/
theorem Conv.subst (valuation : String → Atom) {left right : Atom}
    (conv : Conv equations left right) :
    Conv equations (applyTypeValuation valuation left) (applyTypeValuation valuation right) := by
  induction conv with
  | step step => exact .step (step.subst valuation)
  | refl atom => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- The type of a telescope position or result, after substitution, is its type at the
substituted arguments. -/
theorem applyTypeValuation_telescope_instance (valuation implicit : String → Atom)
    (binders : List (String × Atom)) (arguments : List Atom) (type : Atom) :
    applyTypeValuation valuation
        (applyTypeValuation (telescopeValuation implicit binders arguments) type) =
      applyTypeValuation
        (telescopeValuation (fun other => applyTypeValuation valuation (implicit other)) binders
          (arguments.map (applyTypeValuation valuation))) type := by
  rw [applyTypeValuation_comp]
  congr 1
  funext name
  exact applyTypeValuation_telescopeValuation valuation implicit binders arguments name

/-- **Substitution.** A typing in a context survives substituting, for each variable, a term of
the variable's (substituted) type. -/
theorem Typed.subst {context context' : String → Option Atom} {term type : Atom}
    (typed : Typed declarations equations context term type) (valuation : String → Atom)
    (typedVariables : ∀ name variableType, context name = some variableType →
      Typed declarations equations context' (valuation name)
        (applyTypeValuation valuation variableType)) :
    Typed declarations equations context' (applyTypeValuation valuation term)
      (applyTypeValuation valuation type) := by
  induction typed with
  | var lookup => simpa only [applyTypeValuation] using typedVariables _ _ lookup
  | @constant name type implicit lookup =>
      have symbol : applyTypeValuation valuation (.symbol name) = .symbol name := by
        simp [applyTypeValuation]
      rw [symbol, applyTypeValuation_comp]
      exact .constant (equations := equations) (context := context')
        (fun other => applyTypeValuation valuation (implicit other)) lookup
  | declared row =>
      simpa only [applyTypeValuation] using Typed.declared (equations := equations)
        (context := context') (row.subst valuation)
  | @application name binders result arguments implicit lookup lengths _ ih =>
      rw [applyTypeValuation_telescope_instance]
      simp only [applyTypeValuation, List.map_cons]
      refine .application (fun other => applyTypeValuation valuation (implicit other)) lookup
        (by simpa using lengths) ?_
      intro index inBinders inArguments
      have inOriginal : index < arguments.length := by simpa using inArguments
      simpa [domainValuation, ← List.map_take, ← applyTypeValuation_telescope_instance] using
        ih index inBinders inOriginal
  | @tuple items types nonempty lengths _ ih =>
      simp only [applyTypeValuation]
      refine .tuple (by simpa using nonempty) (by simpa using lengths) ?_
      intro index inItems inTypes
      have inOriginal : index < items.length := by simpa using inItems
      have inOriginalTypes : index < types.length := by simpa using inTypes
      simpa using ih index inOriginal inOriginalTypes
  | conversion _ conv ih => exact .conversion ih (conv.subst valuation)

/-! ## Conversion is a congruence -/

/-- Converting one position of an expression converts the expression. -/
theorem Conv.inside {left right : Atom} (conv : Conv equations left right) :
    ∀ (items : List Atom) (index : Nat) (inItems : index < items.length),
      items[index] = left →
        Conv equations (.expression items) (.expression (items.set index right)) := by
  induction conv with
  | step step =>
      intro items index inItems at_index
      exact .step (.inside inItems (at_index ▸ step))
  | refl atom =>
      intro items index inItems at_index
      rw [← at_index, List.set_getElem_self]
      exact .refl _
  | @symm left right _ ih =>
      intro items index inItems at_index
      have inSet : index < (items.set index left).length := by simpa using inItems
      have back := ih (items.set index left) index inSet (by simp)
      rw [List.set_set] at back
      have restored : items.set index right = items := by
        rw [← at_index, List.set_getElem_self]
      rw [restored] at back
      exact .symm back
  | @trans left middle right _ _ ih₁ ih₂ =>
      intro items index inItems at_index
      have first := ih₁ items index inItems at_index
      have inSet : index < (items.set index middle).length := by simpa using inItems
      have second := ih₂ (items.set index middle) index inSet (by simp)
      rw [List.set_set] at second
      exact .trans first second

private theorem getElem_prefix (before rest : List Atom) (item : Atom)
    (inItems : before.length < (before ++ item :: rest).length) :
    (before ++ item :: rest)[before.length] = item := by
  simp

private theorem set_prefix (before rest : List Atom) (item item' : Atom) :
    (before ++ item :: rest).set before.length item' = before ++ item' :: rest := by
  induction before with
  | nil => simp
  | cons head tail ih => simp [ih]

/-- Expressions whose positions convert pointwise convert. -/
theorem Conv.expression_pointwise :
    ∀ (items items' : List Atom) (before : List Atom),
      items.length = items'.length →
      (∀ (index : Nat) (inItems : index < items.length) (inItems' : index < items'.length),
        Conv equations items[index] items'[index]) →
      Conv equations (.expression (before ++ items)) (.expression (before ++ items'))
  | [], [], before, _, _ => .refl _
  | item :: rest, item' :: rest', before, lengths, pointwise => by
      have inItems : before.length < (before ++ item :: rest).length := by simp
      have first := Conv.inside (pointwise 0 (by simp) (by simp)) (before ++ item :: rest)
        before.length inItems (getElem_prefix before rest item inItems)
      rw [set_prefix] at first
      have second := Conv.expression_pointwise rest rest' (before ++ [item'])
        (by simpa using lengths)
        (fun index inRest inRest' => by
          have shifted := pointwise (index + 1) (by simp; omega) (by simp; omega)
          simpa only [List.getElem_cons_succ] using shifted)
      simp only [List.append_assoc, List.singleton_append] at second
      exact .trans first second
  | [], _ :: _, _, lengths, _ => by simp at lengths
  | _ :: _, [], _, lengths, _ => by simp at lengths

/-- **Substituting convertible terms gives convertible types.** When each variable's two
values convert, so do the two instances of any type. -/
theorem Conv.subst_pointwise (valuation valuation' : String → Atom)
    (pointwise : ∀ name, Conv equations (valuation name) (valuation' name)) (atom : Atom) :
    Conv equations (applyTypeValuation valuation atom) (applyTypeValuation valuation' atom) := by
  suffices key : ∀ n (current : Atom), sizeOf current ≤ n →
      Conv equations (applyTypeValuation valuation current)
        (applyTypeValuation valuation' current) by
    exact key (sizeOf atom) atom le_rfl
  intro n
  induction n with
  | zero =>
      intro current hsize
      exact absurd hsize (by have := atom_size_pos current; omega)
  | succ n ih =>
      intro current hsize
      cases current with
      | symbol name => simpa [applyTypeValuation] using Conv.refl (equations := equations) _
      | var name => simpa [applyTypeValuation] using pointwise name
      | grounded value => simpa [applyTypeValuation] using Conv.refl (equations := equations) _
      | expression atoms =>
          simp only [applyTypeValuation]
          have := Conv.expression_pointwise (equations := equations)
            (atoms.map (applyTypeValuation valuation)) (atoms.map (applyTypeValuation valuation'))
            [] (by simp)
            (fun index inItems inItems' => by
              have inAtoms : index < atoms.length := by simpa using inItems
              simp only [List.getElem_map]
              apply ih
              have hlt := atom_size_lt_of_mem (List.getElem_mem inAtoms)
              have hatoms : sizeOf atoms ≤ n := by
                simp at hsize
                omega
              omega)
          simpa using this

/-! ## Subject reduction -/

/-- **Inversion.** A typed expression is an application of a symbol declared with a telescope,
whose instance converts to the type, or a tuple of typed parts, whose types convert to it. -/
theorem Typed.expression_inv {context : String → Option Atom} {items : List Atom} {type : Atom}
    (typed : Typed declarations equations context (.expression items) type) :
    (∃ (name : String) (arguments : List Atom) (binders : List (String × Atom)) (result : Atom)
      (implicit : String → Atom),
      items = .symbol name :: arguments ∧
      declarations name = some (.telescope binders result) ∧
      binders.length = arguments.length ∧
      (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
        Typed declarations equations context arguments[index]
          (applyTypeValuation (domainValuation implicit binders arguments index) binders[index].2)) ∧
      Conv equations (applyTypeValuation (telescopeValuation implicit binders arguments) result) type)
    ∨ (∃ types : List Atom, items.length = types.length ∧
      (∀ (index : Nat) (inItems : index < items.length) (inTypes : index < types.length),
        Typed declarations equations context items[index] types[index]) ∧
      Conv equations (.expression types) type)
    ∨ (∃ instanceType, ExpressionDeclared declarations items instanceType ∧
      Conv equations instanceType type) := by
  generalize hterm : Atom.expression items = term at typed
  induction typed with
  | var _ => cases hterm
  | constant _ _ => cases hterm
  | declared row =>
      cases hterm
      exact .inr (.inr ⟨_, row, .refl _⟩)
  | @application name binders result arguments implicit lookup lengths premises _ =>
      cases hterm
      exact .inl ⟨name, arguments, binders, result, implicit, rfl, lookup, lengths, premises, .refl _⟩
  | @tuple items' types _ lengths premises _ =>
      cases hterm
      exact .inr (.inl ⟨types, lengths, premises, .refl _⟩)
  | conversion _ conv ih =>
      rcases ih hterm with
        ⟨name, arguments, binders, result, implicit, shape, lookup, lengths, premises, conv'⟩ |
        ⟨types, lengths, premises, conv'⟩ | ⟨instanceType, row, conv'⟩
      · exact .inl ⟨name, arguments, binders, result, implicit, shape, lookup, lengths, premises,
          .trans conv' conv⟩
      · exact .inr (.inl ⟨types, lengths, premises, .trans conv' conv⟩)
      · exact .inr (.inr ⟨instanceType, row, .trans conv' conv⟩)

/-- Stepping one argument changes a telescope's valuation only up to conversion. -/
theorem telescopeValuation_set_conv (implicit : String → Atom) :
    ∀ (binders : List (String × Atom)) (arguments : List Atom) (index : Nat)
      (inArguments : index < arguments.length) (result : Atom),
      Conv equations arguments[index] result → ∀ name,
        Conv equations (telescopeValuation implicit binders arguments name)
          (telescopeValuation implicit binders (arguments.set index result) name)
  | (bound, _) :: binders, argument :: arguments, 0, _, result, conv, name => by
      simp only [List.set_cons_zero, telescopeValuation]
      split
      · simpa using conv
      · exact .refl _
  | (bound, _) :: binders, argument :: arguments, index + 1, inArguments, result, conv, name => by
      simp only [List.set_cons_succ, telescopeValuation]
      split
      · exact .refl _
      · exact telescopeValuation_set_conv implicit binders arguments index
          (by simpa using inArguments) result (by simpa using conv) name
  | [], arguments, index, _, result, _, name => by
      simp only [telescopeValuation]
      exact .refl _

theorem domainValuation_set_conv (implicit : String → Atom) (binders : List (String × Atom))
    (arguments : List Atom) (index : Nat) (inArguments : index < arguments.length)
    (result : Atom) (conv : Conv equations arguments[index] result) (position : Nat) (name : String) :
    Conv equations (domainValuation implicit binders arguments position name)
      (domainValuation implicit binders (arguments.set index result) position name) := by
  simp only [domainValuation, List.take_set]
  by_cases before : index < position
  · have within : index < (arguments.take position).length := by
      simp [List.length_take, inArguments, before]
    exact telescopeValuation_set_conv implicit _ _ index within result (by simpa using conv) name
  · have outside : (arguments.take position).length ≤ index := by
      simp only [List.length_take]
      omega
    rw [List.set_eq_of_length_le outside]
    exact .refl _

variable (declarations equations) in
/-- Root steps preserve every type. -/
def RootPreserving : Prop :=
  ∀ (context : String → Option Atom) (term result type : Atom),
    RootStep equations term result → Typed declarations equations context term type →
      Typed declarations equations context result type

variable (declarations equations) in
/-- No equation rewrites a symbol declared with a telescope on its own: a function is rewritten
only when it is applied. -/
def HeadsStay : Prop :=
  ∀ (name : String) (binders : List (String × Atom)) (type result : Atom),
    declarations name = some (.telescope binders type) → ¬ RootStep equations (.symbol name) result

variable (declarations equations) in
/-- A declared expression instance keeps a convertible declared type when one
of its parts steps. Arbitrary expression annotations need not have this property. -/
def ExpressionRowsStay : Prop :=
  ∀ (items : List Atom) (type : Atom) (index : Nat) (inItems : index < items.length)
    (result : Atom), ExpressionDeclared declarations items type → Step equations items[index] result →
    ∃ type', ExpressionDeclared declarations (items.set index result) type' ∧ Conv equations type' type

theorem expressionRowsStay_of_empty (emptyRows : declarations.rows = []) :
    ExpressionRowsStay declarations equations := by
  intro _ _ _ _ _ row _
  obtain ⟨_, member, _⟩ := row
  simp [emptyRows] at member

variable (declarations equations) in
/-- **Subject reduction.** When root steps preserve types, every rewrite step does. An argument
that steps under a dependent function changes the instantiated result type, and the old and the
new instance convert (`Conv.subst_pointwise`). -/
theorem subject_reduction (preserving : RootPreserving declarations equations)
    (heads : HeadsStay declarations equations) (rows : ExpressionRowsStay declarations equations)
    {context : String → Option Atom}
    {term result : Atom} (step : Step equations term result) :
    ∀ {type : Atom}, Typed declarations equations context term type →
      Typed declarations equations context result type := by
  induction step with
  | root root => exact fun typed => preserving _ _ _ _ root typed
  | @inside items index stepped inItems inner ih =>
      intro type typed
      rcases typed.expression_inv with
        ⟨name, arguments, binders, resultType, implicit, rfl, lookup, lengths, premises, conv⟩ |
        ⟨types, lengths, premises, conv⟩ | ⟨instanceType, row, conv⟩
      rotate_left
      · -- A part of a tuple steps, and keeps its type.
        refine .conversion (.tuple (List.ne_nil_of_length_pos (by simp; omega))
          (by simpa using lengths) ?_) conv
        intro position inSet inTypes
        have inOld : position < items.length := by simpa using inSet
        by_cases same : index = position
        · subst same
          simp only [List.getElem_set_self]
          exact ih (premises index inOld inTypes)
        · simp only [List.getElem_set_ne same]
          exact premises position inOld inTypes
      · obtain ⟨type', row', converted⟩ := rows items instanceType index inItems stepped row inner
        exact .conversion (.declared row') (.trans converted conv)
      cases index with
      | zero =>
          exfalso
          cases inner with
          | root root => exact heads name binders resultType stepped lookup root
      | succ index =>
          have inArguments : index < arguments.length := by simpa using inItems
          have convArgument : Conv equations arguments[index] stepped :=
            .step (by simpa using inner)
          have pointwise := telescopeValuation_set_conv (equations := equations) implicit binders
            arguments index inArguments stepped convArgument
          simp only [List.set_cons_succ]
          refine .conversion (.application implicit lookup (by simpa using lengths) ?_)
            (.trans (.symm (Conv.subst_pointwise _ _ pointwise resultType)) conv)
          intro position inBinders inSet
          have domainPointwise := domainValuation_set_conv implicit binders arguments index
            inArguments stepped convArgument position
          have inOld : position < arguments.length := by simpa using inSet
          by_cases same : index = position
          · subst same
            have old := ih (by simpa using premises index inBinders inOld)
            simp only [List.getElem_set_self]
            exact .conversion old (Conv.subst_pointwise _ _ domainPointwise _)
          · simp only [List.getElem_set_ne same]
            exact .conversion (premises position inBinders inOld)
              (Conv.subst_pointwise _ _ domainPointwise _)

/-! ## Checked equations -/

variable (declarations equations) in
/-- **Rule 3 on equations.** An equation `(= (f p₁ … pₙ) body)` is checked when, in some
context, each pattern `pᵢ` has its binder's type and the body has the result type, with the
head's telescope instantiated generically: the declaration's own variables stay variables, so the
body must work for every instance of them, and the context's variables are fixed. -/
def EquationChecked (equation : Equation) : Prop :=
  ∃ (name : String) (arguments : List Atom) (binders : List (String × Atom)) (result : Atom)
    (context : String → Option Atom),
    equation.1 = .expression (.symbol name :: arguments) ∧
    declarations name = some (.telescope binders result) ∧
    binders.length = arguments.length ∧
    (∀ (index : Nat) (inBinders : index < binders.length) (inArguments : index < arguments.length),
      Typed declarations equations context arguments[index]
        (applyTypeValuation (domainValuation (fun name => .var name) binders arguments index)
          binders[index].2)) ∧
    Typed declarations equations context equation.2
      (applyTypeValuation (telescopeValuation (fun name => .var name) binders arguments) result)

variable (declarations equations) in
/-- A pattern typing is principal when every typing of an instance of the pattern gives the
substituted variables their substituted types and converts from the substituted type. -/
def PrincipalPattern (equation : Equation) (context : String → Option Atom) (type : Atom) : Prop :=
  ∀ (valuation : String → Atom) (context' : String → Option Atom) (type' : Atom),
    Typed declarations equations context' (applyTypeValuation valuation equation.1) type' →
      (∀ name variableType, context name = some variableType →
        Typed declarations equations context' (valuation name)
          (applyTypeValuation valuation variableType)) ∧
      Conv equations (applyTypeValuation valuation type) type'

/-- **Checked equations preserve types at the root.** An equation whose body has the type of its
principally typed pattern rewrites every typed instance to a term of the same type. -/
theorem rootPreserving_of_checked
    (checked : ∀ equation ∈ equations, ∃ (context : String → Option Atom) (type : Atom),
      Typed declarations equations context equation.2 type ∧
        PrincipalPattern declarations equations equation context type) :
    RootPreserving declarations equations := by
  intro context' term result type' root typed
  obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
  obtain ⟨context, type, body, principal⟩ := checked equation member
  obtain ⟨typedVariables, conv⟩ := principal valuation context' type' typed
  exact .conversion (body.subst valuation typedVariables) conv

/-- **Evaluation preserves types.** With every equation checked against a principal pattern
typing, and no function symbol rewritten on its own, each rewrite step keeps every type. -/
theorem step_preserves_types
    (checked : ∀ equation ∈ equations, ∃ (context : String → Option Atom) (type : Atom),
      Typed declarations equations context equation.2 type ∧
        PrincipalPattern declarations equations equation context type)
    (heads : HeadsStay declarations equations) (rows : ExpressionRowsStay declarations equations)
    {context : String → Option Atom}
    {term result type : Atom} (step : Step equations term result)
    (typed : Typed declarations equations context term type) :
    Typed declarations equations context result type :=
  subject_reduction declarations equations (rootPreserving_of_checked checked) heads rows step typed

/-! ## The probe programs -/

/-- `(: Refl (-> (: $x $a) (Equal $x $x)))` and `(: fact Fact)`. -/
def reflDeclarations : String → Option DependentDeclaration
  | "fact" => some (.plain (sym "Fact"))
  | "Refl" => some (.telescope [("x", .var "a")] (app "Equal" [.var "x", .var "x"]))
  | _ => none

/-- **Rule 1.** `(Refl fact)` has the type `(Equal fact fact)`, which mentions the argument,
where a non-dependent `(-> $a (Equal $a $a))` gives `(Equal Fact Fact)`. -/
theorem refl_fact :
    Typed reflDeclarations [] closed (app "Refl" [sym "fact"]) (app "Equal" [sym "fact", sym "fact"]) := by
  have typed := Typed.application (declarations := reflDeclarations) (equations := [])
    (context := closed) (name := "Refl") (binders := [("x", .var "a")])
    (result := app "Equal" [.var "x", .var "x"]) (arguments := [sym "fact"])
    (fun _ => sym "Fact") rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      have constant := Typed.constant (declarations := reflDeclarations) (equations := [])
        (context := closed) (name := "fact") (type := sym "Fact") (fun _ => sym "Fact") rfl
      simpa [sym, applyTypeValuation, domainValuation, telescopeValuation] using constant)
  simpa [app, sym, applyTypeValuation, telescopeValuation] using typed

/-- `(: Nat Type) (: Z Nat) (: h (-> (F True) Nat))` with `(= (F True) Nat)`. -/
def conversionDeclarations : String → Option DependentDeclaration
  | "Z" => some (.plain (sym "Nat"))
  | "h" => some (.telescope [("x", app "F" [sym "True"])] (sym "Nat"))
  | _ => none

/-- The program's one equation, `(= (F True) Nat)`. -/
def conversionEquations : List Equation := [(app "F" [sym "True"], sym "Nat")]

/-- **Rule 2.** `(h Z)` has the type `Nat`: `Z : Nat` is accepted for `(F True)` by
conversion. -/
theorem h_Z :
    Typed conversionDeclarations conversionEquations closed (app "h" [sym "Z"]) (sym "Nat") := by
  have computes : Conv conversionEquations (sym "Nat") (app "F" [sym "True"]) :=
    .symm (.step (.root ⟨(app "F" [sym "True"], sym "Nat"), by simp [conversionEquations],
      fun _ => sym "Nat", by simp [app, sym, applyTypeValuation],
      by simp [sym, applyTypeValuation]⟩))
  have typed := Typed.application (declarations := conversionDeclarations)
    (equations := conversionEquations) (context := closed) (name := "h")
    (binders := [("x", app "F" [sym "True"])]) (result := sym "Nat") (arguments := [sym "Z"])
    (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      have constant := Typed.constant (declarations := conversionDeclarations)
        (equations := conversionEquations) (context := closed) (name := "Z") (type := sym "Nat")
        (fun name => .var name) rfl
      have converted := Typed.conversion (by simpa [sym, applyTypeValuation] using constant) computes
      simpa [app, sym, applyTypeValuation, telescopeValuation] using converted)
  simpa [app, sym, applyTypeValuation, telescopeValuation] using typed

/-- `Cons : (-> (: $h $t) (: $tl (Vec $t $n)) (Vec $t (S $n)))` and
`drop : (-> (: $v (Vec $t (S $n))) (Vec $t $n))`. -/
def vectorDeclarations : String → Option DependentDeclaration
  | "Cons" => some (.telescope [("h", .var "t"), ("tl", app "Vec" [.var "t", .var "n"])]
      (app "Vec" [.var "t", app "S" [.var "n"]]))
  | "drop" => some (.telescope [("v", app "Vec" [.var "t", app "S" [.var "n"]])]
      (app "Vec" [.var "t", .var "n"]))
  | _ => none

/-- The pattern context of `(drop (Cons $h $tl))`: `$h : $t` and `$tl : (Vec $t $n)`. -/
def dropContext : String → Option Atom
  | "h" => some (.var "t")
  | "tl" => some (app "Vec" [.var "t", .var "n"])
  | _ => none

/-- **Rule 3.** `(= (drop (Cons $h $tl)) $tl)` is checked: `Cons`'s type refines the pattern
variable `$tl` to `(Vec $t $n)`, the result type `drop` declares. -/
theorem drop_checked :
    EquationChecked vectorDeclarations [] (app "drop" [app "Cons" [.var "h", .var "tl"]], .var "tl") := by
  refine ⟨"drop", [app "Cons" [.var "h", .var "tl"]],
    [("v", app "Vec" [.var "t", app "S" [.var "n"]])], app "Vec" [.var "t", .var "n"], dropContext,
    rfl, rfl, rfl, ?_, ?_⟩
  rotate_left
  · simpa [app, applyTypeValuation, telescopeValuation] using
      Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
        (name := "tl") (type := app "Vec" [.var "t", .var "n"]) rfl
  intro index inBinders _
  simp only [List.length_cons, List.length_nil] at inBinders
  obtain rfl : index = 0 := by omega
  have cons := Typed.application (declarations := vectorDeclarations) (equations := [])
    (context := dropContext) (name := "Cons")
    (binders := [("h", .var "t"), ("tl", app "Vec" [.var "t", .var "n"])])
    (result := app "Vec" [.var "t", app "S" [.var "n"]]) (arguments := [.var "h", .var "tl"])
    (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      have : index = 0 ∨ index = 1 := by omega
      rcases this with rfl | rfl
      · simpa [app, applyTypeValuation, domainValuation, telescopeValuation] using
          Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
            (name := "h") (type := .var "t") rfl
      · simpa [app, applyTypeValuation, domainValuation, telescopeValuation] using
          Typed.var (declarations := vectorDeclarations) (equations := []) (context := dropContext)
            (name := "tl") (type := app "Vec" [.var "t", .var "n"]) rfl)
  simpa [app, applyTypeValuation, domainValuation, telescopeValuation] using cons

/-! ## Coherence -/

/-- Rewriting by no equations does nothing. -/
theorem Step.not_nil {term result : Atom} : ¬ Step [] term result := by
  intro step
  induction step with
  | root root => obtain ⟨_, member, _⟩ := root; simp at member
  | inside _ _ ih => exact ih

/-- Without equations, conversion is equality. -/
theorem Conv.eq_of_nil {left right : Atom} (conv : Conv [] left right) : left = right := by
  induction conv with
  | step step => exact absurd step Step.not_nil
  | refl atom => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Rewriting in any number of steps. -/
inductive Star (equations : List Equation) : Atom → Atom → Prop where
  | refl (atom : Atom) : Star equations atom atom
  | step {first second last : Atom} :
      Step equations first second → Star equations second last → Star equations first last

theorem Star.trans {first middle last : Atom} (head : Star equations first middle)
    (tail : Star equations middle last) : Star equations first last := by
  induction head with
  | refl => exact tail
  | step step _ ih => exact .step step (ih tail)

theorem Star.conv {first last : Atom} (star : Star equations first last) :
    Conv equations first last := by
  induction star with
  | refl atom => exact .refl atom
  | step step _ ih => exact .trans (.step step) ih

variable (equations) in
/-- The program's rewriting is confluent: two ways of rewriting a term meet again. -/
def Confluent : Prop :=
  ∀ (atom left right : Atom), Star equations atom left → Star equations atom right →
    ∃ meet, Star equations left meet ∧ Star equations right meet

/-- **Coherence.** For a confluent program, convertible types rewrite to a common type. -/
theorem Conv.joinable_of_confluent (confluent : Confluent equations) {left right : Atom}
    (conv : Conv equations left right) :
    ∃ meet, Star equations left meet ∧ Star equations right meet := by
  induction conv with
  | @step left right step => exact ⟨right, .step step (.refl _), .refl _⟩
  | refl atom => exact ⟨atom, .refl _, .refl _⟩
  | symm _ ih =>
      obtain ⟨meet, left, right⟩ := ih
      exact ⟨meet, right, left⟩
  | trans _ _ ih₁ ih₂ =>
      obtain ⟨first, leftFirst, middleFirst⟩ := ih₁
      obtain ⟨second, middleSecond, rightSecond⟩ := ih₂
      obtain ⟨meet, firstMeet, secondMeet⟩ := confluent _ _ _ middleFirst middleSecond
      exact ⟨meet, leftFirst.trans firstMeet, rightSecond.trans secondMeet⟩

variable (equations) in
/-- A type is normal when no equation rewrites it. -/
def Normal (atom : Atom) : Prop := ∀ result, ¬ Step equations atom result

theorem Star.eq_of_normal {first last : Atom} (normal : Normal equations first)
    (star : Star equations first last) : first = last := by
  cases star with
  | refl => rfl
  | step step _ => exact absurd step (normal _)

/-- For a confluent program, distinct normal types are not convertible: conversion never
identifies `(Equal 1 1)` with `(Equal 1 2)`, or `Z` with `(S Z)`. HE converts a type by its unique
normal form, which is this joinability. -/
theorem Conv.eq_of_normal (confluent : Confluent equations) {left right : Atom}
    (normalLeft : Normal equations left) (normalRight : Normal equations right)
    (conv : Conv equations left right) : left = right := by
  obtain ⟨meet, leftMeet, rightMeet⟩ := conv.joinable_of_confluent confluent
  rw [leftMeet.eq_of_normal normalLeft, rightMeet.eq_of_normal normalRight]

/-- Comparing completed normalizations decides conversion on a confluent program. -/
theorem Conv.iff_normal_forms_eq (confluent : Confluent equations) {left right leftNF rightNF : Atom}
    (leftSteps : Star equations left leftNF) (rightSteps : Star equations right rightNF)
    (leftNormal : Normal equations leftNF) (rightNormal : Normal equations rightNF) :
    Conv equations left right ↔ leftNF = rightNF := by
  constructor
  · intro conversion
    exact Conv.eq_of_normal confluent leftNormal rightNormal
      (.trans (.symm leftSteps.conv) (.trans conversion rightSteps.conv))
  · rintro rfl
    exact .trans leftSteps.conv (.symm rightSteps.conv)

/-- A typed constant has an instance of its declared type, up to conversion. -/
theorem Typed.symbol_inv {context : String → Option Atom} {name : String} {type : Atom}
    (typed : Typed declarations equations context (.symbol name) type) :
    ∃ (declared : Atom) (implicit : String → Atom),
      declarations name = some (.plain declared) ∧
        Conv equations (applyTypeValuation implicit declared) type := by
  generalize hterm : Atom.symbol name = term at typed
  induction typed with
  | var _ => cases hterm
  | constant implicit lookup =>
      cases hterm
      exact ⟨_, implicit, lookup, .refl _⟩
  | declared _ => cases hterm
  | application _ _ _ _ _ => cases hterm
  | tuple _ _ _ _ => cases hterm
  | conversion _ conv ih =>
      obtain ⟨declared, implicit, lookup, conv'⟩ := ih hterm
      exact ⟨declared, implicit, lookup, .trans conv' conv⟩

/-- A typed variable has its context's type, up to conversion. -/
theorem Typed.var_inv {context : String → Option Atom} {name : String} {type : Atom}
    (typed : Typed declarations equations context (.var name) type) :
    ∃ declared, context name = some declared ∧ Conv equations declared type := by
  generalize hterm : Atom.var name = term at typed
  induction typed with
  | var lookup =>
      cases hterm
      exact ⟨_, lookup, .refl _⟩
  | constant _ _ => cases hterm
  | declared _ => cases hterm
  | application _ _ _ _ _ => cases hterm
  | tuple _ _ _ _ => cases hterm
  | conversion _ conv ih =>
      obtain ⟨declared, lookup, conv'⟩ := ih hterm
      exact ⟨declared, lookup, .trans conv' conv⟩

/-! ## Rigid equations -/

/-- `(: Z Nat)`, `Refl : (-> (: $y $a) (Equal $y $y))`, `dep : (-> (: $x Nat) (Equal $x $x))`
and `poly : (-> (: $x $t) $t)`. -/
def rigidDeclarations : String → Option DependentDeclaration
  | "Z" => some (.plain (sym "Nat"))
  | "Refl" => some (.telescope [("y", .var "a")] (app "Equal" [.var "y", .var "y"]))
  | "dep" => some (.telescope [("x", sym "Nat")] (app "Equal" [.var "x", .var "x"]))
  | "poly" => some (.telescope [("x", .var "t")] (.var "t"))
  | _ => none

/-- **A dependent body must work for every index.** `(= (dep $n) (Refl Z))` is not checked:
the body has the type `(Equal Z Z)`, the pattern `(Equal $n $n)`, and `$n` is not `Z`. -/
theorem dep_Z_not_checked :
    ¬ EquationChecked rigidDeclarations [] (app "dep" [.var "n"], app "Refl" [sym "Z"]) := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, _, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  rcases body.expression_inv with
    ⟨name', arguments', binders', result', implicit, shape', lookup', _, _, conv⟩ |
    ⟨types, lengths, premises, _⟩ | ⟨_, declared, _⟩
  rotate_left
  · -- `Refl` has no type of its own, so `(Refl Z)` is not a tuple.
    have head := premises 0 (by simp) (by simp at lengths; omega)
    obtain ⟨declared, _, lookup', _⟩ := Typed.symbol_inv (by simpa using head)
    simp [rigidDeclarations] at lookup'
  · exact (ExpressionDeclared.not_of_empty rfl declared).elim
  simp only [sym, List.cons.injEq, Atom.symbol.injEq] at shape'
  obtain ⟨rfl, rfl⟩ := shape'
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup'
  obtain ⟨rfl, rfl⟩ := lookup'
  have := conv.eq_of_nil
  simp [app, applyTypeValuation, telescopeValuation] at this

/-- **A polymorphic body must work for every type.** `(= (poly $x) Z)` is not checked: the
declaration promises the type `$t` for every `$t`, and `Z` has the type `Nat`. -/
theorem poly_Z_not_checked :
    ¬ EquationChecked rigidDeclarations [] (app "poly" [.var "x"], sym "Z") := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, _, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [rigidDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  obtain ⟨declared, implicit, lookup', conv⟩ := body.symbol_inv
  simp only [sym, rigidDeclarations, Option.some.injEq, DependentDeclaration.plain.injEq] at lookup'
  subst lookup'
  have := conv.eq_of_nil
  simp [applyTypeValuation, telescopeValuation] at this

/-! ## Tuples -/

/-- `(: a A)`, `needA : (-> (: $z A) B)` and `swap : (-> (: $p ($a $b)) ($b $a))`. -/
def tupleDeclarations : String → Option DependentDeclaration
  | "a" => some (.plain (sym "A"))
  | "needA" => some (.telescope [("z", sym "A")] (sym "B"))
  | "swap" => some (.telescope [("p", .expression [.var "a", .var "b"])]
      (.expression [.var "b", .var "a"]))
  | _ => none

/-- `$x : A`. -/
def needAContext : String → Option Atom
  | "x" => some (sym "A")
  | _ => none

/-- **Tuples.** `((needA $x) $x)` has the type `(B A)`: both parts use `$x` at the type `A`. -/
theorem needA_tuple :
    Typed tupleDeclarations [] needAContext (.expression [app "needA" [.var "x"], .var "x"])
      (.expression [sym "B", sym "A"]) := by
  have var : Typed tupleDeclarations [] needAContext (.var "x") (sym "A") := .var rfl
  have call := Typed.application (declarations := tupleDeclarations) (equations := [])
    (context := needAContext) (name := "needA") (binders := [("z", sym "A")]) (result := sym "B")
    (arguments := [.var "x"]) (fun name => .var name) rfl rfl (by
      intro index inBinders _
      simp only [List.length_cons, List.length_nil] at inBinders
      obtain rfl : index = 0 := by omega
      simpa [sym, applyTypeValuation, telescopeValuation] using var)
  refine .tuple (by simp) rfl ?_
  intro index inItems _
  simp only [List.length_cons, List.length_nil] at inItems
  have : index = 0 ∨ index = 1 := by omega
  rcases this with rfl | rfl
  · simpa [app, sym, applyTypeValuation, telescopeValuation] using call
  · simpa using var

/-- The pattern context of `(swap ($x $y))`: `$x : $a` and `$y : $b`. -/
def swapContext : String → Option Atom
  | "x" => some (.var "a")
  | "y" => some (.var "b")
  | _ => none

/-- A pair of variables has the pair of their types. -/
theorem Typed.var_pair {context : String → Option Atom} {first second : String}
    {firstType secondType : Atom} (typedFirst : context first = some firstType)
    (typedSecond : context second = some secondType) :
    Typed declarations equations context (.expression [.var first, .var second])
      (.expression [firstType, secondType]) := by
  refine .tuple (by simp) rfl ?_
  intro index inItems _
  simp only [List.length_cons, List.length_nil] at inItems
  have : index = 0 ∨ index = 1 := by omega
  rcases this with rfl | rfl
  · simpa using Typed.var (declarations := declarations) (equations := equations) typedFirst
  · simpa using Typed.var (declarations := declarations) (equations := equations) typedSecond

/-- Without equations, a pair of variables has exactly the pair of their types. -/
theorem Typed.var_pair_inv {context : String → Option Atom} {first second : String} {type : Atom}
    (emptyRows : declarations.rows = [])
    (typed : Typed declarations [] context (.expression [.var first, .var second]) type) :
    ∃ firstType secondType, context first = some firstType ∧ context second = some secondType ∧
      type = .expression [firstType, secondType] := by
  rcases typed.expression_inv with ⟨_, _, _, _, _, shape, _⟩ | ⟨types, lengths, premises, conv⟩ |
    ⟨_, declared, _⟩
  · simp at shape
  · obtain ⟨firstType, secondType, rfl⟩ := List.length_eq_two.mp lengths.symm
    obtain ⟨first', lookupFirst, convFirst⟩ := (premises 0 (by simp) (by simp)).var_inv
    obtain ⟨second', lookupSecond, convSecond⟩ := (premises 1 (by simp) (by simp)).var_inv
    rw [convFirst.eq_of_nil] at lookupFirst
    rw [convSecond.eq_of_nil] at lookupSecond
    exact ⟨firstType, secondType, lookupFirst, lookupSecond, conv.eq_of_nil.symm⟩
  · exact (ExpressionDeclared.not_of_empty emptyRows declared).elim

/-- **Tuples in patterns.** `(= (swap ($x $y)) ($y $x))` is checked. -/
theorem swap_checked :
    EquationChecked tupleDeclarations []
      (app "swap" [.expression [.var "x", .var "y"]], .expression [.var "y", .var "x"]) := by
  refine ⟨"swap", [.expression [.var "x", .var "y"]], [("p", .expression [.var "a", .var "b"])],
    .expression [.var "b", .var "a"], swapContext, rfl, rfl, rfl, ?_, ?_⟩
  · intro index inBinders _
    simp only [List.length_cons, List.length_nil] at inBinders
    obtain rfl : index = 0 := by omega
    simpa [applyTypeValuation, domainValuation, telescopeValuation] using
      Typed.var_pair (declarations := tupleDeclarations) (equations := [])
        (context := swapContext) (first := "x") (second := "y") rfl rfl
  · simpa [applyTypeValuation, telescopeValuation] using
      Typed.var_pair (declarations := tupleDeclarations) (equations := [])
        (context := swapContext) (first := "y") (second := "x") rfl rfl

/-- **Tuples in patterns, refuting.** `(= (swap ($x $y)) ($x $y))` is not checked: the pattern
gives `$x` the type `$a`, and the body needs it at `$b`. -/
theorem swap_same_not_checked :
    ¬ EquationChecked tupleDeclarations []
      (app "swap" [.expression [.var "x", .var "y"]], .expression [.var "x", .var "y"]) := by
  rintro ⟨name, arguments, binders, result, context, shape, lookup, _, patterns, body⟩
  simp only [app, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at shape
  obtain ⟨rfl, rfl⟩ := shape
  simp only [tupleDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
  obtain ⟨rfl, rfl⟩ := lookup
  have pattern := patterns 0 (by simp) (by simp)
  simp [applyTypeValuation, domainValuation, telescopeValuation] at pattern body
  obtain ⟨x, y, lookupX, _, typeOfPattern⟩ := Typed.var_pair_inv rfl pattern
  obtain ⟨x', y', lookupX', _, typeOfBody⟩ := Typed.var_pair_inv rfl body
  simp only [Atom.expression.injEq, List.cons.injEq] at typeOfPattern typeOfBody
  obtain ⟨patternX, -⟩ := typeOfPattern
  obtain ⟨bodyX, -⟩ := typeOfBody
  subst patternX bodyX
  rw [lookupX] at lookupX'
  simp at lookupX'

/-- `(: identity (-> (: $input Nat) Nat))` and `(: Z Nat)`. -/
def identityDeclarations : String → Option DependentDeclaration
  | "identity" => some (.telescope [("input", sym "Nat")] (sym "Nat"))
  | "Z" => some (.plain (sym "Nat"))
  | _ => none

/-- **An application is not a tuple.** `(identity Z)` does not have the tuple type
`((-> Nat Nat) Nat)`: `identity` is declared with a telescope, so it has no type of its own for
a tuple to pair with `Nat`, and the application has its result type `Nat`. -/
theorem declared_function_call_has_no_tuple_type :
    ¬ Typed identityDeclarations [] closed (app "identity" [sym "Z"])
      (.expression [.expression [sym "->", sym "Nat", sym "Nat"], sym "Nat"]) := by
  intro typed
  rcases typed.expression_inv with
    ⟨name, arguments, binders, result, implicit, shape, lookup, _, _, conv⟩ |
    ⟨types, lengths, premises, _⟩ | ⟨_, row, _⟩
  · simp only [List.cons.injEq, Atom.symbol.injEq] at shape
    obtain ⟨rfl, rfl⟩ := shape
    simp only [identityDeclarations, Option.some.injEq, DependentDeclaration.telescope.injEq] at lookup
    obtain ⟨rfl, rfl⟩ := lookup
    have impossible := conv.eq_of_nil
    simp [sym, applyTypeValuation] at impossible
  · have first := premises 0 (by decide) (by simp at lengths; omega)
    obtain ⟨_, _, lookup, _⟩ := first.symbol_inv
    simp [identityDeclarations] at lookup
  · exact (ExpressionDeclared.not_of_empty rfl row).elim

/-! ## Let -/

/-- Rewriting by some equations is rewriting by more. -/
theorem Step.mono {equations' : List Equation} (subset : ∀ equation ∈ equations, equation ∈ equations')
    {term result : Atom} (step : Step equations term result) : Step equations' term result := by
  induction step with
  | root root =>
      obtain ⟨equation, member, valuation, rfl, rfl⟩ := root
      exact .root ⟨equation, subset equation member, valuation, rfl, rfl⟩
  | inside inItems _ ih => exact .inside inItems ih

theorem Conv.mono {equations' : List Equation} (subset : ∀ equation ∈ equations, equation ∈ equations')
    {left right : Atom} (conv : Conv equations left right) : Conv equations' left right := by
  induction conv with
  | step step => exact .step (step.mono subset)
  | refl atom => exact .refl atom
  | symm _ ih => exact .symm ih
  | trans _ _ ih₁ ih₂ => exact .trans ih₁ ih₂

/-- **Weakening.** A typing survives adding declarations and equations to the program. -/
theorem Typed.weaken {declarations' : Declarations}
    {equations' : List Equation}
    (agree : ∀ name declaration, declarations name = some declaration →
      declarations' name = some declaration)
    (subset : ∀ equation ∈ equations, equation ∈ equations')
    (rowSubset : ∀ row ∈ declarations.rows, row ∈ declarations'.rows)
    {context : String → Option Atom} {term type : Atom}
    (typed : Typed declarations equations context term type) :
    Typed declarations' equations' context term type := by
  induction typed with
  | var lookup => exact .var lookup
  | constant implicit lookup => exact .constant implicit (agree _ _ lookup)
  | declared row =>
      obtain ⟨row, member, valuation, rfl, rfl⟩ := row
      exact .declared ⟨row, rowSubset row member, valuation, rfl, rfl⟩
  | application implicit lookup lengths _ ih =>
      exact .application implicit (agree _ _ lookup) lengths ih
  | tuple nonempty lengths _ ih => exact .tuple nonempty lengths ih
  | conversion _ conv ih => exact .conversion ih (conv.mono subset)

/-- The valuation giving `bound` the value `value`, and every other variable itself. -/
def bindValue (bound : String) (value : Atom) (name : String) : Atom :=
  if name = bound then value else .var name

/-- The context with `bound : type` added. -/
def extend (context : String → Option Atom) (bound : String) (type : Atom) (name : String) :
    Option Atom :=
  if name = bound then some type else context name

/-- The program's declarations with `lifted : (-> (: $bound type) result)` added. -/
def liftLet (declarations : Declarations) (lifted bound : String) (type result : Atom) : Declarations :=
  { declarations with symbol := fun name =>
      if name = lifted then some (.telescope [(bound, type)] result) else declarations name }

@[simp] theorem liftLet_lookup (declarations : Declarations) (lifted bound : String)
    (type result : Atom) (name : String) :
    liftLet declarations lifted bound type result name =
      if name = lifted then some (.telescope [(bound, type)] result) else declarations name := rfl

theorem telescopeValuation_single (bound : String) (type value : Atom) :
    telescopeValuation (fun name => .var name) [(bound, type)] [value] = bindValue bound value := by
  funext name
  simp only [telescopeValuation, bindValue]

/-- A variable or destructuring let is a call to a fresh function with one
pattern equation. The input and pattern have the same type. The result scheme
is instantiated at the input, and the body's typing uses the pattern context. -/
theorem let_pattern_as_application {lifted bound : String}
    {pattern value body valueType bodyType : Atom}
    {context patternContext : String → Option Atom} (fresh : declarations lifted = none)
    (typedValue : Typed declarations equations context value valueType)
    (typedPattern : Typed declarations equations patternContext pattern valueType)
    (typedBody : Typed declarations equations patternContext body
      (applyTypeValuation (bindValue bound pattern) bodyType))
    (valuation : String → Atom) (matchesPattern : applyTypeValuation valuation pattern = value) :
    EquationChecked (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [pattern], body) :: equations) (app lifted [pattern], body) ∧
      Typed (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [pattern], body) :: equations) context (app lifted [value])
        (applyTypeValuation (bindValue bound value) bodyType) ∧
      Step ((app lifted [pattern], body) :: equations) (app lifted [value])
        (applyTypeValuation valuation body) := by
  have agree : ∀ name declaration, declarations name = some declaration →
      liftLet declarations lifted bound valueType bodyType name = some declaration := by
    intro name declaration lookup
    have : name ≠ lifted := by rintro rfl; simp [fresh] at lookup
    simp [liftLet, this, lookup]
  have subset : ∀ equation ∈ equations, equation ∈ (app lifted [pattern], body) :: equations :=
    fun _ member => List.mem_cons_of_mem _ member
  have lookup : liftLet declarations lifted bound valueType bodyType lifted =
      some (.telescope [(bound, valueType)] bodyType) := by simp [liftLet]
  refine ⟨⟨lifted, [pattern], [(bound, valueType)], bodyType, patternContext,
    rfl, lookup, rfl, ?_, ?_⟩, ?_, ?_⟩
  · intro index inBinders _
    simp only [List.length_cons, List.length_nil] at inBinders
    obtain rfl : index = 0 := by omega
    simpa [domainValuation, telescopeValuation] using
      typedPattern.weaken agree subset (fun _ member => member)
  · rw [telescopeValuation_single]
    simpa using typedBody.weaken agree subset (fun _ member => member)
  · have typed := Typed.application (declarations := liftLet declarations lifted bound valueType bodyType)
      (equations := (app lifted [pattern], body) :: equations) (context := context)
      (fun name => .var name) lookup (by rfl : [(bound, valueType)].length = [value].length) (by
        intro index inBinders _
        simp only [List.length_cons, List.length_nil] at inBinders
        obtain rfl : index = 0 := by omega
        simpa [domainValuation, telescopeValuation] using
          typedValue.weaken agree subset (fun _ member => member))
    rw [telescopeValuation_single] at typed
    simpa [app] using typed
  · exact .root ⟨(app lifted [pattern], body), by simp, valuation,
      by simp [app, applyTypeValuation, matchesPattern], rfl⟩

/-- A variable let exposes the substituted argument in its result type. -/
theorem let_as_application {lifted bound : String} {value body valueType bodyType : Atom}
    {context : String → Option Atom} (fresh : declarations lifted = none)
    (typedValue : Typed declarations equations context value valueType)
    (typedBody : Typed declarations equations (extend context bound valueType) body bodyType) :
    EquationChecked (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [.var bound], body) :: equations) (app lifted [.var bound], body) ∧
      Typed (liftLet declarations lifted bound valueType bodyType)
        ((app lifted [.var bound], body) :: equations) context (app lifted [value])
        (applyTypeValuation (bindValue bound value) bodyType) ∧
      Step ((app lifted [.var bound], body) :: equations) (app lifted [value])
        (applyTypeValuation (bindValue bound value) body) := by
  have identity : bindValue bound (.var bound) = fun name => .var name := by
    funext name
    by_cases same : name = bound <;> simp [bindValue, same]
  have pattern : Typed declarations equations (extend context bound valueType) (.var bound) valueType :=
    .var (by simp [extend])
  exact let_pattern_as_application fresh typedValue pattern (by simpa [identity] using typedBody)
    (bindValue bound value) (by simp [applyTypeValuation, bindValue])

/-- The result of a destructuring let hides the fields whose values are only
known after matching. The typing relation treats the resulting unknowns
through HE's gradual consistency rule. -/
def hidePatternVariables (names : List String) (result : Atom) : Atom :=
  applyTypeValuation (fun name => if name ∈ names then Atom.undefinedType else .var name) result

theorem destructuring_let_hides_field_values :
    hidePatternVariables ["u", "v"] (app "Equal" [.var "u", .var "u"]) =
      app "Equal" [Atom.undefinedType, Atom.undefinedType] := by
  simp [hidePatternVariables, app, applyTypeValuation]

def destructuringType : Atom := .expression [sym "A", sym "A"]
def destructuringPattern : Atom := .expression [.var "u", .var "v"]
def destructuringValue : Atom := .expression [sym "a", sym "a"]
def destructuringEquation : Equation := (app "local" [destructuringPattern], .var "u")

/-- `(let ($u $v) (a a) $u)` has type `A` and its matched body is `a`. -/
theorem destructuring_let_example :
    Typed (liftLet tupleDeclarations "local" "pair" destructuringType (sym "A"))
      [destructuringEquation] closed (app "local" [destructuringValue]) (sym "A") ∧
    Step [destructuringEquation] (app "local" [destructuringValue]) (sym "a") := by
  let patternContext := extend (extend closed "u" (sym "A")) "v" (sym "A")
  have pattern : Typed tupleDeclarations [] patternContext destructuringPattern destructuringType :=
    Typed.var_pair (by rfl) (by rfl)
  have a : Typed tupleDeclarations [] closed (sym "a") (sym "A") := by
    have a := Typed.constant (declarations := tupleDeclarations) (equations := [])
      (context := closed) (name := "a") (type := sym "A") Atom.var rfl
    simpa [sym, applyTypeValuation] using a
  have value : Typed tupleDeclarations [] closed destructuringValue destructuringType := by
    refine .tuple (by simp) rfl ?_
    intro index within _
    have : index = 0 ∨ index = 1 := by
      simp at within
      omega
    rcases this with rfl | rfl <;> exact a
  have body : Typed tupleDeclarations [] patternContext (.var "u")
      (applyTypeValuation (bindValue "pair" destructuringPattern) (sym "A")) := by
    exact .var (by simp [patternContext, extend, sym, applyTypeValuation])
  have lifted := let_pattern_as_application (lifted := "local")
    (bound := "pair") (bodyType := sym "A") (by rfl) value pattern body (fun _ => sym "a")
    (by simp [destructuringPattern, destructuringValue, applyTypeValuation])
  simpa [destructuringEquation, applyTypeValuation, sym] using lifted.2

def expressionRows : Declarations :=
  ⟨fun _ => none,
    [([sym "Box", .var "x"], app "Tagged" [.var "x"]),
     ([sym "@kind", sym "function"], sym "DocKindFunction")]⟩

/-- The row's variable is instantiated by the subject's variable. -/
theorem declared_expression_instance :
    Typed expressionRows [] closed (app "Box" [.var "user"]) (app "Tagged" [.var "user"]) := by
  exact .declared ⟨([sym "Box", .var "x"], app "Tagged" [.var "x"]),
    by simp [expressionRows], fun _ => .var "user", by simp [sym, applyTypeValuation],
    by simp [app, applyTypeValuation]⟩

theorem variables_do_not_match_documentation_row :
    ¬ ExpressionDeclared expressionRows [.var "u", .var "v"] (sym "DocKindFunction") := by
  rintro ⟨row, member, valuation, shape, _⟩
  simp [expressionRows] at member
  rcases member with rfl | rfl <;> simp [sym, applyTypeValuation] at shape

/-! ## When the pattern determines its types -/

/-- A telescope without implicit type parameters has domains and a result
determined by its arguments. Explicit value indices can still occur. -/
def TelescopeDetermined (binders : List (String × Atom)) (result : Atom) : Prop :=
  ∀ (implicit other : String → Atom) (arguments : List Atom), binders.length = arguments.length →
    (∀ (index : Nat) (within : index < binders.length),
      applyTypeValuation (domainValuation implicit binders arguments index) binders[index].2 =
        applyTypeValuation (domainValuation other binders arguments index) binders[index].2) ∧
    applyTypeValuation (telescopeValuation implicit binders arguments) result =
      applyTypeValuation (telescopeValuation other binders arguments) result

/-- Flat variable patterns have a principal typing when their telescope
determines the argument and result types. The context reads each variable's
type from its position. Expression annotations can provide additional typings
and are excluded from this corollary. -/
theorem flat_pattern_principal {name : String} {vars : List String} {body result : Atom}
    {binders : List (String × Atom)} {context : String → Option Atom}
    (emptyRows : declarations.rows = [])
    (lookup : declarations name = some (.telescope binders result))
    (arity : binders.length = vars.length)
    (determined : TelescopeDetermined binders result)
    (contextFromDomains : ∀ var type, context var = some type →
      ∃ (index : Nat) (inVars : index < vars.length),
        vars[index] = var ∧
        type = applyTypeValuation (domainValuation Atom.var binders (vars.map Atom.var) index)
          (binders[index]'(by simpa [arity] using inVars)).2) :
    PrincipalPattern declarations equations (app name (vars.map Atom.var), body) context
      (applyTypeValuation (telescopeValuation Atom.var binders (vars.map Atom.var)) result) := by
  intro valuation context' type' typed
  let arguments := (vars.map Atom.var).map (applyTypeValuation valuation)
  have applied : applyTypeValuation valuation (app name (vars.map Atom.var)) =
      .expression (.symbol name :: arguments) := by simp [app, applyTypeValuation, arguments]
  change Typed declarations equations context'
    (applyTypeValuation valuation (app name (vars.map Atom.var))) type' at typed
  rw [applied] at typed
  rcases typed.expression_inv with
    ⟨head, args, signature, range, implicit, shape, declared, lengths, premises, resultConv⟩ |
    ⟨types, lengths, premises, _⟩ | ⟨_, row, _⟩
  · simp only [List.cons.injEq, Atom.symbol.injEq] at shape
    obtain ⟨rfl, rfl⟩ := shape
    rw [lookup] at declared
    simp only [Option.some.injEq, DependentDeclaration.telescope.injEq] at declared
    obtain ⟨rfl, rfl⟩ := declared
    obtain ⟨domainInstance, resultInstance⟩ := determined implicit valuation arguments lengths
    constructor
    · intro var type typeLookup
      obtain ⟨index, inVars, atVar, rfl⟩ := contextFromDomains var type typeLookup
      have inBinders : index < binders.length := by simpa [arity] using inVars
      have inArgs : index < arguments.length := by simpa [arguments] using inVars
      have argument := premises index inBinders inArgs
      rw [domainInstance index inBinders] at argument
      have instantiated := applyTypeValuation_telescope_instance valuation Atom.var
        (binders.take index) ((vars.map Atom.var).take index) binders[index].2
      simp only [applyTypeValuation, List.map_take] at instantiated
      unfold domainValuation
      rw [instantiated]
      simpa [arguments, domainValuation, atVar, applyTypeValuation] using argument
    · rw [resultInstance] at resultConv
      rw [applyTypeValuation_telescope_instance]
      simpa [arguments, applyTypeValuation] using resultConv
  · have head := premises 0 (by simp) (by simp at lengths; omega)
    obtain ⟨_, _, constant, _⟩ := Typed.symbol_inv (by simpa using head)
    rw [lookup] at constant
    cases constant
  · exact (ExpressionDeclared.not_of_empty emptyRows row).elim

/-- The dependent equation `(= (dep $n) (Refl $n))` has a principal pattern. -/
theorem dep_pattern_principal :
    PrincipalPattern rigidDeclarations [] (app "dep" [.var "n"], app "Refl" [.var "n"])
      (extend closed "n" (sym "Nat")) (app "Equal" [.var "n", .var "n"]) := by
  have principal := flat_pattern_principal (declarations := rigidDeclarations) (equations := [])
    (name := "dep") (vars := ["n"]) (body := app "Refl" [.var "n"])
    (result := app "Equal" [.var "x", .var "x"]) (binders := [("x", sym "Nat")])
    (context := extend closed "n" (sym "Nat")) rfl rfl rfl (by
      intro implicit other arguments arity
      cases arguments with
      | nil => simp at arity
      | cons value suffix =>
        have emptySuffix : suffix = [] := by simpa using arity.symm
        subst suffix
        constructor
        · intro position within
          have : position = 0 := by simp at within; omega
          subst position
          simp [domainValuation, telescopeValuation, sym, applyTypeValuation]
        · simp [app, telescopeValuation, applyTypeValuation]) (by
      intro var type lookup
      by_cases same : var = "n"
      · subst var
        simp [extend] at lookup
        subst type
        exact ⟨0, by decide, rfl, by simp [domainValuation, telescopeValuation, sym]⟩
      · simp [extend, closed, same] at lookup)
  simpa [app, telescopeValuation, applyTypeValuation] using principal

def ambiguousResult : Declarations :=
  ⟨fun name => if name = "f" then some (.telescope [] (.var "t")) else none, []⟩

/-- A single fixed pattern type cannot cover an unconstrained polymorphic
result. The same instance of `(f)` can have either of two distinct types. -/
theorem polymorphic_result_has_no_fixed_principal_pattern (context : String → Option Atom)
    (type body : Atom) : ¬ PrincipalPattern ambiguousResult [] (app "f" [], body) context type := by
  intro principal
  have typed (chosen : Atom) : Typed ambiguousResult [] closed (app "f" []) chosen := by
    have application := Typed.application (declarations := ambiguousResult) (equations := [])
      (context := closed) (name := "f") (binders := []) (result := .var "t") (arguments := [])
      (fun _ => chosen) rfl rfl (by intro index impossible; simp at impossible)
    simpa [app, sym, applyTypeValuation, telescopeValuation] using application
  have first := (principal Atom.var closed (sym "A") (by
    simpa [app, sym, applyTypeValuation] using typed (sym "A"))).2.eq_of_nil
  have second := (principal Atom.var closed (sym "B") (by
    simpa [app, sym, applyTypeValuation] using typed (sym "B"))).2.eq_of_nil
  have contradiction := first.symm.trans second
  simp [sym] at contradiction

/-- Even a checked equation can have multiple result instances for the same
matched term. Its check does not imply a fixed principal pattern. -/
theorem checked_polymorphic_equation_has_no_fixed_principal_pattern :
    EquationChecked ambiguousResult [] (app "f" [], app "f" []) ∧
      (∀ context type, ¬ PrincipalPattern ambiguousResult [] (app "f" [], app "f" []) context type) := by
  refine ⟨?_, fun context type =>
    polymorphic_result_has_no_fixed_principal_pattern context type (app "f" [])⟩
  refine ⟨"f", [], [], .var "t", closed, rfl, rfl, rfl, ?_, ?_⟩
  · intro index impossible
    simp at impossible
  · simpa [app, telescopeValuation, applyTypeValuation] using
      Typed.application (declarations := ambiguousResult) (equations := [])
      (context := closed) (name := "f") (binders := []) (result := .var "t") (arguments := [])
      Atom.var rfl rfl (by intro index impossible; simp at impossible)

/-! ## Rigidity at an arrow binder -/

/-- Entering a binder protects its name from a substitution for free variables. -/
def underTypeBinder (hold : String → Atom) (binder name : String) : Atom :=
  if name = binder then .var name else hold name

/-- The binder step of rigidification. The domain is outside the binding and the
result is inside it. Applying this step at successive domains gives the telescope scope. -/
def holdFreeAtBinder (hold : String → Atom) (binder : String) (domain result : Atom) : Atom :=
  telescope [(binder, applyTypeValuation hold domain)]
    (applyTypeValuation (underTypeBinder hold binder) result)

/-- Open a one-domain arrow at a common rigid index. An altered binder marker is
ordinary syntax and cannot be opened. This is the arrow comparison used by the
forwarding examples below. -/
def openIndexedArrow (index : Atom) : Atom → Atom
  | .expression [.symbol "->", .expression [.symbol ":", .var binder, domain], result] =>
      .expression [.symbol "->", domain, applyTypeValuation (bindValue binder index) result]
  | other => other

theorem hold_free_opens_at_every_binder (hold : String → Atom) (binder : String)
    (domain result index : Atom) :
    openIndexedArrow index (holdFreeAtBinder hold binder domain result) =
      .expression [.symbol "->", applyTypeValuation hold domain,
        applyTypeValuation (fun name => applyTypeValuation (bindValue binder index)
          (underTypeBinder hold binder name)) result] := by
  simp [holdFreeAtBinder, telescope, openIndexedArrow, applyTypeValuation_comp]

def equalityArrow (binder : String) (domain : Atom) : Atom :=
  telescope [(binder, domain)] (app "Equal" [.var binder, .var binder])

def rigidName (name : String) : Atom := .symbol ("held:" ++ name)

/-- The old equation check froze the binder markers of both the argument and
result types of `id-dep-fn`. Alpha-equivalent arrows then compared differently. -/
theorem freezing_all_rejects_forwarding :
    openIndexedArrow (sym "index") (applyTypeValuation rigidName (equalityArrow "y" (sym "Nat"))) ≠
      openIndexedArrow (sym "index") (applyTypeValuation rigidName (equalityArrow "z" (sym "Nat"))) := by
  simp [equalityArrow, rigidName, telescope, app, sym, applyTypeValuation, openIndexedArrow]

/-- Freezing only the expected binder, as when returning `Refl`, also blocked opening. -/
theorem freezing_expected_binder_rejects_return :
    openIndexedArrow (sym "index") (applyTypeValuation rigidName (equalityArrow "y" (sym "Nat"))) ≠
      openIndexedArrow (sym "index") (equalityArrow "z" (sym "Nat")) := by
  simp [equalityArrow, rigidName, telescope, app, sym, applyTypeValuation, openIndexedArrow, bindValue]

/-- After scoped rigidification the two index-dependent arrows open identically,
for every choice of binder names and rigid index. -/
theorem holding_free_types_accepts_forwarding (hold : String → Atom) (left right : String)
    (domain index : Atom) :
    openIndexedArrow index (holdFreeAtBinder hold left domain (app "Equal" [.var left, .var left])) =
      openIndexedArrow index (holdFreeAtBinder hold right domain (app "Equal" [.var right, .var right])) := by
  simp [hold_free_opens_at_every_binder, underTypeBinder, bindValue, app, applyTypeValuation]

theorem holding_free_types_keeps_domain_rigid (binder : String) (index : Atom) :
    openIndexedArrow index (holdFreeAtBinder rigidName binder (.var "T")
      (app "Equal" [.var binder, .var binder])) =
      .expression [.symbol "->", rigidName "T", app "Equal" [index, index]] := by
  simp [hold_free_opens_at_every_binder, underTypeBinder, bindValue, app, applyTypeValuation]

/-- The rigid index is no value: opening `(-> (: $n Nat) (Equal $n $n))` at it does not give
the arrow `(-> Nat (Equal Z Z))`, so a result that depends on its binder stays apart from one
that names `Z`. -/
theorem rigid_index_does_not_become_zero :
    openIndexedArrow (sym "rigid") (equalityArrow "n" (sym "Nat")) ≠
      openIndexedArrow (sym "rigid") (telescope [("m", sym "Nat")] (app "Equal" [sym "Z", sym "Z"])) := by
  simp [openIndexedArrow, equalityArrow, telescope, app, sym, bindValue, applyTypeValuation]

/-! ## Instantiating an arrow under its binder

At run time a dependent position's binder is bound to the argument. Applying that binding to
the whole function type puts the argument into the binder's place, and the result is no longer
a dependent arrow (`binding_the_binder_breaks_the_arrow`): HE then failed to compare a head's
type `(DepEndo Nat)`, which converts to `(-> (: $x Nat) (Equal $x $x))`, with itself. The repair
applies a valuation to the free variables only (`instantiateArrow`). The result keeps its binder,
applying it to an argument gives the result type at that argument, and it is plain substitution
whenever the valuation leaves the binder alone. -/

/-- A one-binder arrow `(-> (: $x domain) result)`. -/
def binderArrow (x : String) (domain result : Atom) : Atom :=
  .expression [.symbol "->", .expression [.symbol ":", .var x, domain], result]

/-- A type is an arrow whose position names a variable, as HE reads a dependent position. -/
def NamesBinder (type : Atom) : Prop := ∃ x domain result, type = binderArrow x domain result

/-- The atom in a dependent position's binder place. -/
def binderOf : Atom → Option Atom
  | .expression [_, .expression [_, binder, _], _] => some binder
  | _ => none

/-- Binding the binder to the argument and substituting everywhere puts the argument into the
binder's place: the result names no variable, so it is no longer a dependent arrow. -/
theorem binding_the_binder_breaks_the_arrow (x : String) (domain result argument : Atom)
    (notVariable : ∀ y, argument ≠ .var y) :
    ¬ NamesBinder (applyTypeValuation (bindValue x argument) (binderArrow x domain result)) := by
  rintro ⟨y, domain', result', same⟩
  have binder := congrArg binderOf same
  simp [binderOf, binderArrow, applyTypeValuation, bindValue] at binder
  exact notVariable y binder

/-- Instantiating an arrow under its binder: the domain takes the valuation, and the result
takes it everywhere but at the binder. -/
def instantiateArrow (valuation : String → Atom) (x : String) (domain result : Atom) : Atom :=
  binderArrow x (applyTypeValuation valuation domain)
    (applyTypeValuation (fun name => if name = x then .var x else valuation name) result)

theorem instantiateArrow_names_binder (valuation : String → Atom) (x : String) (domain result : Atom) :
    NamesBinder (instantiateArrow valuation x domain result) :=
  ⟨x, _, _, rfl⟩

/-- The instantiated arrow applied to an argument has the result type with the argument for the
binder, when the valuation does not mention the binder. -/
theorem instantiateArrow_applies (valuation : String → Atom) (x : String) (result argument : Atom)
    (avoids : ∀ name, name ≠ x → applyTypeValuation (bindValue x argument) (valuation name) = valuation name) :
    applyTypeValuation (bindValue x argument)
        (applyTypeValuation (fun name => if name = x then .var x else valuation name) result) =
      applyTypeValuation (fun name => if name = x then argument else valuation name) result := by
  rw [applyTypeValuation_comp]
  congr 1
  funext name
  by_cases same : name = x
  · subst same; simp [applyTypeValuation, bindValue]
  · simp only [same, ite_false]; exact avoids name same

/-- Where the valuation leaves the binder alone, instantiating under the binder is substitution. -/
theorem instantiateArrow_eq_substitution (valuation : String → Atom) (x : String) (domain result : Atom)
    (keeps : valuation x = .var x) :
    instantiateArrow valuation x domain result = applyTypeValuation valuation (binderArrow x domain result) := by
  have under : (fun name => if name = x then Atom.var x else valuation name) = valuation := by
    funext name
    by_cases same : name = x
    · subst same; simp [keeps]
    · simp [same]
  unfold instantiateArrow
  rw [under]
  simp [binderArrow, applyTypeValuation, keeps]

/-! ## Pure equality during type conversion -/

inductive ConversionPrimitive where
  | arithmetic | branch | equality | foreign
  deriving DecidableEq

/-- The old conversion whitelist already admitted arithmetic and the interpreter's
branch helper. The fixed whitelist also admits HE's grounded `==`. -/
def admitsConversion (allowEquality : Bool) : ConversionPrimitive → Bool
  | .arithmetic | .branch => true
  | .equality => allowEquality
  | .foreign => false

def convertIfEqual (allowEquality : Bool) (left right : Nat) (yes no : Atom) : Option Atom :=
  if admitsConversion allowEquality .equality then some (if left = right then yes else no) else none

/-- On the deterministic fragment, `case` compares its list of evaluated
scrutinees with `()` before handing the scrutinee to its branch selector. -/
def convertCase (allowEquality : Bool) (scrutinees : List Atom)
    (select : Atom → Option Atom) : Option Atom :=
  if admitsConversion allowEquality .equality then
    match scrutinees with
    | [] => select (.symbol "Empty")
    | [value] => select value
    | _ => none
  else none

theorem missing_equality_blocks_type_branches :
    convertIfEqual false 0 0 (sym "Nat") (sym "Bool") = none ∧
      convertCase false [sym "zero"] (fun _ => some (sym "Nat")) = none := by
  exact ⟨rfl, rfl⟩

theorem equality_enables_type_branches (left right : Nat) (yes no : Atom) :
    convertIfEqual true left right yes no = some (if left = right then yes else no) ∧
      (∀ scrutinee select, convertCase true [scrutinee] select = select scrutinee) ∧
      (∀ select, convertCase true [] select = select (.symbol "Empty")) := by
  exact ⟨rfl, fun _ _ => rfl, fun _ => rfl⟩

theorem equality_leaves_other_conversion_permissions (op : ConversionPrimitive)
    (other : op ≠ .equality) : admitsConversion true op = admitsConversion false op := by
  cases op <;> simp_all [admitsConversion]

theorem equality_keeps_foreign_execution_blocked : admitsConversion true .foreign = false := rfl

/-! ## Reconciling variable types -/

abbrev VariableContext := String → Option Atom

/-- One branch's view of a variable remains valid in the combined context when
the chosen type converts to the original type. -/
def ContextSupports (equations : List Equation) (combined incoming : VariableContext) : Prop :=
  ∀ name type, incoming name = some type →
    ∃ chosen, combined name = some chosen ∧ Conv equations chosen type

theorem Typed.in_supported_context {incoming combined : VariableContext} {term type : Atom}
    (typed : Typed declarations equations incoming term type)
    (supports : ContextSupports equations combined incoming) : Typed declarations equations combined term type := by
  induction typed with
  | var lookup =>
      obtain ⟨chosen, lookup', conv⟩ := supports _ _ lookup
      exact .conversion (.var lookup') conv
  | constant implicit lookup => exact .constant implicit lookup
  | declared row => exact .declared row
  | application implicit lookup lengths _ ih => exact .application implicit lookup lengths ih
  | tuple nonempty lengths _ ih => exact .tuple nonempty lengths ih
  | conversion _ conv ih => exact .conversion ih conv

def joinContexts (left right : VariableContext) (name : String) : Option Atom :=
  (left name).or (right name)

def ContextCompatible (equations : List Equation) (left right : VariableContext) : Prop :=
  ∀ name a b, left name = some a → right name = some b → Conv equations a b

/-- Comparing shared entries by conversion suffices for both independently typed
sides. The choice to retain the left representative does not change either typing. -/
theorem join_contexts_supports_both {left right : VariableContext}
    (compatible : ContextCompatible equations left right) :
    ContextSupports equations (joinContexts left right) left ∧
      ContextSupports equations (joinContexts left right) right := by
  constructor
  · intro name type lookup
    exact ⟨type, by simp [joinContexts, lookup], .refl _⟩
  · intro name type lookup
    cases before : left name with
    | none => exact ⟨type, by simp [joinContexts, before, lookup], .refl _⟩
    | some chosen => exact ⟨chosen, by simp [joinContexts, before], compatible _ _ _ before lookup⟩

def aliasType : Atom := app "AliasNat" []
def aliasEquations : List Equation := [(aliasType, sym "Nat")]

private theorem alias_converts : Conv aliasEquations aliasType (sym "Nat") :=
  .step (.root ⟨(aliasType, sym "Nat"), by simp [aliasEquations], Atom.var,
    by simp [aliasType, app], by simp [sym]⟩)

def SyntaxCompatible (left right : VariableContext) : Prop :=
  ∀ name a b, left name = some a → right name = some b → a = b

theorem alias_context_rejected_by_syntax :
    ¬ SyntaxCompatible (extend closed "x" aliasType) (extend closed "x" (sym "Nat")) := by
  intro old
  have conflict := old "x" aliasType (sym "Nat") (by rfl) (by rfl)
  simp [aliasType, app, sym] at conflict

private theorem alias_context_compatible :
    ContextCompatible aliasEquations (extend closed "x" aliasType) (extend closed "x" (sym "Nat")) := by
  intro name a b left right
  by_cases same : name = "x"
  · subst name
    simp [extend] at left right
    subst a b
    exact alias_converts
  · simp [extend, same, closed] at left

def aliasDeclarations : Declarations :=
  ⟨fun name =>
      if name = "idNat" then some (.telescope [("n", sym "Nat")] (sym "Nat"))
      else if name = "forward" then some (.telescope [("n", aliasType)] (sym "Nat"))
      else if name = "pair2" then some (.telescope [("a", sym "Nat"), ("b", sym "Nat")] (sym "Bool"))
      else if name = "a" then some (.plain aliasType) else none, []⟩

private theorem alias_body_under_shared_context :
    Typed aliasDeclarations aliasEquations (extend closed "x" aliasType)
      (app "idNat" [.var "x"]) (sym "Nat") := by
  have body := Typed.application (declarations := aliasDeclarations) (equations := aliasEquations)
    (context := extend closed "x" (sym "Nat")) (name := "idNat")
    (binders := [("n", sym "Nat")]) (result := sym "Nat") (arguments := [.var "x"])
    Atom.var rfl rfl (by
      intro index within _
      have : index = 0 := by simp at within; omega
      subst index
      exact .var (by simp [extend, domainValuation, telescopeValuation, sym]))
  have contextSupports := (join_contexts_supports_both alias_context_compatible).2
  have joined := body.in_supported_context contextSupports
  have contextEq : joinContexts (extend closed "x" aliasType) (extend closed "x" (sym "Nat")) =
      extend closed "x" aliasType := by
    funext name
    by_cases same : name = "x" <;> simp [joinContexts, extend, same, closed]
  rw [contextEq] at joined
  simpa [app, sym, applyTypeValuation] using joined

theorem alias_equation_checked_after_context_conversion :
    EquationChecked aliasDeclarations aliasEquations (app "forward" [.var "x"], app "idNat" [.var "x"]) := by
  refine ⟨"forward", [.var "x"], [("n", aliasType)], sym "Nat", extend closed "x" aliasType,
    rfl, rfl, rfl, ?_, ?_⟩
  · intro index within _
    have : index = 0 := by simp at within; omega
    subst index
    apply Typed.var
    simp [extend, domainValuation, telescopeValuation, aliasType, app]
  · simpa [sym, applyTypeValuation] using alias_body_under_shared_context

theorem alias_let_checked_after_context_conversion :
    Typed (liftLet aliasDeclarations "local" "x" aliasType (sym "Nat"))
      ((app "local" [.var "x"], app "idNat" [.var "x"]) :: aliasEquations)
      closed (app "local" [sym "a"]) (sym "Nat") := by
  have value : Typed aliasDeclarations aliasEquations closed (sym "a") aliasType := by
    simpa [sym, aliasType, app, applyTypeValuation] using
      Typed.constant (declarations := aliasDeclarations) (equations := aliasEquations)
        (context := closed) (name := "a") (type := aliasType) Atom.var rfl
  have lifted := let_as_application (lifted := "local") (bound := "x")
    (by rfl : aliasDeclarations "local" = none) value alias_body_under_shared_context
  simpa [sym, applyTypeValuation] using lifted.2.1

/-! ## Context joins in applications and tuples -/

/-- Two independently inferred contexts admit a common typing context exactly
when their shared types convert. -/
theorem context_compatible_iff_common {left right : VariableContext} :
    ContextCompatible equations left right ↔
      ∃ combined, ContextSupports equations combined left ∧ ContextSupports equations combined right := by
  constructor
  · intro compatible
    exact ⟨joinContexts left right, join_contexts_supports_both compatible⟩
  · rintro ⟨combined, supportsLeft, supportsRight⟩ name a b lookupA lookupB
    obtain ⟨leftType, leftLookup, leftConv⟩ := supportsLeft name a lookupA
    obtain ⟨rightType, rightLookup, rightConv⟩ := supportsRight name b lookupB
    rw [leftLookup] at rightLookup
    cases rightLookup
    exact .trans (.symm leftConv) rightConv

private theorem alias_argument_typing :
    Typed aliasDeclarations aliasEquations (extend closed "x" aliasType)
      (app "forward" [.var "x"]) (sym "Nat") := by
  have argument := Typed.application (declarations := aliasDeclarations) (equations := aliasEquations)
    (context := extend closed "x" aliasType) (name := "forward") (binders := [("n", aliasType)])
    (result := sym "Nat") (arguments := [.var "x"]) Atom.var rfl rfl (by
      intro index within _
      have : index = 0 := by simp at within; omega
      subst index
      exact .var (by simp [extend, domainValuation, telescopeValuation, aliasType, app]))
  simpa [app, sym, applyTypeValuation] using argument

def aliasArguments : List Atom := [app "forward" [.var "x"], app "idNat" [.var "x"]]

/-- A syntactic meet rejects these sibling contexts. Their common context makes
both arguments of `pair2` typeable at `Nat`. -/
theorem alias_sibling_arguments_check_by_conversion :
    (¬ SyntaxCompatible (extend closed "x" aliasType) (extend closed "x" (sym "Nat"))) ∧
      Typed aliasDeclarations aliasEquations (extend closed "x" aliasType)
        (app "pair2" aliasArguments) (sym "Bool") := by
  refine ⟨alias_context_rejected_by_syntax, ?_⟩
  have pair := Typed.application (declarations := aliasDeclarations) (equations := aliasEquations)
    (context := extend closed "x" aliasType) (name := "pair2")
    (binders := [("a", sym "Nat"), ("b", sym "Nat")]) (result := sym "Bool")
    (arguments := aliasArguments) Atom.var rfl rfl (by
      intro index within _
      have : index = 0 ∨ index = 1 := by simp at within; omega
      rcases this with rfl | rfl
      · simpa [aliasArguments, domainValuation, telescopeValuation, sym, applyTypeValuation] using
          alias_argument_typing
      · simpa [aliasArguments, domainValuation, telescopeValuation, sym, applyTypeValuation] using
          alias_body_under_shared_context)
  simpa [app, sym, applyTypeValuation] using pair

/-- The same pair of argument typings gives the tuple type `(Nat Nat)`. -/
theorem alias_tuple_checks_by_conversion :
    Typed aliasDeclarations aliasEquations (extend closed "x" aliasType)
      (.expression aliasArguments) (.expression [sym "Nat", sym "Nat"]) := by
  refine .tuple (by simp [aliasArguments]) rfl ?_
  intro index within _
  have : index = 0 ∨ index = 1 := by simp [aliasArguments] at within; omega
  rcases this with rfl | rfl
  · exact alias_argument_typing
  · exact alias_body_under_shared_context

/-- Without a conversion equation, distinct concrete types for the same
variable cannot support a single tuple typing. -/
theorem distinct_shared_types_have_no_common_context {name : String} {leftType rightType : Atom}
    (different : leftType ≠ rightType) :
    ¬ ∃ combined, ContextSupports [] combined (extend closed name leftType) ∧
      ContextSupports [] combined (extend closed name rightType) := by
  intro common
  have compatible := context_compatible_iff_common.mpr common
  exact different (compatible name leftType rightType (by simp [extend]) (by simp [extend])).eq_of_nil

/-- The observation of completed type search. A conflict is evidence from a
tuple candidate whose component typings cannot share a context. A search with
no such evidence is allowed to return the gradual type. -/
inductive TypeSearchObservation where
  | typed (first : Atom) (rest : List Atom)
  | undefined
  | conflictingTypes

def observeTupleSearch (retainConflict conflict : Bool) (valid : List Atom) : TypeSearchObservation :=
  match valid with
  | first :: rest => .typed first rest
  | [] => if retainConflict && conflict then .conflictingTypes else .undefined

theorem contradictory_tuple_was_reported_as_undefined :
    (¬ ∃ combined, ContextSupports [] combined (extend closed "x" (sym "Nat")) ∧
      ContextSupports [] combined (extend closed "x" (sym "Bool"))) ∧
      observeTupleSearch false true [] = .undefined :=
  ⟨distinct_shared_types_have_no_common_context (by simp [sym]), rfl⟩

theorem contradictory_tuple_reports_error : observeTupleSearch true true [] = .conflictingTypes := rfl

theorem tuple_conflict_leaves_valid_alternatives (first : Atom) (rest : List Atom) :
    observeTupleSearch true true (first :: rest) = .typed first rest := rfl

theorem tuple_with_no_typing_evidence_stays_undefined : observeTupleSearch true false [] = .undefined := rfl

end Mettapedia.Languages.MeTTa.HE.DependentTyping
