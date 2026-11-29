import Mettapedia.Languages.MeTTa.HE.Spec.Eval.Minimal
import Mettapedia.Languages.MeTTa.HE.CollectionStdlibSource

/-!
# Structural arguments are received unevaluated

Typed evaluation reads an atom at a demanded type. When the demand is
`Atom`, the atom's own metatype, or the atom is a variable, empty or an error,
the atom is returned unchanged with its frame. Otherwise a symbol, a grounded
atom or `()` is cast by the type service, and a nonempty expression is
interpreted. The metatypes are exactly `Symbol`, `Variable`, `Grounded` and
`Expression`.

Hence a function whose declared argument type holds its argument receives
that argument as written. The structural builtins of the specification are
the instructions `cons-atom` and `decons-atom`, declared
`(-> Atom Expression Atom)` and `(-> Expression Atom)`; both read their
argument syntax. With the equation `(= (f) (a b))`, `(cons-atom x (f))`
evaluates exactly to `(x f)`, and binding first,
`(let $t (f) (cons-atom x $t))` evaluates to `(x a b)`. Declaring the second
position `%Undefined%`, which evaluates the argument before the call, gives
`(x a b)` on the first program, an answer the declared program never gives.

The applicability check before the call admits by kind in the same way: a
parameter typed `Atom` or with the argument's own metatype admits the
argument without consulting its declared types. With the annotation
`(: (f) Foo)`, `(cons-atom x (f))` still evaluates exactly to `(x f)`. Every
other parameter is compared with the argument's declared types: with
`(: num-arg (-> Number Atom))`, `(num-arg (f))` evaluates exactly to
`(Error (num-arg (f)) (BadArgType 1 Number Foo))`. An argument with no known
types has the single type `%Undefined%` and passes every parameter.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.Spec.Eval.StructuralArguments

open Mettapedia.Languages.MeTTa.HE
open Mettapedia.Languages.MeTTa.OSLFCore (Atom GroundedValue)
open Spec.Eval Spec.Eval.Minimal Spec.Eval.Steps Spec.Match.Merge
open Spec.Type Spec.Type.Presentation Spec.Type.Presentation.BindingTheory
open Spec.Bindings.ScopeObservation.ModelTransport

/-! ## Reading an atom at a demanded type -/

section Demands

variable {space : Space} {dispatch : GroundedDispatch} {live : List Atom}
  {typing : EvalTypeService} {protectedScope : List String}
  {atom expected : Atom} {bindings : BindingFrame} {result : FrameResult}

/-- A demand holds the atom unevaluated with its frame when the atom is empty
or an error, the demand is `Atom`, or the atom's metatype is the demand or
`Variable`. -/
theorem raw_held_exact
    (held : IsEmptyOrErrorRel atom ∨ ∃ metaType, MetaTypeRel atom metaType ∧
      (expected = Atom.atomType ∨ expected = metaType ∨ metaType = Atom.variableType)) :
    EvalAtomRawRel space dispatch live atom expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      result = (atom, bindings) := by
  have refuse : ∀ metaType, MetaTypeRel atom metaType → ¬IsEmptyOrErrorRel atom →
      ¬(expected = Atom.atomType ∨ expected = metaType ∨ metaType = Atom.variableType) → False := by
    intro metaType typed clean unheld
    rcases held with stopped | ⟨other, otherTyped, passes⟩
    · exact clean stopped
    · exact unheld (MetaTypeRel.eq otherTyped typed ▸ passes)
  constructor
  · intro raw
    cases raw with
    | emptyOrError => rfl
    | typePass => rfl
    | cast _ _ metaType _ _ clean typed unheld => exact (refuse metaType typed clean unheld).elim
    | interpretSuccess _ _ metaType _ _ clean typed unheld =>
      exact (refuse metaType typed clean unheld).elim
    | interpretError _ _ metaType _ _ clean typed unheld =>
      exact (refuse metaType typed clean unheld).elim
  · rintro rfl
    by_cases stopped : IsEmptyOrErrorRel atom
    · exact .emptyOrError _ _ _ stopped
    · rcases held with stopped' | ⟨metaType, typed, passes⟩
      · exact (stopped stopped').elim
      · exact .typePass _ _ metaType _ stopped typed passes

/-- The published reading of a held atom is the atom itself with its frame. -/
theorem held_exact
    (held : IsEmptyOrErrorRel atom ∨ ∃ metaType, MetaTypeRel atom metaType ∧
      (expected = Atom.atomType ∨ expected = metaType ∨ metaType = Atom.variableType)) :
    EvalRel space dispatch live atom expected bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (atom, bindings) := by
  constructor
  · exact fun evaluated => (raw_held_exact held).mp evaluated.1
  · rintro rfl
    refine ⟨(raw_held_exact held).mpr rfl, fun error candidate raw => ?_⟩
    rw [(raw_held_exact held).mp raw]
    exact error

/-- The parallel of `full_atom_expected_exact` at each metatype: an atom read
at its own metatype is returned unevaluated with its frame. -/
theorem metatype_expected_exact {metaType : Atom} (typed : MetaTypeRel atom metaType) :
    EvalRel space dispatch live atom metaType bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (atom, bindings) :=
  held_exact (Or.inr ⟨metaType, typed, Or.inr (Or.inl rfl)⟩)

theorem expression_expected_exact (atoms : List Atom) :
    EvalRel space dispatch live (.expression atoms) Atom.expressionType bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (.expression atoms, bindings) :=
  metatype_expected_exact (.expression atoms)

theorem symbol_expected_exact (name : String) :
    EvalRel space dispatch live (.symbol name) Atom.symbolType bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (.symbol name, bindings) :=
  metatype_expected_exact (.symbol name)

theorem grounded_expected_exact (value : GroundedValue) :
    EvalRel space dispatch live (.grounded value) Atom.groundedType bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (.grounded value, bindings) :=
  metatype_expected_exact (.grounded value)

/-- A variable is held at every demand, in particular at `Variable`. -/
theorem variable_expected_exact (name : String) (demand : Atom) :
    EvalRel space dispatch live (.var name) demand bindings result
        (typing := typing) (protectedScope := protectedScope) ↔
      result = (.var name, bindings) :=
  held_exact (Or.inr ⟨_, .variable name, Or.inr (Or.inr rfl)⟩)

/-- At a demand that does not hold the atom, a symbol, a grounded atom or `()`
is cast by the type service, and a nonempty expression is interpreted. -/
theorem raw_unheld_iff {metaType : Atom} (clean : ¬IsEmptyOrErrorRel atom)
    (typed : MetaTypeRel atom metaType)
    (unheld : ¬(expected = Atom.atomType ∨ expected = metaType ∨ metaType = Atom.variableType)) :
    EvalAtomRawRel space dispatch live atom expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      (((∃ name, atom = .symbol name) ∨ (∃ value, atom = .grounded value) ∨ atom = Atom.unit) ∧
          typing.typeCast (invocationTypeScope protectedScope live atom expected bindings.bindings)
            space atom expected bindings.bindings (BindingFrame.rawResult result) ∧
          BindingFrame.Update .renew bindings result.2) ∨
        ((∃ head tail, atom = .expression (head :: tail)) ∧
          InterpretExpressionRel space dispatch live atom expected bindings result
            (protectedScope := protectedScope) (typing := typing)) := by
  constructor
  · intro raw
    cases raw with
    | emptyOrError _ _ _ stopped => exact (clean stopped).elim
    | typePass _ _ other _ _ otherTyped passes =>
      exact (unheld (MetaTypeRel.eq otherTyped typed ▸ passes)).elim
    | cast _ _ _ _ _ _ _ _ scalar cast renewed => exact Or.inl ⟨scalar, cast, renewed⟩
    | interpretSuccess _ _ _ _ _ _ _ _ nonempty interpreted _ =>
      exact Or.inr ⟨nonempty, interpreted⟩
    | interpretError _ _ _ _ _ _ _ _ nonempty interpreted _ =>
      exact Or.inr ⟨nonempty, interpreted⟩
  · rintro (⟨scalar, cast, renewed⟩ | ⟨nonempty, interpreted⟩)
    · exact .cast _ _ metaType _ _ clean typed unheld scalar cast renewed
    · by_cases error : IsErrorRel result.1
      · exact .interpretError _ _ metaType _ _ clean typed unheld nonempty interpreted error
      · exact .interpretSuccess _ _ metaType _ _ clean typed unheld nonempty interpreted error

/-- Every atom is read either unchanged, or through the cast, or through
interpretation, according to whether the demand holds it. -/
theorem raw_iff {metaType : Atom} (typed : MetaTypeRel atom metaType) :
    EvalAtomRawRel space dispatch live atom expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      ((IsEmptyOrErrorRel atom ∨ expected = Atom.atomType ∨ expected = metaType ∨
          metaType = Atom.variableType) ∧ result = (atom, bindings)) ∨
        (¬(IsEmptyOrErrorRel atom ∨ expected = Atom.atomType ∨ expected = metaType ∨
            metaType = Atom.variableType) ∧
          ((((∃ name, atom = .symbol name) ∨ (∃ value, atom = .grounded value) ∨ atom = Atom.unit) ∧
              typing.typeCast (invocationTypeScope protectedScope live atom expected bindings.bindings)
                space atom expected bindings.bindings (BindingFrame.rawResult result) ∧
              BindingFrame.Update .renew bindings result.2) ∨
            ((∃ head tail, atom = .expression (head :: tail)) ∧
              InterpretExpressionRel space dispatch live atom expected bindings result
                (protectedScope := protectedScope) (typing := typing)))) := by
  by_cases held : IsEmptyOrErrorRel atom ∨ expected = Atom.atomType ∨ expected = metaType ∨
      metaType = Atom.variableType
  · have exact : EvalAtomRawRel space dispatch live atom expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔ result = (atom, bindings) := by
      apply raw_held_exact
      rcases held with stopped | passes
      · exact Or.inl stopped
      · exact Or.inr ⟨metaType, typed, passes⟩
    rw [exact]
    simp only [held, true_and, not_true_eq_false, false_and, or_false]
  · have clean : ¬IsEmptyOrErrorRel atom := fun stopped => held (Or.inl stopped)
    rw [raw_unheld_iff clean typed (fun passes => held (Or.inr passes))]
    simp only [held, false_and, false_or, not_false_eq_true, true_and]

end Demands

/-! ## Each metatype demand

The demand `Atom` is `full_atom_expected_exact`. The other demands that are
metatypes are exactly the four below; `%Undefined%` and declared types are not
metatypes. Variables, `Empty` and errors are held at every demand. -/

section Metatypes

variable {space : Space} {dispatch : GroundedDispatch} {live : List Atom}
  {typing : EvalTypeService} {protectedScope : List String}
  {bindings : BindingFrame} {result : FrameResult}

/-- The metatypes are exactly `Symbol`, `Variable`, `Grounded` and `Expression`. -/
theorem metatypes (metaType : Atom) :
    (∃ atom, MetaTypeRel atom metaType) ↔
      metaType = Atom.symbolType ∨ metaType = Atom.variableType ∨
        metaType = Atom.groundedType ∨ metaType = Atom.expressionType := by
  constructor
  · rintro ⟨atom, typed⟩
    cases typed <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨_, .symbol "s"⟩
    · exact ⟨_, .variable "v"⟩
    · exact ⟨_, .grounded (.int 0)⟩
    · exact ⟨_, .expression []⟩

theorem atom_type_is_not_a_metatype (atom : Atom) : ¬MetaTypeRel atom Atom.atomType := by
  intro typed
  generalize demand : Atom.atomType = metaType at typed
  cases typed <;> simp [Atom.atomType, Atom.symbolType, Atom.variableType, Atom.groundedType,
    Atom.expressionType] at demand

/-- A symbol, a grounded atom or `()` at a demand that does not hold it is
cast by the type service. -/
theorem scalar_unheld_iff {atom expected metaType : Atom} (clean : ¬IsEmptyOrErrorRel atom)
    (typed : MetaTypeRel atom metaType)
    (unheld : ¬(expected = Atom.atomType ∨ expected = metaType ∨ metaType = Atom.variableType))
    (scalar : (∃ name, atom = .symbol name) ∨ (∃ value, atom = .grounded value) ∨ atom = Atom.unit) :
    EvalAtomRawRel space dispatch live atom expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live atom expected bindings.bindings)
          space atom expected bindings.bindings (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 := by
  rw [raw_unheld_iff clean typed unheld]
  constructor
  · rintro (⟨_, cast, renewed⟩ | ⟨⟨head, tail, rfl⟩, _⟩)
    · exact ⟨cast, renewed⟩
    · rcases scalar with ⟨_, impossible⟩ | ⟨_, impossible⟩ | impossible <;> cases impossible
  · exact fun cast => Or.inl ⟨scalar, cast⟩

/-- A nonempty expression that is not an error, at a demand other than `Atom`
and `Expression`, is interpreted. -/
theorem expression_unheld_iff {head : Atom} {tail : List Atom} {expected : Atom}
    (clean : ¬IsErrorRel (.expression (head :: tail)))
    (notAtom : expected ≠ Atom.atomType) (notExpression : expected ≠ Atom.expressionType) :
    EvalAtomRawRel space dispatch live (.expression (head :: tail)) expected bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      InterpretExpressionRel space dispatch live (.expression (head :: tail)) expected bindings result
        (protectedScope := protectedScope) (typing := typing) := by
  rw [raw_unheld_iff (metaType := Atom.expressionType)
    (by simpa [IsEmptyOrErrorRel, Atom.empty] using clean) (.expression _)
    (not_or.mpr ⟨notAtom, not_or.mpr ⟨notExpression,
      by simp [Atom.expressionType, Atom.variableType]⟩⟩)]
  constructor
  · rintro (⟨scalar, _⟩ | ⟨_, interpreted⟩)
    · rcases scalar with ⟨_, impossible⟩ | ⟨_, impossible⟩ | impossible <;> cases impossible
    · exact interpreted
  · exact fun interpreted => Or.inr ⟨⟨head, tail, rfl⟩, interpreted⟩

private theorem symbol_clean {name : String} (notEmpty : name ≠ "Empty") :
    ¬IsEmptyOrErrorRel (.symbol name) := by
  simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, notEmpty]

private theorem grounded_clean (value : GroundedValue) : ¬IsEmptyOrErrorRel (.grounded value) := by
  simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]

private theorem unit_clean : ¬IsEmptyOrErrorRel Atom.unit := by
  simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty, Atom.unit]

/-- At `Expression`, a symbol other than `Empty` is cast. -/
theorem symbol_at_expression_iff {name : String} (notEmpty : name ≠ "Empty") :
    EvalAtomRawRel space dispatch live (.symbol name) Atom.expressionType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.symbol name) Atom.expressionType
          bindings.bindings) space (.symbol name) Atom.expressionType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (symbol_clean notEmpty) (.symbol name)
    (by simp [Atom.atomType, Atom.symbolType, Atom.variableType, Atom.expressionType])
    (Or.inl ⟨name, rfl⟩)

/-- At `Expression`, a grounded atom is cast. -/
theorem grounded_at_expression_iff (value : GroundedValue) :
    EvalAtomRawRel space dispatch live (.grounded value) Atom.expressionType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.grounded value) Atom.expressionType
          bindings.bindings) space (.grounded value) Atom.expressionType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (grounded_clean value) (.grounded value)
    (by simp [Atom.atomType, Atom.groundedType, Atom.variableType, Atom.expressionType])
    (Or.inr (Or.inl ⟨value, rfl⟩))

/-- At `Symbol`, a grounded atom is cast. -/
theorem grounded_at_symbol_iff (value : GroundedValue) :
    EvalAtomRawRel space dispatch live (.grounded value) Atom.symbolType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.grounded value) Atom.symbolType
          bindings.bindings) space (.grounded value) Atom.symbolType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (grounded_clean value) (.grounded value)
    (by simp [Atom.atomType, Atom.groundedType, Atom.variableType, Atom.symbolType])
    (Or.inr (Or.inl ⟨value, rfl⟩))

/-- At `Symbol`, the empty expression `()` is cast. -/
theorem unit_at_symbol_iff :
    EvalAtomRawRel space dispatch live Atom.unit Atom.symbolType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live Atom.unit Atom.symbolType
          bindings.bindings) space Atom.unit Atom.symbolType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff unit_clean (.expression [])
    (by simp [Atom.atomType, Atom.expressionType, Atom.variableType, Atom.symbolType])
    (Or.inr (Or.inr rfl))

/-- At `Symbol`, a nonempty expression that is not an error is interpreted. -/
theorem expression_at_symbol_iff {head : Atom} {tail : List Atom}
    (clean : ¬IsErrorRel (.expression (head :: tail))) :
    EvalAtomRawRel space dispatch live (.expression (head :: tail)) Atom.symbolType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      InterpretExpressionRel space dispatch live (.expression (head :: tail)) Atom.symbolType bindings
        result (protectedScope := protectedScope) (typing := typing) :=
  expression_unheld_iff clean (by simp [Atom.atomType, Atom.symbolType])
    (by simp [Atom.expressionType, Atom.symbolType])

/-- At `Variable`, a symbol other than `Empty` is cast. -/
theorem symbol_at_variable_iff {name : String} (notEmpty : name ≠ "Empty") :
    EvalAtomRawRel space dispatch live (.symbol name) Atom.variableType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.symbol name) Atom.variableType
          bindings.bindings) space (.symbol name) Atom.variableType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (symbol_clean notEmpty) (.symbol name)
    (by simp [Atom.atomType, Atom.symbolType, Atom.variableType])
    (Or.inl ⟨name, rfl⟩)

/-- At `Variable`, a grounded atom is cast. -/
theorem grounded_at_variable_iff (value : GroundedValue) :
    EvalAtomRawRel space dispatch live (.grounded value) Atom.variableType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.grounded value) Atom.variableType
          bindings.bindings) space (.grounded value) Atom.variableType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (grounded_clean value) (.grounded value)
    (by simp [Atom.atomType, Atom.groundedType, Atom.variableType])
    (Or.inr (Or.inl ⟨value, rfl⟩))

/-- At `Variable`, the empty expression `()` is cast. -/
theorem unit_at_variable_iff :
    EvalAtomRawRel space dispatch live Atom.unit Atom.variableType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live Atom.unit Atom.variableType
          bindings.bindings) space Atom.unit Atom.variableType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff unit_clean (.expression [])
    (by simp [Atom.atomType, Atom.expressionType, Atom.variableType])
    (Or.inr (Or.inr rfl))

/-- At `Variable`, a nonempty expression that is not an error is interpreted. -/
theorem expression_at_variable_iff {head : Atom} {tail : List Atom}
    (clean : ¬IsErrorRel (.expression (head :: tail))) :
    EvalAtomRawRel space dispatch live (.expression (head :: tail)) Atom.variableType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      InterpretExpressionRel space dispatch live (.expression (head :: tail)) Atom.variableType
        bindings result (protectedScope := protectedScope) (typing := typing) :=
  expression_unheld_iff clean (by simp [Atom.atomType, Atom.variableType])
    (by simp [Atom.expressionType, Atom.variableType])

/-- At `Grounded`, a symbol other than `Empty` is cast. -/
theorem symbol_at_grounded_iff {name : String} (notEmpty : name ≠ "Empty") :
    EvalAtomRawRel space dispatch live (.symbol name) Atom.groundedType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live (.symbol name) Atom.groundedType
          bindings.bindings) space (.symbol name) Atom.groundedType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff (symbol_clean notEmpty) (.symbol name)
    (by simp [Atom.atomType, Atom.symbolType, Atom.variableType, Atom.groundedType])
    (Or.inl ⟨name, rfl⟩)

/-- At `Grounded`, the empty expression `()` is cast. -/
theorem unit_at_grounded_iff :
    EvalAtomRawRel space dispatch live Atom.unit Atom.groundedType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      typing.typeCast (invocationTypeScope protectedScope live Atom.unit Atom.groundedType
          bindings.bindings) space Atom.unit Atom.groundedType bindings.bindings
          (BindingFrame.rawResult result) ∧
        BindingFrame.Update .renew bindings result.2 :=
  scalar_unheld_iff unit_clean (.expression [])
    (by simp [Atom.atomType, Atom.expressionType, Atom.variableType, Atom.groundedType])
    (Or.inr (Or.inr rfl))

/-- At `Grounded`, a nonempty expression that is not an error is interpreted. -/
theorem expression_at_grounded_iff {head : Atom} {tail : List Atom}
    (clean : ¬IsErrorRel (.expression (head :: tail))) :
    EvalAtomRawRel space dispatch live (.expression (head :: tail)) Atom.groundedType bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      InterpretExpressionRel space dispatch live (.expression (head :: tail)) Atom.groundedType
        bindings result (protectedScope := protectedScope) (typing := typing) :=
  expression_unheld_iff clean (by simp [Atom.atomType, Atom.groundedType])
    (by simp [Atom.expressionType, Atom.groundedType])

end Metatypes

/-! ## Arguments at held positions -/

section Arguments

variable {space : Space} {dispatch : GroundedDispatch} {typing : EvalTypeService}
  {protectedScope : List String}

theorem exists_metaType (atom : Atom) : ∃ metaType, MetaTypeRel atom metaType := by
  cases atom with
  | symbol name => exact ⟨_, .symbol name⟩
  | var name => exact ⟨_, .variable name⟩
  | grounded value => exact ⟨_, .grounded value⟩
  | expression atoms => exact ⟨_, .expression atoms⟩

/-- Positions whose declared types hold their arguments receive the arguments
as written: the argument stage returns exactly their packet and the incoming
frame. -/
theorem arguments_held_exact {arguments argumentTypes : List Atom}
    (held : List.Forall₂ (fun argument type => IsEmptyOrErrorRel argument ∨
      ∃ metaType, MetaTypeRel argument metaType ∧
        (type = Atom.atomType ∨ type = metaType ∨ metaType = Atom.variableType))
      arguments argumentTypes)
    {live : List Atom} {bindings : BindingFrame} {result : FrameResult} :
    InterpretArgsRel space dispatch live arguments argumentTypes bindings result
        (protectedScope := protectedScope) (typing := typing) ↔
      result = (argumentPacket arguments, bindings) := by
  induction held generalizing live bindings result with
  | nil =>
    constructor
    · intro evaluated
      cases evaluated
      rfl
    · rintro rfl
      exact .nil _
  | @cons argument type arguments types holds _ ih =>
    constructor
    · intro evaluated
      cases evaluated with
      | headChangedError _ _ _ _ _ _ headRaw _ changed =>
        exact (changed (congrArg Prod.fst ((raw_held_exact holds).mp headRaw))).elim
      | tailError _ _ _ _ _ _ _ headRaw _ tailEvaluated notPacket =>
        obtain rfl := (raw_held_exact holds).mp headRaw
        obtain rfl := ih.mp tailEvaluated
        exact (notPacket arguments rfl).elim
      | success _ _ _ _ _ _ _ headRaw _ tailEvaluated _ =>
        obtain rfl := (raw_held_exact holds).mp headRaw
        obtain rfl := ih.mp tailEvaluated
        simp
    · rintro rfl
      simpa using InterpretArgsRel.success (space := space) (dispatch := dispatch) (live := live)
        (protectedScope := protectedScope) (typing := typing) argument arguments type types bindings
        (argument, bindings) (argumentPacket arguments, bindings)
        ((raw_held_exact holds).mpr rfl) (Or.inr rfl) (ih.mpr rfl) ⟨arguments, rfl⟩

private theorem held_at_atom (argument : Atom) :
    IsEmptyOrErrorRel argument ∨ ∃ metaType, MetaTypeRel argument metaType ∧
      (Atom.atomType = Atom.atomType ∨ Atom.atomType = metaType ∨ metaType = Atom.variableType) := by
  obtain ⟨metaType, typed⟩ := exists_metaType argument
  exact Or.inr ⟨metaType, typed, Or.inl rfl⟩

private theorem held_at_expression (atoms : List Atom) :
    IsEmptyOrErrorRel (.expression atoms) ∨ ∃ metaType, MetaTypeRel (.expression atoms) metaType ∧
      (Atom.expressionType = Atom.atomType ∨ Atom.expressionType = metaType ∨
        metaType = Atom.variableType) :=
  Or.inr ⟨_, .expression atoms, Or.inr (Or.inl rfl)⟩

/-- `cons-atom`, declared `(-> Atom Expression Atom)`, receives its head and
its tail expression as written. -/
theorem cons_atom_arguments_exact (head : Atom) (tail : List Atom)
    {live : List Atom} {bindings : BindingFrame} {result : FrameResult} :
    InterpretArgsRel space dispatch live [head, .expression tail] [Atom.atomType, Atom.expressionType]
        bindings result (protectedScope := protectedScope) (typing := typing) ↔
      result = (argumentPacket [head, .expression tail], bindings) :=
  arguments_held_exact (.cons (held_at_atom head) (.cons (held_at_expression tail) .nil))

/-- `decons-atom`, declared `(-> Expression Atom)`, receives its expression as written. -/
theorem decons_atom_arguments_exact (atoms : List Atom)
    {live : List Atom} {bindings : BindingFrame} {result : FrameResult} :
    InterpretArgsRel space dispatch live [.expression atoms] [Atom.expressionType]
        bindings result (protectedScope := protectedScope) (typing := typing) ↔
      result = (argumentPacket [.expression atoms], bindings) :=
  arguments_held_exact (.cons (held_at_expression atoms) .nil)

end Arguments

/-! ## The structural instructions -/

section Instructions

variable {space : Space} {dispatch : GroundedDispatch} {live : List Atom}
  {typing : EvalTypeService} {protectedScope : List String} {caller : Option Atom}
  {bindings : BindingFrame} {result : FrameResult}

/-- `cons-atom` reads its arguments as written: one step returns their
concatenation with the incoming frame. -/
theorem cons_atom_step_exact (head : Atom) (tail : List Atom) :
    CoreStepRel space dispatch live (.expression [.symbol "cons-atom", head, .expression tail])
        bindings result (protectedScope := protectedScope) (typing := typing) (caller := caller) ↔
      result = (.expression (head :: tail), bindings) := by
  constructor
  · intro step
    generalize sourceEq : Atom.expression [.symbol "cons-atom", head, .expression tail] = source
      at step
    cases step <;> simp_all
  · rintro rfl
    exact .consAtom _ _ _ _

/-- `decons-atom` reads its argument as written. -/
theorem decons_atom_step_exact (head : Atom) (tail : List Atom) :
    CoreStepRel space dispatch live (.expression [.symbol "decons-atom", .expression (head :: tail)])
        bindings result (protectedScope := protectedScope) (typing := typing) (caller := caller) ↔
      result = (.expression [head, .expression tail], bindings) := by
  constructor
  · intro step
    generalize sourceEq : Atom.expression [.symbol "decons-atom", .expression (head :: tail)] = source
      at step
    cases step <;> simp_all
  · rintro rfl
    exact .deconsAtom _ _ _ _

theorem cons_atom_run_exact (head : Atom) (tail : List Atom) :
    CoreRunRel space dispatch live (.expression [.symbol "cons-atom", head, .expression tail])
        bindings result (protectedScope := protectedScope) (typing := typing) (caller := caller) ↔
      result = (.expression (head :: tail), bindings) := by
  constructor
  · intro run
    cases run with
    | data _ _ _ notInstruction => simp [embeddedInstruction] at notInstruction
    | instruction _ _ _ _ _ _ step => exact (cons_atom_step_exact head tail).mp step
    | chain _ _ _ _ _ chain _ _ => simp [Minimal.IsChain] at chain
  · rintro rfl
    exact .instruction _ _ _ _ (by simp [embeddedInstruction]) (by simp [Minimal.IsChain])
      ((cons_atom_step_exact head tail).mpr rfl)

theorem decons_atom_run_exact (head : Atom) (tail : List Atom) :
    CoreRunRel space dispatch live (.expression [.symbol "decons-atom", .expression (head :: tail)])
        bindings result (protectedScope := protectedScope) (typing := typing) (caller := caller) ↔
      result = (.expression [head, .expression tail], bindings) := by
  constructor
  · intro run
    cases run with
    | data _ _ _ notInstruction => simp [embeddedInstruction] at notInstruction
    | instruction _ _ _ _ _ _ step => exact (decons_atom_step_exact head tail).mp step
    | chain _ _ _ _ _ chain _ _ => simp [Minimal.IsChain] at chain
  · rintro rfl
    exact .instruction _ _ _ _ (by simp [embeddedInstruction]) (by simp [Minimal.IsChain])
      ((decons_atom_step_exact head tail).mpr rfl)

/-- `car-atom`, `cdr-atom`, `size-atom` and `index-atom` are not instructions of
the specification: no instruction step reads them, and a call of one is an
ordinary call, answered by equations of the space or grounded operations. -/
theorem list_operations_are_not_instructions {name : String}
    (listed : name ∈ ["car-atom", "cdr-atom", "size-atom", "index-atom"]) (arguments : List Atom) :
    embeddedInstruction (.expression (.symbol name :: arguments)) = false ∧
      ¬CoreStepRel space dispatch live (.expression (.symbol name :: arguments)) bindings result
        (protectedScope := protectedScope) (typing := typing) (caller := caller) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at listed
  refine ⟨by rcases listed with rfl | rfl | rfl | rfl <;> rfl, fun step => ?_⟩
  generalize sourceEq : Atom.expression (.symbol name :: arguments) = source at step
  cases step <;> rcases listed with rfl | rfl | rfl | rfl <;> simp_all

end Instructions

/-! ## A program with the equation `(= (f) (a b))`

The space declares `cons-atom` and `decons-atom` with their stated types,
together with the authored `let` row and the declared `unify` signature. -/

section Program

open Mettapedia.Languages.MeTTa.HE.CollectionStdlibSource
  (declaration equation letType letPattern letBody unifyType)

/-- `(f)` -/
def fCall : Atom := .expression [.symbol "f"]

/-- `(a b)`, the value of `(f)` -/
def fValue : Atom := .expression [.symbol "a", .symbol "b"]

/-- `(-> Atom Expression Atom)` -/
def consType : Atom := .expression [.symbol "->", Atom.atomType, Atom.expressionType, Atom.atomType]

/-- `(-> Expression Atom)` -/
def deconsType : Atom := .expression [.symbol "->", Atom.expressionType, Atom.atomType]

/-- The declarations and equations of the program. -/
def rows (consDeclared : Atom) : List Atom :=
  [.expression [.symbol "=", fCall, fValue],
    declaration "cons-atom" consDeclared,
    declaration "decons-atom" deconsType,
    declaration "let" letType,
    equation letPattern letBody,
    declaration "unify" unifyType]

/-- The program, with a given declaration of `cons-atom`. -/
def programWith (consDeclared : Atom) : Space := ⟨rows consDeclared⟩

/-- The program with `cons-atom` declared `(-> Atom Expression Atom)`. -/
def program : Space := programWith consType

/-- No grounded operations. -/
def noGrounded : GroundedDispatch where
  executable := fun _ => False
  outcome := fun _ _ _ => False

private theorem no_grounded_call (atom : Atom) : ¬HostCall noGrounded atom := by
  rintro ⟨_, _, _, executable⟩
  exact executable

private theorem annotations (consDeclared subject : Atom) :
    AnnotationTypesRel subject (rows consDeclared)
      ((rows consDeclared).filterMap (annotationType? subject)) :=
  AnnotationTypesRel.complete subject _

/-- Every expression of the program is undeclared, so its only type is `%Undefined%`. -/
theorem expression_untyped (consDeclared head : Atom) (tail : List Atom) :
    StorageTypesRel (programWith consDeclared) (.expression (head :: tail)) [Atom.undefinedType] := by
  apply StorageTypesRel.expressionUndefined
  simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app] using
    annotations consDeclared (.expression (head :: tail))

theorem symbol_untyped (consDeclared : Atom) {name : String}
    (undeclared : name ∉ ["cons-atom", "decons-atom", "let", "unify"]) :
    StorageTypesRel (programWith consDeclared) (.symbol name) [Atom.undefinedType] := by
  apply StorageTypesRel.symbolUndefined
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at undeclared
  obtain ⟨notCons, notDecons, notLet, notUnify⟩ := undeclared
  have cons : "cons-atom" ≠ name := fun same => notCons same.symm
  have decons : "decons-atom" ≠ name := fun same => notDecons same.symm
  have letName : "let" ≠ name := fun same => notLet same.symm
  have unifyName : "unify" ≠ name := fun same => notUnify same.symm
  simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app,
    cons, decons,
    letName, unifyName] using annotations consDeclared (.symbol name)

theorem declared_types (consDeclared : Atom) :
    StorageTypesRel (programWith consDeclared) (.symbol "cons-atom") [consDeclared] ∧
      StorageTypesRel (programWith consDeclared) (.symbol "decons-atom") [deconsType] ∧
      StorageTypesRel (programWith consDeclared) (.symbol "let") [letType] ∧
      StorageTypesRel (programWith consDeclared) (.symbol "unify") [unifyType] := by
  refine ⟨.symbolKnown ?_ (by simp), .symbolKnown ?_ (by simp), .symbolKnown ?_ (by simp),
    .symbolKnown ?_ (by simp)⟩
  · simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app] using
      annotations consDeclared (.symbol "cons-atom")
  · simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app] using
      annotations consDeclared (.symbol "decons-atom")
  · simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app] using
      annotations consDeclared (.symbol "let")
  · simpa [programWith, rows, annotationType?, declaration, equation, CollectionStdlibSource.app] using
      annotations consDeclared (.symbol "unify")

/-! ### Exact typed calls of the structural instructions -/

private theorem merge_empty (bindings : Bindings) :
    MergeRel equalityGroundedSemantic bindings Bindings.empty bindings :=
  .mk (by simp [constraints, Bindings.empty]) .nil

private theorem symbols_match_self {atoms : List Atom}
    (symbolic : ∀ atom ∈ atoms, ∃ name, atom = .symbol name) (seed : Bindings) :
    MatchListAccRel equalityGroundedSemantic atoms atoms seed seed := by
  induction atoms with
  | nil => exact .nil
  | cons atom rest ih =>
    obtain ⟨name, rfl⟩ := symbolic atom (by simp)
    exact .cons (.symSym name semanticLoopFree_empty) (merge_empty seed)
      (ih fun other member => symbolic other (by simp [member]))

private theorem symbols_match_output {atoms : List Atom}
    (symbolic : ∀ atom ∈ atoms, ∃ name, atom = .symbol name) {seed out : Bindings}
    (matched : MatchListAccRel equalityGroundedSemantic atoms atoms seed out) : out = seed := by
  induction atoms generalizing seed with
  | nil =>
    cases matched
    rfl
  | cons atom rest ih =>
    obtain ⟨name, rfl⟩ := symbolic atom (by simp)
    cases matched with
    | cons first merged tail =>
      cases first
      obtain rfl := mergeRel_empty_right_eq merged
      exact ih (fun other member => symbolic other (by simp [member])) tail

/-- A closed symbolic type matches itself and leaves the frame unchanged. -/
private theorem symbolic_type_match {atoms : List Atom}
    (symbolic : ∀ atom ∈ atoms, ∃ name, atom = .symbol name) (bindings : Bindings) :
    TypeMatchRel (.expression atoms) (.expression atoms) bindings bindings ∧
      ∀ out, TypeMatchRel (.expression atoms) (.expression atoms) bindings out → out = bindings := by
  have notUndefined : Atom.expression atoms ≠ Atom.undefinedType := by simp [Atom.undefinedType]
  have notAtom : Atom.expression atoms ≠ Atom.atomType := by simp [Atom.atomType]
  refine ⟨.structural notUndefined notAtom notUndefined notAtom
    (.expression (symbols_match_self symbolic _) semanticLoopFree_empty) (merge_empty _),
    fun out matched => ?_⟩
  obtain ⟨found, matching, merged⟩ :=
    TypeMatchRel.structural_of_nonWildcard notUndefined notAtom notUndefined notAtom matched
  cases matching with
  | expression items _ =>
    obtain rfl := symbols_match_output symbolic items
    exact mergeRel_empty_right_eq merged

/-- Arguments admitted by kind, or with no known types, pass their parameters
and keep the bindings. -/
private theorem admitted_applicable {space : Space} {arguments types : List Atom}
    (admitted : List.Forall₂ (fun argument type => ArgumentKindCut type (getMetaType argument) ∨
      StorageTypesRel space argument [Atom.undefinedType]) arguments types)
    (bindings : Bindings) :
    ArgumentsApplicableRel space arguments types bindings bindings := by
  induction admitted with
  | nil => exact .nil _
  | @cons argument type arguments types first _ ih =>
    by_cases cut : ArgumentKindCut type (getMetaType argument)
    · exact .kind cut ih
    · rcases first with held | untyped
      · exact (cut held).elim
      · exact .cons cut ⟨_, untyped, List.mem_singleton_self _⟩ (.undefinedRight type bindings) ih

private theorem admitted_applicable_output {space : Space} {lookup : TypeLookupRel}
    {arguments types : List Atom} {bindings out : Bindings}
    (applicable : ArgumentsApplicableRel space arguments types bindings out (lookup := lookup)) :
    List.Forall₂ (fun argument type => ArgumentKindCut type (getMetaType argument) ∨
      ∀ incoming candidates, lookup incoming argument type candidates →
        candidates = [Atom.undefinedType]) arguments types →
      out = bindings := by
  induction applicable with
  | nil => exact fun _ => rfl
  | kind _ _ ih =>
    intro admitted
    cases admitted with
    | cons _ rest => exact ih rest
  | cons notCut typedAt matched _ ih =>
    intro admitted
    cases admitted with
    | cons first rest =>
      rcases first with held | untyped
      · exact (notCut held).elim
      · obtain ⟨candidates, queried, member⟩ := typedAt
        obtain rfl := untyped _ _ queried
        obtain rfl := List.mem_singleton.mp member
        obtain rfl := matched.wildcard_output (Or.inr (Or.inr (Or.inl rfl)))
        exact ih rest

private theorem singleton_split {x actual : Atom} {earlier later : List Atom}
    (split : [x] = earlier ++ actual :: later) : earlier = [] ∧ actual = x ∧ later = [] := by
  cases earlier with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at split
    exact ⟨rfl, split.1.symm, split.2.symm⟩
  | cons first rest => simp at split

private theorem scan_exact {space : Space} {expression arrow returnType : Atom}
    {argumentTypes : List Atom} (isFunction : FunctionTypeRel arrow argumentTypes returnType)
    {bindings : Bindings}
    (succeeds : ApplicabilityRel space expression arrow Atom.undefinedType bindings
      (.success bindings))
    (unique : ∀ out, ApplicabilityRel space expression arrow Atom.undefinedType
      bindings (.success out) → out = bindings)
    (scope : List String) (outcome : FunctionCandidateScanOutcome) :
    storageTypeService.candidateScan scope space expression Atom.undefinedType
        bindings [arrow] outcome ↔
      outcome = .success ⟨arrow, argumentTypes, returnType, isFunction⟩ bindings := by
  constructor
  · intro scan
    change FunctionCandidateScanRel PublishedCandidateApplicabilityRel _ _ _ _ _ _ at scan
    cases outcome with
    | success policy output =>
      obtain ⟨candidate, member, applicable⟩ := scan.success_candidate
      obtain rfl := List.mem_singleton.mp member
      cases applicable with
      | success isFunction' applicability =>
        obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction' isFunction
        rw [unique _ applicability]
    | exhausted errors eligible =>
      exact (scan.exhausted_no_function_success arrow (by simp) ⟨_, _, isFunction⟩ _ _
        (.success isFunction succeeds)).elim
  · rintro rfl
    exact .functionSuccess isFunction (.success isFunction succeeds)

private theorem head_cast_exact {space : Space} {name : String} {atoms : List Atom}
    (notEmpty : name ≠ "Empty")
    (typed : StorageTypesRel space (.symbol name) [.expression atoms])
    (symbolic : ∀ atom ∈ atoms, ∃ symbol, atom = .symbol symbol)
    {live : List Atom} {protectedScope : List String} {bindings : Bindings} {result : FrameResult} :
    EvalAtomRawRel space noGrounded live (.symbol name) (.expression atoms)
        (BindingFrame.historical bindings) result (protectedScope := protectedScope) ↔
      result = (.symbol name, BindingFrame.historical bindings) := by
  rw [scalar_unheld_iff (symbol_clean notEmpty) (.symbol name)
    (by simp [Atom.atomType, Atom.symbolType, Atom.variableType]) (Or.inl ⟨name, rfl⟩)]
  obtain ⟨matchesSelf, matchOutput⟩ := symbolic_type_match symbolic bindings
  constructor
  · rintro ⟨cast, renewed⟩
    change TypeCastRel space (.symbol name) (.expression atoms) bindings
      (BindingFrame.rawResult result) at cast
    have frame := renewed.historical_output
    generalize readout : BindingFrame.rawResult result = raw at cast
    cases cast with
    | success queried split _ matched =>
      obtain rfl := StorageTypesRel.unique queried typed
      obtain ⟨-, rfl, -⟩ := singleton_split split
      obtain rfl := matchOutput _ matched
      obtain ⟨atom, frame'⟩ := result
      simp only [BindingFrame.rawResult, Prod.mk.injEq] at readout
      obtain ⟨rfl, same⟩ := readout
      simp only at frame
      rw [frame, same]
    | failure queried _ noMatch =>
      obtain rfl := StorageTypesRel.unique queried typed
      exact (noMatch _ (by simp) _ matchesSelf).elim
  · rintro rfl
    refine ⟨?_, .historical _ _⟩
    exact TypeCastRel.success (types := [.expression atoms]) (earlierTypes := []) (laterTypes := [])
      (actualType := .expression atoms) typed rfl (fun _ member => absurd member List.not_mem_nil)
      matchesSelf

private theorem function_stage_exact {space : Space} {name : String}
    {arguments argumentTypes : List Atom} {returnType : Atom} (notEmpty : name ≠ "Empty")
    (symbolic : ∀ atom ∈ .symbol "->" :: (argumentTypes ++ [returnType]), ∃ symbol, atom = .symbol symbol)
    (typed : StorageTypesRel space (.symbol name)
      [.expression (.symbol "->" :: (argumentTypes ++ [returnType]))])
    (held : List.Forall₂ (fun argument type => IsEmptyOrErrorRel argument ∨
      ∃ metaType, MetaTypeRel argument metaType ∧
        (type = Atom.atomType ∨ type = metaType ∨ metaType = Atom.variableType))
      arguments argumentTypes)
    {live : List Atom} {expected : Atom} {protectedScope : List String} {bindings : Bindings}
    {result : FrameResult} :
    InterpretFunctionRel space noGrounded live (.expression (.symbol name :: arguments))
        (.expression (.symbol "->" :: (argumentTypes ++ [returnType]))) expected
        (BindingFrame.historical bindings) result (protectedScope := protectedScope) ↔
      result = (.expression (.symbol name :: arguments), BindingFrame.historical bindings) := by
  have isFunction : FunctionTypeRel (.expression (.symbol "->" :: (argumentTypes ++ [returnType])))
      argumentTypes returnType := rfl
  constructor
  · intro staged
    cases staged with
    | headError _ _ _ _ _ _ _ _ _ shape _ headRaw stopped =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain rfl := (head_cast_exact notEmpty typed symbolic).mp headRaw
      exact (symbol_clean notEmpty stopped).elim
    | tailError _ _ _ _ _ _ _ _ _ _ shape isFunction' headRaw _ tailEvaluated notPacket =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain ⟨rfl, _⟩ := FunctionTypeRel.unique isFunction' isFunction
      obtain rfl := (head_cast_exact notEmpty typed symbolic).mp headRaw
      obtain rfl := (arguments_held_exact held).mp tailEvaluated
      exact (notPacket _ rfl).elim
    | success _ _ _ _ _ _ _ _ _ _ shape isFunction' headRaw _ tailEvaluated _ =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain ⟨rfl, _⟩ := FunctionTypeRel.unique isFunction' isFunction
      obtain rfl := (head_cast_exact notEmpty typed symbolic).mp headRaw
      obtain rfl := (arguments_held_exact held).mp tailEvaluated
      simp
  · rintro rfl
    simpa using InterpretFunctionRel.success (protectedScope := protectedScope) _ _ expected
      (.symbol name) returnType arguments argumentTypes _ _ _ rfl isFunction
      ((head_cast_exact notEmpty typed symbolic).mpr rfl) (symbol_clean notEmpty)
      ((arguments_held_exact held).mpr rfl) ⟨arguments, rfl⟩

/-- A typed call of an instruction declared by a closed arrow returning `Atom`,
whose declared types hold its arguments and admit each of them by kind or
with no known types, returns exactly the instruction's run, held at `Atom`. -/
private theorem instruction_call_exact {space : Space} {name : String}
    {arguments argumentTypes : List Atom} {value : Atom} {bindings : Bindings}
    (notEmpty : name ≠ "Empty")
    (symbolic : ∀ atom ∈ .symbol "->" :: (argumentTypes ++ [Atom.atomType]),
      ∃ symbol, atom = .symbol symbol)
    (typed : StorageTypesRel space (.symbol name)
      [.expression (.symbol "->" :: (argumentTypes ++ [Atom.atomType]))])
    (held : List.Forall₂ (fun argument type => IsEmptyOrErrorRel argument ∨
      ∃ metaType, MetaTypeRel argument metaType ∧
        (type = Atom.atomType ∨ type = metaType ∨ metaType = Atom.variableType))
      arguments argumentTypes)
    (admitted : List.Forall₂ (fun argument type => ArgumentKindCut type (getMetaType argument) ∨
      StorageTypesRel space argument [Atom.undefinedType]) arguments argumentTypes)
    (embedded : embeddedInstruction (.expression (.symbol name :: arguments)) = true)
    (run : ∀ raw, CoreRunRel space noGrounded [Atom.atomType]
      (.expression (.symbol name :: arguments)) (BindingFrame.historical bindings) raw ↔
        raw = (value, BindingFrame.historical bindings))
    (ready : value ≠ Atom.notReducible) (clean : ¬IsEmptyOrErrorRel value) {result : FrameResult} :
    EvalAtomRawRel space noGrounded [] (.expression (.symbol name :: arguments))
        Atom.undefinedType (BindingFrame.historical bindings) result ↔
      result = (value, BindingFrame.historical bindings) := by
  have isFunction : FunctionTypeRel (.expression (.symbol "->" :: (argumentTypes ++ [Atom.atomType])))
      argumentTypes Atom.atomType := rfl
  have succeeds : ApplicabilityRel space (.expression (.symbol name :: arguments))
      (.expression (.symbol "->" :: (argumentTypes ++ [Atom.atomType]))) Atom.undefinedType bindings
      (.success bindings) :=
    .success (.mk rfl isFunction (admitted_applicable admitted bindings) (.undefinedLeft _ _))
  have unique : ∀ out, ApplicabilityRel space
      (.expression (.symbol name :: arguments))
      (.expression (.symbol "->" :: (argumentTypes ++ [Atom.atomType]))) Atom.undefinedType bindings
      (.success out) → out = bindings := by
    intro out applicable
    cases applicable with
    | success completed =>
      cases completed with
      | mk shape isFunction' argumentsApplicable returned =>
        simp only [Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction' isFunction
        obtain rfl := admitted_applicable_output argumentsApplicable
          (admitted.imp fun _ _ first => first.imp_right
            fun untyped _ _ queried => StorageTypesRel.unique queried untyped)
        exact returned.undefined_output
  have notErrorName : name ≠ "Error" := by
    rintro rfl
    simp [embeddedInstruction] at embedded
  have callNotError : ¬IsErrorRel (.expression (.symbol name :: arguments)) := by
    rintro ⟨tail, same⟩
    simp only [Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at same
    exact notErrorName same.1
  have callClean : ¬IsEmptyOrErrorRel (.expression (.symbol name :: arguments)) := by
    rintro (empty | error)
    · simp [Atom.empty] at empty
    · exact callNotError error
  have called : CallRel space noGrounded [] (.expression (.symbol name :: arguments))
      Atom.atomType (BindingFrame.historical bindings) (value, BindingFrame.historical bindings) := by
    rw [ordinary_embedded_exact callNotError (no_grounded_call _) embedded]
    obtain ⟨metaType, typedValue⟩ := exists_metaType value
    exact ⟨_, (raw_embedded_exact (no_grounded_call _) embedded).mpr ((run _).mpr rfl),
      (CallReturnRel.evaluate_iff ready clean).mpr
        ((raw_held_exact (Or.inr ⟨metaType, typedValue, Or.inl rfl⟩)).mpr rfl)⟩
  have calledExact : ∀ final, CallRel space noGrounded []
      (.expression (.symbol name :: arguments)) Atom.atomType (BindingFrame.historical bindings) final →
      final = (value, BindingFrame.historical bindings) := by
    intro final finalCall
    rw [ordinary_embedded_exact callNotError (no_grounded_call _) embedded] at finalCall
    obtain ⟨raw, invoked, returned⟩ := finalCall
    obtain rfl := (run raw).mp ((raw_embedded_exact (no_grounded_call _) embedded).mp invoked)
    obtain ⟨metaType, typedValue⟩ := exists_metaType value
    exact (raw_held_exact (Or.inr ⟨metaType, typedValue, Or.inl rfl⟩)).mp
      ((CallReturnRel.evaluate_iff ready clean).mp returned)
  have unheld : ¬(Atom.undefinedType = Atom.atomType ∨ Atom.undefinedType = Atom.expressionType ∨
      Atom.expressionType = Atom.variableType) := by
    simp [Atom.undefinedType, Atom.atomType, Atom.expressionType, Atom.variableType]
  have callType : (if Atom.atomType = Atom.expressionType then Atom.undefinedType else Atom.atomType) =
      Atom.atomType := by
    simp [Atom.atomType, Atom.expressionType]
  rw [raw_unheld_iff callClean (.expression _) unheld]
  constructor
  · rintro (⟨scalar, _⟩ | ⟨_, interpreted⟩)
    · rcases scalar with ⟨_, impossible⟩ | ⟨_, impossible⟩ | impossible <;> cases impossible
    · cases interpreted with
      | functionPath _ _ _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned renewed callTypeEq
          function finalCall =>
        simp only [Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf typed
        change _ = _ at instantiated
        subst instantiated
        have selected := (scan_exact isFunction succeeds unique _ _).mp scanned
        simp only [FunctionCandidateScanOutcome.success.injEq] at selected
        obtain ⟨rfl, outputs⟩ := selected
        have frame := renewed.historical_output
        rw [outputs] at frame
        subst frame
        rw [callTypeEq, callType] at finalCall
        rw [callTypeEq, callType] at function
        obtain rfl := (function_stage_exact notEmpty symbolic typed held).mp function
        exact calledExact _ finalCall
      | tuplePath _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned _ _ =>
        simp only [Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf typed
        change _ = _ at instantiated
        subst instantiated
        cases (scan_exact isFunction succeeds unique _ _).mp scanned
      | functionError _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned _ =>
        simp only [Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf typed
        change _ = _ at instantiated
        subst instantiated
        cases (scan_exact isFunction succeeds unique _ _).mp scanned
  · rintro rfl
    refine Or.inr ⟨⟨_, _, rfl⟩, ?_⟩
    refine .functionPath _ _ (.symbol name) arguments _ _
      ⟨_, argumentTypes, Atom.atomType, isFunction⟩ Atom.atomType _ (BindingFrame.historical bindings)
      (.expression (.symbol name :: arguments), BindingFrame.historical bindings) _ rfl typed rfl
      ((scan_exact isFunction succeeds unique _ _).mpr rfl) (.historical _ _) callType.symm ?_ called
    exact (function_stage_exact notEmpty symbolic typed held).mpr rfl

/-! ### The two calls on `(f)` -/

/-- `(cons-atom x (f))` -/
def consCall : Atom := .expression [.symbol "cons-atom", .symbol "x", fCall]

/-- `(decons-atom (f))` -/
def deconsCall : Atom := .expression [.symbol "decons-atom", fCall]

/-- An atom with exactly one raw result publishes exactly that result. -/
private theorem published_of_raw {space : Space} {dispatch : GroundedDispatch} {live : List Atom}
    {atom expected value : Atom} {bindings frame : BindingFrame}
    (raw : ∀ result, EvalAtomRawRel space dispatch live atom expected bindings result ↔
      result = (value, frame)) (result : FrameResult) :
    EvalRel space dispatch live atom expected bindings result ↔ result = (value, frame) := by
  constructor
  · exact fun evaluated => (raw result).mp evaluated.1
  · rintro rfl
    refine ⟨(raw _).mpr rfl, fun error candidate other => ?_⟩
    rw [(raw candidate).mp other]
    exact error

private theorem arrow_symbolic {types : List Atom}
    (symbolic : ∀ type ∈ types, ∃ name, type = .symbol name) :
    ∀ atom ∈ .symbol "->" :: types, ∃ name, atom = .symbol name := by
  intro atom member
  rcases List.mem_cons.mp member with rfl | member
  · exact ⟨_, rfl⟩
  · exact symbolic atom member

/-- With the equation `(= (f) (a b))`, `(cons-atom x (f))` evaluates exactly to
`(x f)`: the declared `Expression` position receives `(f)` unevaluated. -/
theorem cons_atom_exact (result : FrameResult) :
    EvalRel program noGrounded [] consCall Atom.undefinedType (BindingFrame.historical Bindings.empty)
        result ↔
      result = (.expression [.symbol "x", .symbol "f"], BindingFrame.historical Bindings.empty) := by
  refine published_of_raw (fun result => ?_) result
  refine instruction_call_exact (argumentTypes := [Atom.atomType, Atom.expressionType]) (by decide)
    (arrow_symbolic ?_) (declared_types consType).1
    (.cons (held_at_atom _) (.cons (held_at_expression _) .nil))
    (.cons (Or.inl (.atom _)) (.cons (Or.inl .expression) .nil)) rfl
    (fun raw => cons_atom_run_exact _ _) (by simp [Atom.notReducible])
    (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
  intro type member
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- `(decons-atom (f))` evaluates exactly to `(f ())`. -/
theorem decons_atom_exact (result : FrameResult) :
    EvalRel program noGrounded [] deconsCall Atom.undefinedType (BindingFrame.historical Bindings.empty)
        result ↔
      result = (.expression [.symbol "f", .expression []], BindingFrame.historical Bindings.empty) := by
  refine published_of_raw (fun result => ?_) result
  refine instruction_call_exact (argumentTypes := [Atom.expressionType]) (by decide)
    (arrow_symbolic ?_) (declared_types consType).2.1 (.cons (held_at_expression _) .nil)
    (.cons (Or.inl .expression) .nil) rfl
    (fun raw => decons_atom_run_exact _ _) (by simp [Atom.notReducible])
    (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
  intro type member
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl <;> exact ⟨_, rfl⟩

/-! ### Evaluating `(f)` -/

private theorem logical_merge_empty :
    Spec.Bindings.ScopeObservation.LogicalMergeRel Bindings.empty Bindings.empty Bindings.empty := by
  refine ⟨?_, fun name => .var name, ?_⟩
  · simpa [Bindings.empty] using BindingSourceAgreement.refl Bindings.empty
  · simp [Spec.Type.RuntimeRefinement.TypeBindingSatisfied, Bindings.empty]

private theorem undefined_unheld (metaType : Atom)
    (notUndefined : metaType ≠ Atom.undefinedType) (notVariable : metaType ≠ Atom.variableType) :
    ¬(Atom.undefinedType = Atom.atomType ∨ Atom.undefinedType = metaType ∨
      metaType = Atom.variableType) := by
  rintro (same | same | same)
  · simp [Atom.undefinedType, Atom.atomType] at same
  · exact notUndefined same.symm
  · exact notVariable same

/-- An undeclared symbol other than `Empty` reads as itself at `%Undefined%`. -/
private theorem symbol_evaluates {consDeclared : Atom} {name : String} (notEmpty : name ≠ "Empty")
    (undeclared : name ∉ ["cons-atom", "decons-atom", "let", "unify"]) (live : List Atom)
    (bindings : Bindings) :
    EvalAtomRawRel (programWith consDeclared) noGrounded live (.symbol name) Atom.undefinedType
      (BindingFrame.historical bindings) (.symbol name, BindingFrame.historical bindings) := by
  refine (scalar_unheld_iff (symbol_clean notEmpty) (.symbol name)
    (undefined_unheld _ (by simp [Atom.symbolType, Atom.undefinedType])
      (by simp [Atom.symbolType, Atom.variableType])) (Or.inl ⟨name, rfl⟩)).mpr ⟨?_, .historical _ _⟩
  exact TypeCastRel.success (types := [Atom.undefinedType]) (earlierTypes := []) (laterTypes := [])
    (actualType := Atom.undefinedType) (symbol_untyped consDeclared undeclared) rfl
    (fun _ member => absurd member List.not_mem_nil) (.undefinedLeft _ _)

private theorem not_function_type : ¬∃ argumentTypes returnType,
    FunctionTypeRel Atom.undefinedType argumentTypes returnType := by
  rintro ⟨_, _, same⟩
  simp [FunctionTypeRel, Atom.undefinedType] at same

/-- No equation of the program matches `(a b)`. -/
private theorem value_has_no_equation (consDeclared : Atom) (live : List Atom) (bindings : Bindings) :
    EquationQueryNoMatchRel (programWith consDeclared) live fValue bindings := by
  rintro freshPattern freshRhs matched ⟨rawLhs, rawRhs, stored, ⟨rename, _, lhs, _, _⟩, matching⟩
  have row : (rawLhs = fCall ∧ rawRhs = fValue) ∨ (rawLhs = letPattern ∧ rawRhs = letBody) := by
    simpa [programWith, rows, declaration, equation, CollectionStdlibSource.app] using stored
  obtain rfl := EquationFreshening.alphaRename_eq lhs
  rcases row with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [fCall, Spec.Type.RuntimeRefinement.renameTypeVars, List.map_cons, List.map_nil] at matching
    cases matching with
    | expression items _ =>
      cases items with
      | cons first _ _ => exact symbol_mismatch_not_match (by decide : "a" ≠ "f") _ first
  · simp only [letPattern, CollectionStdlibSource.app, Spec.Type.RuntimeRefinement.renameTypeVars,
      List.map_cons, List.map_nil] at matching
    cases matching with
    | expression items _ =>
      cases items with
      | cons first _ _ => exact symbol_mismatch_not_match (by decide : "a" ≠ "let") _ first

private theorem expression_unheld_at {demand : Atom} (notAtom : demand ≠ Atom.atomType)
    (notExpression : demand ≠ Atom.expressionType) :
    ¬(demand = Atom.atomType ∨ demand = Atom.expressionType ∨
      Atom.expressionType = Atom.variableType) :=
  not_or.mpr ⟨notAtom, not_or.mpr ⟨notExpression, by simp [Atom.expressionType, Atom.variableType]⟩⟩

private theorem undefined_not_atom : Atom.undefinedType ≠ Atom.atomType := by
  simp [Atom.undefinedType, Atom.atomType]

private theorem undefined_not_expression : Atom.undefinedType ≠ Atom.expressionType := by
  simp [Atom.undefinedType, Atom.expressionType]

/-- `(a b)` reads as itself at every demand other than `Atom` and
`Expression`: no equation rewrites it. -/
private theorem value_evaluates (consDeclared : Atom) {demand : Atom}
    (notAtom : demand ≠ Atom.atomType) (notExpression : demand ≠ Atom.expressionType)
    (live : List Atom) (bindings : Bindings) :
    EvalAtomRawRel (programWith consDeclared) noGrounded live fValue demand
      (BindingFrame.historical bindings) (fValue, BindingFrame.historical bindings) := by
  apply EvalAtomRawRel.interpretSuccess _ _ Atom.expressionType
  · simp [fValue, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact .expression _
  · exact expression_unheld_at notAtom notExpression
  · exact ⟨_, _, rfl⟩
  · apply InterpretExpressionRel.tuplePath fValue demand (.symbol "a") [.symbol "b"]
      [Atom.undefinedType] [Atom.undefinedType] [] _ (fValue, BindingFrame.historical bindings)
      (fValue, BindingFrame.historical bindings) rfl (symbol_untyped consDeclared (by decide)) rfl
    · exact .nonFunctionExhausted not_function_type .nil
    · exact .success (.symbol "a") [.symbol "b"] _ (.symbol "a", BindingFrame.historical bindings)
        (.expression [.symbol "b"], BindingFrame.historical bindings) (by simp)
        (symbol_evaluates (by decide) (by decide) _ _) (symbol_clean (by decide))
        (.singleton _ _ (.symbol "b", BindingFrame.historical bindings)
          (symbol_evaluates (by decide) (by decide) _ _) (symbol_clean (by decide)))
        (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    · exact .noEquation _ _ _ (by simp [fValue, IsErrorRel])
        ⟨no_grounded_call _, by simp [fValue, embeddedInstruction]⟩ (value_has_no_equation _ _ _)
  · simp [fValue, IsErrorRel]

private theorem f_candidate (consDeclared : Atom) (live : List Atom) :
    EquationQueryCandidateRel (programWith consDeclared) live fCall Bindings.empty fValue
      Bindings.empty := by
  refine ⟨fCall, fValue, Bindings.empty,
    ⟨fCall, fValue, by simp [programWith, rows], ⟨id, Function.injective_id, ?_, ?_, ?_⟩, ?_⟩,
    logical_merge_empty, fun _ _ => rfl⟩
  · exact .expression (.cons (.symbol "f") .nil)
  · exact .expression (.cons (.symbol "a") (.cons (.symbol "b") .nil))
  · intro name occurs
    rcases occurs with occurs | occurs <;>
      simp [atomOccurs_iff_mem_typeVars, fCall, fValue, TypeSubst.typeVars,
        TypeSubst.typeVarsList] at occurs
  · exact .expression (.cons (.symSym "f" semanticLoopFree_empty) (merge_empty _) .nil)
      semanticLoopFree_empty

/-- `(f)` evaluates to `(a b)` at every demand other than `Atom` and `Expression`,
in particular at `%Undefined%` and at `Symbol`. -/
theorem f_evaluates (consDeclared : Atom) {demand : Atom} (notAtom : demand ≠ Atom.atomType)
    (notExpression : demand ≠ Atom.expressionType) (live : List Atom) :
    EvalAtomRawRel (programWith consDeclared) noGrounded live fCall demand
      (BindingFrame.historical Bindings.empty) (fValue, BindingFrame.historical Bindings.empty) := by
  apply EvalAtomRawRel.interpretSuccess _ _ Atom.expressionType
  · simp [fCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact .expression _
  · exact expression_unheld_at notAtom notExpression
  · exact ⟨_, _, rfl⟩
  · apply InterpretExpressionRel.tuplePath fCall demand (.symbol "f") []
      [Atom.undefinedType] [Atom.undefinedType] [] _ (fCall, BindingFrame.historical Bindings.empty)
      (fValue, BindingFrame.historical Bindings.empty) rfl (symbol_untyped consDeclared (by decide)) rfl
    · exact .nonFunctionExhausted not_function_type .nil
    · exact .singleton _ _ (.symbol "f", BindingFrame.historical Bindings.empty)
        (symbol_evaluates (by decide) (by decide) _ _) (symbol_clean (by decide))
    · exact .equation fCall demand fValue fValue _ (BindingFrame.historical Bindings.empty)
        _ (fValue, BindingFrame.historical Bindings.empty) (by simp [fCall, IsErrorRel])
        ⟨no_grounded_call _, by simp [fCall, embeddedInstruction]⟩ (f_candidate _ _) (.historical _ _)
        (BindingMaterializationRel.empty _) (.raw _ _ _ (by rintro ⟨_, same⟩; simp [fValue] at same))
        (.evaluate _ _ _ _ _ (by simp [fValue, Atom.notReducible])
          (by simp [fValue, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
          (value_evaluates _ notAtom notExpression _ _))
  · simp [fValue, IsErrorRel]

/-! ### The route that evaluates the argument first -/

/-- `(-> Atom %Undefined% Atom)`: the second position evaluates its argument. -/
def eagerConsType : Atom :=
  .expression [.symbol "->", Atom.atomType, Atom.undefinedType, Atom.atomType]

/-- The program in which `cons-atom` evaluates its second argument before the call. -/
def eagerProgram : Space := programWith eagerConsType

/-- Evaluating the second argument first turns `(cons-atom x (f))` into `(x a b)`. -/
theorem eager_cons_atom :
    EvalRel eagerProgram noGrounded [] consCall Atom.undefinedType (BindingFrame.historical Bindings.empty)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical Bindings.empty) := by
  have isFunction : FunctionTypeRel eagerConsType [Atom.atomType, Atom.undefinedType] Atom.atomType :=
    rfl
  have typed := (declared_types eagerConsType).1
  have succeeds : ApplicabilityRel (programWith eagerConsType) consCall eagerConsType Atom.undefinedType
      Bindings.empty (.success Bindings.empty) :=
    .success (.mk rfl isFunction
      (admitted_applicable (arguments := [.symbol "x", fCall])
        (types := [Atom.atomType, Atom.undefinedType])
        (.cons (Or.inl (.atom _)) (.cons (Or.inr (expression_untyped _ _ _)) .nil)) _)
      (.undefinedLeft _ _))
  have symbolic : ∀ atom ∈ [.symbol "->", Atom.atomType, Atom.undefinedType, Atom.atomType],
      ∃ name, atom = .symbol name := by
    intro atom member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have arguments : InterpretArgsRel (programWith eagerConsType) noGrounded [.symbol "cons-atom", Atom.atomType]
      [.symbol "x", fCall] [Atom.atomType, Atom.undefinedType] (BindingFrame.historical Bindings.empty)
      (argumentPacket [.symbol "x", fValue], BindingFrame.historical Bindings.empty) := by
    have tail : InterpretArgsRel (programWith eagerConsType) noGrounded
        [.symbol "x", .symbol "cons-atom", Atom.atomType] [fCall] [Atom.undefinedType]
        (BindingFrame.historical Bindings.empty)
        (argumentPacket [fValue], BindingFrame.historical Bindings.empty) := by
      simpa using InterpretArgsRel.success fCall [] Atom.undefinedType [] _
        (fValue, BindingFrame.historical Bindings.empty)
        (argumentPacket [], BindingFrame.historical Bindings.empty)
        (f_evaluates _ undefined_not_atom undefined_not_expression _)
        (Or.inl (by simp [fValue, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])) (.nil _) ⟨[], rfl⟩
    simpa using InterpretArgsRel.success (.symbol "x") [fCall] Atom.atomType [Atom.undefinedType] _
      (.symbol "x", BindingFrame.historical Bindings.empty)
      (argumentPacket [fValue], BindingFrame.historical Bindings.empty)
      ((raw_held_exact (Or.inr ⟨_, .symbol "x", Or.inl rfl⟩)).mpr rfl) (Or.inr rfl) tail ⟨[fValue], rfl⟩
  have staged : InterpretFunctionRel (programWith eagerConsType) noGrounded [Atom.atomType] consCall
      eagerConsType Atom.undefinedType (BindingFrame.historical Bindings.empty)
      (.expression [.symbol "cons-atom", .symbol "x", fValue], BindingFrame.historical Bindings.empty) := by
    simpa using InterpretFunctionRel.success consCall eagerConsType Atom.undefinedType (.symbol "cons-atom")
      Atom.atomType [.symbol "x", fCall] [Atom.atomType, Atom.undefinedType]
      (BindingFrame.historical Bindings.empty)
      (.symbol "cons-atom", BindingFrame.historical Bindings.empty)
      (argumentPacket [.symbol "x", fValue], BindingFrame.historical Bindings.empty) rfl isFunction
      ((head_cast_exact (by decide) typed symbolic).mpr rfl)
      (symbol_clean (name := "cons-atom") (by decide)) arguments ⟨_, rfl⟩
  have called : CallRel (programWith eagerConsType) noGrounded []
      (.expression [.symbol "cons-atom", .symbol "x", fValue]) Atom.atomType
      (BindingFrame.historical Bindings.empty)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical Bindings.empty) := by
    rw [ordinary_embedded_exact (by simp [IsErrorRel]) (no_grounded_call _) rfl]
    exact ⟨_, (raw_embedded_exact (no_grounded_call _) rfl).mpr ((cons_atom_run_exact _ _).mpr rfl),
      (CallReturnRel.evaluate_iff (by simp [Atom.notReducible])
        (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])).mpr
        ((raw_held_exact (Or.inr ⟨_, .expression _, Or.inl rfl⟩)).mpr rfl)⟩
  refine ⟨?_, fun error => by simp [IsErrorRel] at error⟩
  apply EvalAtomRawRel.interpretSuccess _ _ Atom.expressionType
  · simp [consCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact .expression _
  · exact undefined_unheld _ (by simp [Atom.expressionType, Atom.undefinedType])
      (by simp [Atom.expressionType, Atom.variableType])
  · exact ⟨_, _, rfl⟩
  · exact .functionPath consCall Atom.undefinedType (.symbol "cons-atom") [.symbol "x", fCall]
      [eagerConsType] [eagerConsType] ⟨eagerConsType, _, _, isFunction⟩ Atom.atomType _
      (BindingFrame.historical Bindings.empty) _ _ rfl typed rfl
      (.functionSuccess isFunction (.success isFunction succeeds)) (.historical _ _)
      (by simp [Atom.atomType, Atom.expressionType]) staged called
  · simp [IsErrorRel]

/-! ### Binding first -/

/-- `(cons-atom x $t)` -/
def consTemplate : Atom := .expression [.symbol "cons-atom", .symbol "x", .var "t"]

/-- `(let $t (f) (cons-atom x $t))` -/
def letCall : Atom := .expression [.symbol "let", .var "t", fCall, consTemplate]

/-- `(let $t (a b) (cons-atom x $t))`: the `%Undefined%` position of `let` is evaluated. -/
def letReduced : Atom := .expression [.symbol "let", .var "t", fValue, consTemplate]

/-- The match of the authored `let` row against `letReduced`. -/
def letMatch : Bindings := ⟨[("atom", fValue), ("template", consTemplate)], [("t", "pattern")]⟩

/-- The `let` body as materialized under `letMatch`. -/
def unifyCall : Atom :=
  .expression [.symbol "unify", fValue, .var "pattern",
    .expression [.symbol "cons-atom", .symbol "x", .var "pattern"], Atom.empty]

/-- The frame after `unify` binds `$pattern`. -/
def unified : Bindings :=
  ⟨[("pattern", fValue), ("atom", fValue), ("template", consTemplate)], [("t", "pattern")]⟩

private theorem loop_free_of_decide {bindings : Bindings} (noLoop : bindings.hasLoop = false) :
    SemanticLoopFree bindings :=
  (hasLoop_eq_false_iff_semanticLoopFree bindings).mp noLoop

private theorem fold_var {incoming next : TypeSubst} {name : String} {value resolved : Atom}
    {equations : List (Atom × Atom)} {output : TypeSubst}
    (unbound : incoming.apply (.var name) = .var name) (resolves : incoming.apply value = resolved)
    (fresh : name ∉ TypeSubst.typeVars resolved) (binds : incoming.bind name resolved = next)
    (rest : EquationListPresentationRel equations next output) :
    EquationListPresentationRel ((.var name, value) :: equations) incoming output := by
  subst binds
  exact .cons (.ordinary unbound resolves (.bindLeft fresh)) rest

private theorem let_arguments :
    InterpretArgsRel program noGrounded [.symbol "let", Atom.undefinedType] [.var "t", fCall, consTemplate]
      [Atom.atomType, Atom.undefinedType, Atom.atomType] (BindingFrame.historical Bindings.empty)
      (argumentPacket [.var "t", fValue, consTemplate], BindingFrame.historical Bindings.empty) := by
  have third : InterpretArgsRel program noGrounded [fValue, .var "t", .symbol "let", Atom.undefinedType]
      [consTemplate] [Atom.atomType] (BindingFrame.historical Bindings.empty)
      (argumentPacket [consTemplate], BindingFrame.historical Bindings.empty) :=
    (arguments_held_exact (.cons (held_at_atom _) .nil)).mpr rfl
  have second : InterpretArgsRel program noGrounded [.var "t", .symbol "let", Atom.undefinedType]
      [fCall, consTemplate] [Atom.undefinedType, Atom.atomType] (BindingFrame.historical Bindings.empty)
      (argumentPacket [fValue, consTemplate], BindingFrame.historical Bindings.empty) := by
    simpa [program] using InterpretArgsRel.success fCall [consTemplate] Atom.undefinedType [Atom.atomType] _
      (fValue, BindingFrame.historical Bindings.empty)
      (argumentPacket [consTemplate], BindingFrame.historical Bindings.empty)
      (f_evaluates _ undefined_not_atom undefined_not_expression _)
      (Or.inl (by simp [fValue, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])) third ⟨_, rfl⟩
  simpa using InterpretArgsRel.success (.var "t") [fCall, consTemplate] Atom.atomType
    [Atom.undefinedType, Atom.atomType] _ (.var "t", BindingFrame.historical Bindings.empty)
    (argumentPacket [fValue, consTemplate], BindingFrame.historical Bindings.empty)
    ((raw_held_exact (Or.inr ⟨_, .variable "t", Or.inl rfl⟩)).mpr rfl) (Or.inr rfl) second ⟨_, rfl⟩

private theorem let_match : MatchRel equalityGroundedSemantic letReduced letPattern letMatch := by
  apply MatchRel.expression _ (loop_free_of_decide (by decide))
  refine .cons (.symSym "let" semanticLoopFree_empty) (merge_empty _) ?_
  refine .cons (.varVar "t" "pattern" (loop_free_of_decide (by decide)))
    (.mk (order := [.equality "t" "pattern"]) (by decide)
      (.equality (.consistent (values := []) (by decide) trivial) .nil)) ?_
  refine .cons (.nonVarVar rfl (loop_free_of_decide (by decide)))
    (.mk (order := [.value "atom" fValue]) (by decide) (.value (.fresh (by decide)) .nil)) ?_
  exact .cons (.nonVarVar rfl (loop_free_of_decide (by decide)))
    (.mk (order := [.value "template" consTemplate]) (by decide) (.value (.fresh (by decide)) .nil)) .nil

private theorem let_candidate :
    EquationQueryCandidateRel program [Atom.undefinedType] letReduced Bindings.empty letBody letMatch := by
  refine ⟨letPattern, letBody, letMatch,
    ⟨letPattern, letBody, by simp [program, programWith, rows, equation, CollectionStdlibSource.app],
      ⟨id, Function.injective_id, ?_, ?_, ?_⟩, let_match⟩, ⟨⟨?_, ?_⟩, fun _ _ => rfl⟩⟩
  · exact .expression (.cons (.symbol "let") (.cons (.variable "pattern") (.cons (.variable "atom")
      (.cons (.variable "template") .nil))))
  · exact .expression (.cons (.symbol "unify") (.cons (.variable "atom") (.cons (.variable "pattern")
      (.cons (.variable "template") (.cons (.symbol "Empty") .nil)))))
  · intro name occurs visible
    simp only [atomOccurs_iff_mem_typeVars, letPattern, letBody, CollectionStdlibSource.app,
      TypeSubst.typeVars, TypeSubst.typeVarsList, Atom.empty, List.nil_append, List.cons_append,
      List.mem_cons, List.not_mem_nil, or_false, List.append_nil] at occurs
    simp [QueryVisibleName, atomOccurs_iff_mem_typeVars, letReduced, consTemplate, fValue,
      TypeSubst.typeVars, TypeSubst.typeVarsList, Bindings.empty, Atom.undefinedType] at visible
    subst visible
    simp at occurs
  · simpa [Bindings.empty] using BindingSourceAgreement.refl letMatch
  · refine ⟨fun name => if name = "atom" then fValue else
      if name = "template" then .expression [.symbol "cons-atom", .symbol "x", .symbol "c"]
      else .symbol "c", ?_, ?_⟩
    · intro name value member
      simp only [letMatch, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        simp [Spec.Type.RuntimeRefinement.applyTypeValuation, fValue, consTemplate]
    · intro left right member
      simp only [letMatch, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
      obtain ⟨rfl, rfl⟩ := member
      simp

private theorem let_materializes : BindingMaterializationRel letMatch letBody unifyCall := by
  refine ⟨_, fold_var (resolved := fValue) (TypeSubst.apply_empty _) (TypeSubst.apply_empty _)
    (by simp [fValue, TypeSubst.typeVars, TypeSubst.typeVarsList]) rfl
    (fold_var (resolved := consTemplate)
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase])
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase, consTemplate])
      (by simp [consTemplate, TypeSubst.typeVars, TypeSubst.typeVarsList]) rfl
    (fold_var (resolved := .var "pattern")
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase,
        TypeSubst.applyAssignment])
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase,
        TypeSubst.applyAssignment])
      (by simp [TypeSubst.typeVars]) rfl (.nil _))), ?_⟩
  simp [unifyCall, letBody, CollectionStdlibSource.app, TypeSubst.apply, TypeSubst.bind,
    TypeSubst.lookup, TypeSubst.erase, TypeSubst.applyAssignment, consTemplate, fValue, Atom.empty]

private theorem unify_step :
    CoreStepRel program noGrounded [Atom.undefinedType] unifyCall (BindingFrame.historical letMatch)
      (.expression [.symbol "cons-atom", .symbol "x", fValue], BindingFrame.historical unified) := by
  apply CoreStepRel.unifySuccess
  · refine ⟨Bindings.empty.assign "pattern" fValue, .nonVarVar rfl (loop_free_of_decide (by decide)),
      ?_, ?_⟩
    · simpa [unified, letMatch, Bindings.empty, Bindings.assign, Bindings.isBound, Bindings.lookup]
        using BindingSourceAgreement.refl unified
    · refine ⟨fun name => if name = "template" then
        .expression [.symbol "cons-atom", .symbol "x", fValue] else fValue, ?_⟩
      change Spec.Type.RuntimeRefinement.TypeBindingSatisfied _ unified
      refine ⟨?_, ?_⟩
      · intro name value member
        simp only [unified, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
        rcases member with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
          simp [Spec.Type.RuntimeRefinement.applyTypeValuation, fValue, consTemplate]
      · intro left right member
        simp only [unified, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at member
        obtain ⟨rfl, rfl⟩ := member
        simp
  · exact .historical _ _
  · refine ⟨_, fold_var (resolved := fValue) (TypeSubst.apply_empty _) (TypeSubst.apply_empty _)
      (by simp [fValue, TypeSubst.typeVars, TypeSubst.typeVarsList])
      rfl (fold_var (resolved := fValue)
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase])
      (by simp [TypeSubst.apply, TypeSubst.bind, TypeSubst.erase, fValue])
      (by simp [fValue, TypeSubst.typeVars, TypeSubst.typeVarsList]) rfl
      (fold_var (resolved := consTemplate)
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase,
        TypeSubst.applyAssignment])
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase,
        TypeSubst.applyAssignment, consTemplate])
      (by simp [consTemplate, TypeSubst.typeVars, TypeSubst.typeVarsList]) rfl
      (fold_var (resolved := fValue) (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind,
        TypeSubst.erase, TypeSubst.applyAssignment])
      (by simp [TypeSubst.apply, TypeSubst.lookup, TypeSubst.bind, TypeSubst.erase,
        TypeSubst.applyAssignment, fValue])
      (by simp [fValue, TypeSubst.typeVars, TypeSubst.typeVarsList]) rfl (.nil _)))), ?_⟩
    simp [TypeSubst.apply, TypeSubst.bind, TypeSubst.lookup, TypeSubst.erase,
      TypeSubst.applyAssignment, consTemplate, fValue]

private theorem arrow_atoms_symbolic {types : List Atom} {returned : Atom}
    (symbolic : ∀ type ∈ types ++ [returned], ∃ name, type = .symbol name) :
    ∀ atom ∈ .symbol "->" :: (types ++ [returned]), ∃ name, atom = .symbol name :=
  arrow_symbolic symbolic

/-- Binding first: `(let $t (f) (cons-atom x $t))` evaluates to `(x a b)`. The
`%Undefined%` position of `let` evaluates `(f)` to `(a b)`, `unify` binds `$t`
to it through the pattern variable, and `cons-atom` receives the bound value. -/
theorem let_binds_first :
    EvalRel program noGrounded [] letCall Atom.undefinedType (BindingFrame.historical Bindings.empty)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical unified) := by
  have consInner : EvalAtomRawRel program noGrounded []
      (.expression [.symbol "cons-atom", .symbol "x", fValue]) Atom.undefinedType
      (BindingFrame.historical unified)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical unified) := by
    refine (instruction_call_exact (argumentTypes := [Atom.atomType, Atom.expressionType])
      (by decide) (arrow_atoms_symbolic ?_) (declared_types consType).1
      (.cons (held_at_atom _) (.cons (held_at_expression _) .nil))
      (.cons (Or.inl (.atom _)) (.cons (Or.inl .expression) .nil)) rfl
      (fun raw => cons_atom_run_exact _ _) (by simp [Atom.notReducible])
      (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])).mpr rfl
    intro type member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have unifyTyped := (declared_types consType).2.2.2
  have unifyFunction : FunctionTypeRel unifyType
      [Atom.atomType, Atom.atomType, Atom.atomType, Atom.atomType] Atom.undefinedType := rfl
  have unifySymbolic : ∀ atom ∈ .symbol "->" ::
      ([Atom.atomType, Atom.atomType, Atom.atomType, Atom.atomType] ++ [Atom.undefinedType]),
      ∃ name, atom = .symbol name := by
    intro atom member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have unifyEvaluates : EvalAtomRawRel program noGrounded [] unifyCall Atom.undefinedType
      (BindingFrame.historical letMatch)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical unified) := by
    have called : CallRel program noGrounded [] unifyCall Atom.undefinedType
        (BindingFrame.historical letMatch)
        (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical unified) := by
      rw [ordinary_embedded_exact (by simp [unifyCall, IsErrorRel]) (no_grounded_call _) rfl]
      exact ⟨_, (raw_embedded_exact (no_grounded_call _) rfl).mpr
        (.instruction _ _ _ _ rfl (by simp [unifyCall, Minimal.IsChain]) unify_step),
        .evaluate _ _ _ _ _ (by simp [fValue, Atom.notReducible])
          (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) consInner⟩
    apply EvalAtomRawRel.interpretSuccess _ _ Atom.expressionType
    · simp [unifyCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
    · exact .expression _
    · exact undefined_unheld _ (by simp [Atom.expressionType, Atom.undefinedType])
        (by simp [Atom.expressionType, Atom.variableType])
    · exact ⟨_, _, rfl⟩
    · exact .functionPath unifyCall Atom.undefinedType (.symbol "unify")
        [fValue, .var "pattern", .expression [.symbol "cons-atom", .symbol "x", .var "pattern"],
          Atom.empty] [unifyType] [unifyType] ⟨unifyType, _, _, unifyFunction⟩ Atom.undefinedType _
        (BindingFrame.historical letMatch) _ _ rfl unifyTyped rfl
        (.functionSuccess unifyFunction (.success unifyFunction (.success (.mk rfl unifyFunction
          (admitted_applicable (arguments := [fValue, .var "pattern",
            .expression [.symbol "cons-atom", .symbol "x", .var "pattern"], Atom.empty])
            (types := [Atom.atomType, Atom.atomType, Atom.atomType, Atom.atomType])
            (.cons (Or.inl (.atom _)) (.cons (Or.inl (.atom _)) (.cons (Or.inl (.atom _))
              (.cons (Or.inl (.atom _)) .nil)))) _) (.undefinedLeft _ _)))))
        (.historical _ _) (by simp)
        ((function_stage_exact (by decide) unifySymbolic unifyTyped
          (.cons (held_at_atom _) (.cons (held_at_atom _) (.cons (held_at_atom _)
            (.cons (held_at_atom _) .nil))))).mpr rfl) called
    · simp [IsErrorRel]
  have letCalled : CallRel program noGrounded [] letReduced Atom.undefinedType
      (BindingFrame.historical Bindings.empty)
      (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical unified) :=
    .equation letReduced Atom.undefinedType letBody unifyCall _ (BindingFrame.historical letMatch) _
      (unifyCall, BindingFrame.historical letMatch) (by simp [letReduced, IsErrorRel])
      ⟨no_grounded_call _, by simp [letReduced, embeddedInstruction]⟩ let_candidate (.historical _ _)
      let_materializes (.raw _ _ _ (by rintro ⟨_, same⟩; simp [unifyCall] at same))
      (.evaluate _ _ _ _ _ (by simp [unifyCall, Atom.notReducible])
        (by simp [unifyCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) unifyEvaluates)
  have letTyped := (declared_types consType).2.2.1
  have letFunction : FunctionTypeRel letType
      [Atom.atomType, Atom.undefinedType, Atom.atomType] Atom.undefinedType := rfl
  have letSymbolic : ∀ atom ∈ .symbol "->" ::
      ([Atom.atomType, Atom.undefinedType, Atom.atomType] ++ [Atom.undefinedType]),
      ∃ name, atom = .symbol name := by
    intro atom member
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> exact ⟨_, rfl⟩
  have staged : InterpretFunctionRel program noGrounded [Atom.undefinedType] letCall letType
      Atom.undefinedType (BindingFrame.historical Bindings.empty)
      (letReduced, BindingFrame.historical Bindings.empty) := by
    simpa [letReduced, program] using InterpretFunctionRel.success letCall letType Atom.undefinedType
      (.symbol "let") Atom.undefinedType [.var "t", fCall, consTemplate]
      [Atom.atomType, Atom.undefinedType, Atom.atomType] (BindingFrame.historical Bindings.empty)
      (.symbol "let", BindingFrame.historical Bindings.empty)
      (argumentPacket [.var "t", fValue, consTemplate], BindingFrame.historical Bindings.empty)
      rfl letFunction ((head_cast_exact (by decide) letTyped letSymbolic).mpr rfl)
      (symbol_clean (name := "let") (by decide)) let_arguments ⟨_, rfl⟩
  refine ⟨?_, fun error => by simp [IsErrorRel] at error⟩
  apply EvalAtomRawRel.interpretSuccess _ _ Atom.expressionType
  · simp [letCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]
  · exact .expression _
  · exact undefined_unheld _ (by simp [Atom.expressionType, Atom.undefinedType])
      (by simp [Atom.expressionType, Atom.variableType])
  · exact ⟨_, _, rfl⟩
  · exact .functionPath letCall Atom.undefinedType (.symbol "let") [.var "t", fCall, consTemplate]
      [letType] [letType] ⟨letType, _, _, letFunction⟩ Atom.undefinedType _
      (BindingFrame.historical Bindings.empty) _ _ rfl letTyped rfl
      (.functionSuccess letFunction (.success letFunction (.success (.mk rfl letFunction
        (admitted_applicable (arguments := [.var "t", fCall, consTemplate])
          (types := [Atom.atomType, Atom.undefinedType, Atom.atomType])
          (.cons (Or.inl (.atom _)) (.cons (Or.inr (expression_untyped consType _ _))
            (.cons (Or.inl (.atom _)) .nil))) _)
        (.undefinedLeft _ _)))))
      (.historical _ _) (by simp) staged letCalled
  · simp [IsErrorRel]

/-- Negative control: evaluating the `Expression` position before the call is
not a valid optimization. On the same program it answers `(x a b)`, which the
declared program never answers, with any frame. -/
theorem evaluating_structural_argument_changes_answer :
    EvalRel eagerProgram noGrounded [] consCall Atom.undefinedType (BindingFrame.historical Bindings.empty)
        (.expression [.symbol "x", .symbol "a", .symbol "b"], BindingFrame.historical Bindings.empty) ∧
      ∀ frame, ¬EvalRel program noGrounded [] consCall Atom.undefinedType
        (BindingFrame.historical Bindings.empty)
        (.expression [.symbol "x", .symbol "a", .symbol "b"], frame) := by
  refine ⟨eager_cons_atom, fun frame evaluated => ?_⟩
  have same := (cons_atom_exact _).mp evaluated
  simp only [Prod.mk.injEq, Atom.expression.injEq, List.cons.injEq, Atom.symbol.injEq] at same
  exact absurd same.1.2.1 (by decide)

/-! ### An argument annotated with a declared type

The annotation `(: (f) Foo)` gives `(f)` a declared type. A parameter typed
`Atom` or with the argument's own metatype admits it without consulting that
type; every other parameter is compared with the declared type. -/

/-- `(-> Number Atom)` -/
def numberArgType : Atom := .expression [.symbol "->", .symbol "Number", Atom.atomType]

/-- The program with the annotation `(: (f) Foo)` and the declaration
`(: num-arg (-> Number Atom))` in front. -/
def annotatedProgram : Space :=
  ⟨.expression [.symbol ":", fCall, .symbol "Foo"] :: declaration "num-arg" numberArgType ::
    rows consType⟩

/-- `(num-arg (f))` -/
def numberCall : Atom := .expression [.symbol "num-arg", fCall]

/-- `(g)`, which no row of the annotated program declares or defines. -/
def gCall : Atom := .expression [.symbol "g"]

private theorem annotated_cons_typed :
    StorageTypesRel annotatedProgram (.symbol "cons-atom") [consType] := by
  apply StorageTypesRel.symbolKnown _ (by simp)
  simpa [annotatedProgram, rows, annotationType?, declaration, equation, CollectionStdlibSource.app,
    fCall] using AnnotationTypesRel.complete (.symbol "cons-atom") annotatedProgram.atoms

private theorem annotated_number_typed :
    StorageTypesRel annotatedProgram (.symbol "num-arg") [numberArgType] := by
  apply StorageTypesRel.symbolKnown _ (by simp)
  simpa [annotatedProgram, rows, annotationType?, declaration, equation, CollectionStdlibSource.app,
    fCall] using AnnotationTypesRel.complete (.symbol "num-arg") annotatedProgram.atoms

private theorem annotated_f_typed : StorageTypesRel annotatedProgram fCall [.symbol "Foo"] := by
  apply StorageTypesRel.expressionKnown _ (by simp)
  simpa [annotatedProgram, rows, annotationType?, declaration, equation, CollectionStdlibSource.app,
    fCall] using AnnotationTypesRel.complete fCall annotatedProgram.atoms

private theorem annotated_g_untyped :
    StorageTypesRel annotatedProgram gCall [Atom.undefinedType] := by
  apply StorageTypesRel.expressionUndefined
  simpa [annotatedProgram, rows, annotationType?, declaration, equation, CollectionStdlibSource.app,
    fCall, gCall] using AnnotationTypesRel.complete gCall annotatedProgram.atoms

/-- With `(: (f) Foo)`, `(cons-atom x (f))` evaluates exactly to `(x f)`. The
`Expression` position admits `(f)` by its metatype without consulting the
declared type `Foo`, and receives it unevaluated. -/
theorem annotated_argument_is_held (result : FrameResult) :
    EvalRel annotatedProgram noGrounded [] consCall Atom.undefinedType
        (BindingFrame.historical Bindings.empty) result ↔
      result = (.expression [.symbol "x", .symbol "f"], BindingFrame.historical Bindings.empty) := by
  refine published_of_raw (fun result => ?_) result
  refine instruction_call_exact (argumentTypes := [Atom.atomType, Atom.expressionType]) (by decide)
    (arrow_symbolic ?_) annotated_cons_typed
    (.cons (held_at_atom _) (.cons (held_at_expression _) .nil))
    (.cons (Or.inl (.atom _)) (.cons (Or.inl .expression) .nil)) rfl
    (fun raw => cons_atom_run_exact _ _) (by simp [Atom.notReducible])
    (by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
  intro type member
  simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
    or_false] at member
  rcases member with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-! ### Controls -/

private theorem number_function : FunctionTypeRel numberArgType [.symbol "Number"] Atom.atomType :=
  rfl

private theorem number_not_cut : ¬ArgumentKindCut (.symbol "Number") (getMetaType fCall) :=
  ArgumentKindCut.not_of_ne (by simp [Atom.atomType])
    (by simp [getMetaType, fCall, Atom.expressionType])

private theorem foo_mismatch (bindings candidate : Bindings) :
    ¬TypeMatchRel (.symbol "Number") (.symbol "Foo") bindings candidate := by
  intro matched
  obtain ⟨found, matching, _⟩ := TypeMatchRel.structural_of_nonWildcard
    (by simp [Atom.undefinedType]) (by simp [Atom.atomType]) (by simp [Atom.undefinedType])
    (by simp [Atom.atomType]) matched
  exact symbol_mismatch_not_match (by decide : "Number" ≠ "Foo") _ matching

/-- `(f)` has no applicability path at the `Number` position. -/
private theorem number_arguments_rejected (bindings out : Bindings) :
    ¬ArgumentsApplicableRel annotatedProgram [fCall] [.symbol "Number"] bindings out := by
  intro applicable
  cases applicable with
  | kind cut _ => exact number_not_cut cut
  | cons _ typedAt matched _ =>
    obtain ⟨candidates, queried, member⟩ := typedAt
    obtain rfl := StorageTypesRel.unique queried annotated_f_typed
    obtain rfl := List.mem_singleton.mp member
    exact foo_mismatch _ _ matched

private theorem number_no_success (bindings out : Bindings) :
    ¬ApplicationSuccessRel annotatedProgram numberCall numberArgType Atom.undefinedType bindings out := by
  intro success
  cases success with
  | mk shape isFunction applicable _ =>
    simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
    obtain ⟨rfl, rfl⟩ := shape
    obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction number_function
    exact number_arguments_rejected _ _ applicable

/-- The only applicability outcome of `(-> Number Atom)` at `(num-arg (f))` is
the `BadArgType` error. -/
private theorem number_applicability_exact (bindings : Bindings) (outcome : ApplicabilityOutcome) :
    ApplicabilityRel annotatedProgram numberCall numberArgType Atom.undefinedType bindings outcome ↔
      outcome = .error (mkError numberCall (.badArgType 1 (.symbol "Number") (.symbol "Foo"))) := by
  constructor
  · intro applicable
    cases applicable with
    | success success => exact (number_no_success _ _ success).elim
    | wrongArity shape isFunction different =>
      simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction number_function
      exact (different rfl).elim
    | badArgument shape isFunction sameArity _ _ typedAt _ _ =>
      simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨-, split⟩ := shape
      obtain ⟨rfl, rfl, rfl⟩ := singleton_split split
      obtain ⟨domains, -⟩ := FunctionTypeRel.unique isFunction number_function
      obtain ⟨rfl, rfl, rfl⟩ := singleton_split domains.symm
      obtain ⟨candidates, queried, member⟩ := typedAt
      obtain rfl := StorageTypesRel.unique queried annotated_f_typed
      obtain rfl := List.mem_singleton.mp member
      rfl
    | badReturn shape isFunction applicable _ _ =>
      simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction number_function
      exact (number_arguments_rejected _ _ applicable).elim
  · rintro rfl
    exact .badArgument (argumentsBefore := []) (argumentsAfter := []) (typesBefore := [])
      (typesAfter := []) rfl rfl rfl (.nil _) number_not_cut
      ⟨_, annotated_f_typed, List.mem_singleton_self _⟩ (foo_mismatch _) (number_no_success _)

/-- The candidate scan of `(num-arg (f))` exhausts its one arrow with the
`BadArgType` error and no tuple fallback. -/
private theorem number_scan_exact (scope : List String) (bindings : Bindings)
    (outcome : FunctionCandidateScanOutcome) :
    storageTypeService.candidateScan scope annotatedProgram numberCall Atom.undefinedType bindings
        [numberArgType] outcome ↔
      outcome = .exhausted
        [mkError numberCall (.badArgType 1 (.symbol "Number") (.symbol "Foo"))] false := by
  change FunctionCandidateScanRel PublishedCandidateApplicabilityRel _ _ _ _ _ _ ↔ _
  constructor
  · intro scan
    cases scan with
    | nonFunctionSuccess notFunction _ => exact (notFunction ⟨_, _, number_function⟩).elim
    | nonFunctionExhausted notFunction _ => exact (notFunction ⟨_, _, number_function⟩).elim
    | functionSuccess _ applicable =>
      cases applicable with
      | success _ applicability => cases (number_applicability_exact _ _).mp applicability
    | functionFailureThenSuccess _ _ _ _ rest => cases rest
    | functionFailureExhausted _ _ failed _ rest =>
      cases rest
      cases failed with
      | error applicability =>
        cases (number_applicability_exact _ _).mp applicability
        rfl
  · rintro rfl
    have noSuccess : ∀ policy output, ¬PublishedCandidateApplicabilityRel annotatedProgram numberCall
        numberArgType Atom.undefinedType bindings (.success policy output) := by
      intro _ _ success
      cases success with
      | success _ applicability => cases (number_applicability_exact _ _).mp applicability
    exact FunctionCandidateScanRel.functionFailureExhausted
      (candidateErrors := [mkError numberCall (.badArgType 1 (.symbol "Number") (.symbol "Foo"))])
      (errors := []) number_function noSuccess (.error ((number_applicability_exact _ _).mpr rfl))
      (by simp) .nil

private theorem number_raw_exact (result : FrameResult) :
    EvalAtomRawRel annotatedProgram noGrounded [] numberCall Atom.undefinedType
        (BindingFrame.historical Bindings.empty) result ↔
      result = (mkError numberCall (.badArgType 1 (.symbol "Number") (.symbol "Foo")),
        BindingFrame.historical Bindings.empty) := by
  rw [raw_unheld_iff (atom := numberCall) (metaType := Atom.expressionType)
    (by simp [numberCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty]) (.expression _)
    (expression_unheld_at undefined_not_atom undefined_not_expression)]
  constructor
  · rintro (⟨scalar, _⟩ | ⟨_, interpreted⟩)
    · rcases scalar with ⟨_, impossible⟩ | ⟨_, impossible⟩ | impossible <;> cases impossible
    · cases interpreted with
      | functionPath _ _ _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned _ _ _ _ =>
        simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf annotated_number_typed
        change _ = _ at instantiated
        subst instantiated
        cases (number_scan_exact _ _ _).mp scanned
      | tuplePath _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned _ _ =>
        simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf annotated_number_typed
        change _ = _ at instantiated
        subst instantiated
        cases (number_scan_exact _ _ _).mp scanned
      | functionError _ _ _ _ _ _ _ _ _ _ shape typesOf instantiated scanned member =>
        simp only [numberCall, Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain rfl := StorageTypesRel.unique typesOf annotated_number_typed
        change _ = _ at instantiated
        subst instantiated
        cases (number_scan_exact _ _ _).mp scanned
        obtain rfl := List.mem_singleton.mp member
        rfl
  · rintro rfl
    refine Or.inr ⟨⟨_, _, rfl⟩, ?_⟩
    exact .functionError numberCall Atom.undefinedType (.symbol "num-arg") _ [fCall]
      [numberArgType] [numberArgType] _ false _ rfl annotated_number_typed rfl
      ((number_scan_exact _ _ _).mpr rfl) (List.mem_singleton_self _)

/-- Positive control: `Number` is not a metatype, so the `Number` position
compares the declared type of `(f)` with it, and `(num-arg (f))` evaluates
exactly to `(Error (num-arg (f)) (BadArgType 1 Number Foo))`. -/
theorem number_position_rejects_annotated_argument (result : FrameResult) :
    EvalRel annotatedProgram noGrounded [] numberCall Atom.undefinedType
        (BindingFrame.historical Bindings.empty) result ↔
      result = (mkError numberCall (.badArgType 1 (.symbol "Number") (.symbol "Foo")),
        BindingFrame.historical Bindings.empty) :=
  published_of_raw number_raw_exact result

/-- Negative control: an argument with no known types, whose type query is
the single `%Undefined%`, passes every parameter, a metatype or not, and keeps
the bindings; no parameter reports an error for it. -/
theorem unknown_argument_passes {space : Space} {argument : Atom}
    (unknown : StorageTypesRel space argument [Atom.undefinedType])
    (operator parameter returned : Atom) (bindings : Bindings) (outcome : ApplicabilityOutcome) :
    ApplicabilityRel space (.expression [operator, argument])
        (.expression [.symbol "->", parameter, returned]) Atom.undefinedType bindings outcome ↔
      outcome = .success bindings := by
  have arrow : FunctionTypeRel (.expression [.symbol "->", parameter, returned]) [parameter]
      returned := rfl
  have admitted : List.Forall₂ (fun argument type => ArgumentKindCut type (getMetaType argument) ∨
      StorageTypesRel space argument [Atom.undefinedType]) [argument] [parameter] :=
    .cons (Or.inr unknown) .nil
  have passes : ∀ out, ArgumentsApplicableRel space [argument] [parameter] bindings out ↔
      out = bindings := by
    intro out
    constructor
    · intro applicable
      exact admitted_applicable_output applicable (admitted.imp fun _ _ first => first.imp_right
        fun untyped _ _ queried => StorageTypesRel.unique queried untyped)
    · rintro rfl
      exact admitted_applicable admitted _
  constructor
  · intro applicable
    cases applicable with
    | success completed =>
      cases completed with
      | mk shape isFunction argumentsApplicable returnMatched =>
        simp only [Atom.expression.injEq, List.cons.injEq] at shape
        obtain ⟨rfl, rfl⟩ := shape
        obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction arrow
        obtain rfl := (passes _).mp argumentsApplicable
        rw [returnMatched.undefined_output]
    | wrongArity shape isFunction different =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨rfl, rfl⟩ := shape
      obtain ⟨rfl, rfl⟩ := FunctionTypeRel.unique isFunction arrow
      exact (different rfl).elim
    | badArgument shape _ _ _ _ typedAt mismatch _ =>
      simp only [Atom.expression.injEq, List.cons.injEq] at shape
      obtain ⟨-, split⟩ := shape
      obtain ⟨-, rfl, -⟩ := singleton_split split
      obtain ⟨candidates, queried, member⟩ := typedAt
      obtain rfl := StorageTypesRel.unique queried unknown
      obtain rfl := List.mem_singleton.mp member
      exact (mismatch _ (.undefinedRight _ _)).elim
    | badReturn _ _ _ mismatch _ => exact (mismatch _ (.undefinedLeft _ _)).elim
  · rintro rfl
    exact .success (.mk rfl arrow ((passes _).mpr rfl) (.undefinedLeft _ _))

end Program

/-! ## Inhabited instances -/

section Instances

private abbrev start : BindingFrame := BindingFrame.historical Bindings.empty

private theorem untyped_cast {subject demand : Atom}
    (typed : StorageTypesRel program subject [Atom.undefinedType]) :
    TypeCastRel program subject demand Bindings.empty (subject, Bindings.empty) :=
  TypeCastRel.success (types := [Atom.undefinedType]) (earlierTypes := []) (laterTypes := [])
    (actualType := Atom.undefinedType) typed rfl (fun _ member => absurd member List.not_mem_nil)
    (.undefinedRight _ _)

/-- An expression at `Expression` is held: `(f)` is not evaluated. -/
example : EvalRel program noGrounded [] fCall Atom.expressionType start (fCall, start) :=
  (expression_expected_exact _).mpr rfl

example : EvalRel program noGrounded [] (.symbol "x") Atom.symbolType start (.symbol "x", start) :=
  (symbol_expected_exact _).mpr rfl

example : EvalRel program noGrounded [] (.grounded (.int 3)) Atom.groundedType start
    (.grounded (.int 3), start) :=
  (grounded_expected_exact _).mpr rfl

example : EvalRel program noGrounded [] (.var "v") Atom.symbolType start (.var "v", start) :=
  (variable_expected_exact _ _).mpr rfl

example : EvalRel program noGrounded [] Atom.empty (.symbol "Foo") start (Atom.empty, start) :=
  (held_exact (Or.inl (Or.inl rfl))).mpr rfl

example : EvalAtomRawRel program noGrounded [] fCall Atom.atomType start (fCall, start) :=
  (raw_held_exact (Or.inr ⟨_, .expression _, Or.inl rfl⟩)).mpr rfl

/-- At `Expression`, the undeclared symbol `x` is cast to itself. -/
example : EvalAtomRawRel program noGrounded [] (.symbol "x") Atom.expressionType start
    (.symbol "x", start) :=
  (symbol_at_expression_iff (by decide)).mpr
    ⟨untyped_cast (symbol_untyped consType (by decide)), .historical _ _⟩

example : EvalAtomRawRel program noGrounded [] (.symbol "x") Atom.expressionType start
    (.symbol "x", start) :=
  (raw_iff (.symbol "x")).mpr (Or.inr ⟨by simp [IsEmptyOrErrorRel, IsErrorRel, Atom.empty,
      Atom.atomType, Atom.expressionType, Atom.symbolType, Atom.variableType],
    Or.inl ⟨Or.inl ⟨_, rfl⟩, untyped_cast (symbol_untyped consType (by decide)), .historical _ _⟩⟩)

/-- At `Expression`, the grounded `3` fails its cast with `BadType`. -/
example : EvalAtomRawRel program noGrounded [] (.grounded (.int 3)) Atom.expressionType start
    (mkError (.grounded (.int 3)) (.badType Atom.expressionType (.symbol "Number")), start) := by
  refine (grounded_at_expression_iff _).mpr ⟨?_, .historical _ _⟩
  refine TypeCastRel.failure (types := [.symbol "Number"]) (.groundedKnown (.int 3)
    (by simp [Atom.undefinedType])) (by simp) ?_
  intro candidateType member candidate matched
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨found, matching, _⟩ := TypeMatchRel.structural_of_nonWildcard
    (by simp [Atom.expressionType, Atom.undefinedType]) (by simp [Atom.expressionType, Atom.atomType])
    (by simp [Atom.undefinedType]) (by simp [Atom.atomType]) matched
  exact symbol_mismatch_not_match (by decide : "Expression" ≠ "Number") _ matching

example : EvalAtomRawRel program noGrounded [] (.grounded (.int 3)) Atom.symbolType start
    (mkError (.grounded (.int 3)) (.badType Atom.symbolType (.symbol "Number")), start) := by
  refine (grounded_at_symbol_iff _).mpr ⟨?_, .historical _ _⟩
  refine TypeCastRel.failure (types := [.symbol "Number"]) (.groundedKnown (.int 3)
    (by simp [Atom.undefinedType])) (by simp) ?_
  intro candidateType member candidate matched
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨found, matching, _⟩ := TypeMatchRel.structural_of_nonWildcard
    (by simp [Atom.symbolType, Atom.undefinedType]) (by simp [Atom.symbolType, Atom.atomType])
    (by simp [Atom.undefinedType]) (by simp [Atom.atomType]) matched
  exact symbol_mismatch_not_match (by decide : "Symbol" ≠ "Number") _ matching

/-- At `Symbol`, `()` is cast to itself. -/
example : EvalAtomRawRel program noGrounded [] Atom.unit Atom.symbolType start (Atom.unit, start) :=
  unit_at_symbol_iff.mpr ⟨untyped_cast (.unit _), .historical _ _⟩

/-- At `Symbol`, `(f)` is interpreted to `(a b)`. -/
example : InterpretExpressionRel program noGrounded [] fCall Atom.symbolType start (fValue, start) :=
  (expression_at_symbol_iff (by simp [IsErrorRel])).mp
    (f_evaluates consType (by simp [Atom.symbolType, Atom.atomType])
      (by simp [Atom.symbolType, Atom.expressionType]) [])

example : EvalAtomRawRel program noGrounded [] fCall Atom.symbolType start (fValue, start) :=
  (raw_unheld_iff (atom := fCall) (by simp [fCall, IsEmptyOrErrorRel, IsErrorRel, Atom.empty])
    (.expression _) (expression_unheld_at (by simp [Atom.symbolType, Atom.atomType])
      (by simp [Atom.symbolType, Atom.expressionType]))).mpr
    (Or.inr ⟨⟨_, _, rfl⟩, (expression_at_symbol_iff (by simp [IsErrorRel])).mp
      (f_evaluates consType (by simp [Atom.symbolType, Atom.atomType])
        (by simp [Atom.symbolType, Atom.expressionType]) [])⟩)

example : EvalAtomRawRel program noGrounded [] (.symbol "x") Atom.variableType start
    (.symbol "x", start) :=
  (symbol_at_variable_iff (by decide)).mpr
    ⟨untyped_cast (symbol_untyped consType (by decide)), .historical _ _⟩

example : EvalAtomRawRel program noGrounded [] Atom.unit Atom.variableType start (Atom.unit, start) :=
  unit_at_variable_iff.mpr ⟨untyped_cast (.unit _), .historical _ _⟩

example : EvalAtomRawRel program noGrounded [] (.grounded (.int 3)) Atom.variableType start
    (mkError (.grounded (.int 3)) (.badType Atom.variableType (.symbol "Number")), start) := by
  refine (grounded_at_variable_iff _).mpr ⟨?_, .historical _ _⟩
  refine TypeCastRel.failure (types := [.symbol "Number"]) (.groundedKnown (.int 3)
    (by simp [Atom.undefinedType])) (by simp) ?_
  intro candidateType member candidate matched
  obtain rfl := List.mem_singleton.mp member
  obtain ⟨found, matching, _⟩ := TypeMatchRel.structural_of_nonWildcard
    (by simp [Atom.variableType, Atom.undefinedType]) (by simp [Atom.variableType, Atom.atomType])
    (by simp [Atom.undefinedType]) (by simp [Atom.atomType]) matched
  exact symbol_mismatch_not_match (by decide : "Variable" ≠ "Number") _ matching

example : InterpretExpressionRel program noGrounded [] fCall Atom.variableType start (fValue, start) :=
  (expression_at_variable_iff (by simp [IsErrorRel])).mp
    (f_evaluates consType (by simp [Atom.variableType, Atom.atomType])
      (by simp [Atom.variableType, Atom.expressionType]) [])

example : EvalAtomRawRel program noGrounded [] (.symbol "x") Atom.groundedType start
    (.symbol "x", start) :=
  (symbol_at_grounded_iff (by decide)).mpr
    ⟨untyped_cast (symbol_untyped consType (by decide)), .historical _ _⟩

example : EvalAtomRawRel program noGrounded [] Atom.unit Atom.groundedType start (Atom.unit, start) :=
  unit_at_grounded_iff.mpr ⟨untyped_cast (.unit _), .historical _ _⟩

/-- At `Grounded`, `(f)` is interpreted to `(a b)`. -/
example : InterpretExpressionRel program noGrounded [] fCall Atom.groundedType start (fValue, start) :=
  (expression_at_grounded_iff (by simp [IsErrorRel])).mp
    (f_evaluates consType (by simp [Atom.groundedType, Atom.atomType])
      (by simp [Atom.groundedType, Atom.expressionType]) [])

example : Atom.expressionType = Atom.symbolType ∨ Atom.expressionType = Atom.variableType ∨
    Atom.expressionType = Atom.groundedType ∨ Atom.expressionType = Atom.expressionType :=
  (metatypes _).mp ⟨fCall, .expression _⟩

example : ¬MetaTypeRel fCall Atom.atomType := atom_type_is_not_a_metatype fCall

/-- The argument stage of `(cons-atom x (f))` and of `(decons-atom (f))`. -/
example : InterpretArgsRel program noGrounded [] [.symbol "x", fCall]
    [Atom.atomType, Atom.expressionType] start (argumentPacket [.symbol "x", fCall], start) :=
  (cons_atom_arguments_exact _ _).mpr rfl

example : InterpretArgsRel program noGrounded [] [fCall] [Atom.expressionType] start
    (argumentPacket [fCall], start) :=
  (decons_atom_arguments_exact _).mpr rfl

example : CoreRunRel program noGrounded [] consCall start (.expression [.symbol "x", .symbol "f"], start) :=
  (cons_atom_run_exact _ _).mpr rfl

example : CoreStepRel program noGrounded [] deconsCall start
    (.expression [.symbol "f", .expression []], start) :=
  (decons_atom_step_exact _ _).mpr rfl

example : CoreRunRel program noGrounded [] deconsCall start
    (.expression [.symbol "f", .expression []], start) :=
  (decons_atom_run_exact _ _).mpr rfl

example : CoreStepRel program noGrounded [] consCall start (.expression [.symbol "x", .symbol "f"], start) :=
  (cons_atom_step_exact _ _).mpr rfl

example : embeddedInstruction (.expression [.symbol "car-atom", fCall]) = false ∧
    ¬CoreStepRel program noGrounded [] (.expression [.symbol "car-atom", fCall]) start (.symbol "f", start) :=
  list_operations_are_not_instructions (by simp) _

example : EvalRel program noGrounded [] consCall Atom.undefinedType start
    (.expression [.symbol "x", .symbol "f"], start) :=
  (cons_atom_exact _).mpr rfl

example : EvalRel program noGrounded [] deconsCall Atom.undefinedType start
    (.expression [.symbol "f", .expression []], start) :=
  (decons_atom_exact _).mpr rfl

/-- `(g)` has no known types in the annotated program, so it passes the
`Number` position of `num-arg`, where `(f)` is rejected. -/
example : ApplicabilityRel annotatedProgram (.expression [.symbol "num-arg", gCall]) numberArgType
    Atom.undefinedType Bindings.empty (.success Bindings.empty) :=
  (unknown_argument_passes annotated_g_untyped _ _ _ _ _).mpr rfl

/-- `(g)` passes an `Expression` position as well, by its metatype. -/
example : ApplicabilityRel annotatedProgram (.expression [.symbol "expr-arg", gCall])
    (.expression [.symbol "->", Atom.expressionType, Atom.atomType]) Atom.undefinedType
    Bindings.empty (.success Bindings.empty) :=
  (unknown_argument_passes annotated_g_untyped _ _ _ _ _).mpr rfl

end Instances

end Mettapedia.Languages.MeTTa.HE.Spec.Eval.StructuralArguments
