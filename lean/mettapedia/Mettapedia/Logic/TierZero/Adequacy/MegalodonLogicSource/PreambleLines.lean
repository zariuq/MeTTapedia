module

public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Theories
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Transcriptions
public import Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource.Preamble

/-!
# The lines of the page and the declarations of the preamble

The page writes the connectives and the set theory as operations with equations and theorems. Megalodon's preamble
declares them as names with types, definitions and axioms. This file compares the two line by line, by computation in
the kernel of Lean:

* the operations of the page have the types that the preamble declares for their names (`connectives_dictionary`,
  `egal_dictionary`), and every name that the preamble declares is one of these;
* each equation of the page is the definition that the preamble gives for its operation (`definitions_transcribed`,
  `setLines_transcribed`), and each theorem is the axiom of the preamble with the same name;
* every definition and every axiom of the preamble has a line (`connectives_defined`, `egal_defined`,
  `egal_known`).

The comparison is up to beta and eta, for any sorts in place of the sort parameters.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric (Constructor Parameter)
open Mettapedia.Languages.Megalodon MathdataKernel

variable {more : List (Parametric.Scheme H Constructor)} {rs : List (Parametric.Scheme H ParametricDecode.Rule)}
  {environment : Environment}

/-! ## Names -/

/-- The names of the connectives in the preamble, in the order of the page. -/
def connectiveNames : List Name := ["True", "False", "not", "and", "or", "iff", "eq", "ex"]

/-- The names of the operations of the set theory in the preamble, in the order of the page. -/
def setNames : List Name :=
  ["Eps_i", "In", "Subq", "Empty", "Union", "Power", "Repl", "UnivOf", "TransSet", "Union_closed", "Power_closed",
    "Repl_closed", "ZF_closed"]

/-- The type below the quantifiers in front. -/
def typeBelow : Nat → Tp → Tp
  | n + 1, .all y => typeBelow n y
  | _, y => y

/-- The type of a name, below a quantifier for each parameter of the operation. -/
def declaredType (environment : Environment) (c : Parametric.Scheme H Constructor) (n : Name) : Tp :=
  typeBelow c.names.length (((Head.named n).type? environment).getD .prop)

theorem named_of_type {c : Parametric.Scheme H Constructor} {n : Name}
    (type : (Head.named n).type? environment = some (allTypes c.names.length (declaredType environment c n)))
    (bounded : (declaredType environment c n).plainWellFormed c.names.length = true)
    (sorted : ∀ {d : Nat} (τ : Parameter c.names → Srt d),
      funs id ((c.body.fields.map (Parametric.Field.map (Parametric.Ty.subst τ))).map Parametric.Field.arity)
        (c.body.result.subst τ) = sortAt (chosen τ).reverse (declaredType environment c n)) :
    Named environment c n := ⟨_, type, bounded, sorted⟩

/-- The kernel of Lean compares the type of the operation with the declared one. -/
local macro "same_type" : term =>
  `(named_of_type (by kernel_rfl) (by kernel_rfl) fun _ => by kernel_rfl)

/-- **The connectives of the page are those that the preamble declares**, with the same types. -/
theorem connectives_dictionary : Dictionary connectives (logical ++ []) connectiveNames where
  named := .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <|
    .cons same_type <| .cons same_type <| .cons same_type .nil
  distinct := by decide
  declared := by decide +kernel
  primitives := by kernel_rfl

/-- **The operations of the set theory are those that the preamble declares**, with the same types. -/
theorem egal_dictionary : Dictionary egal (logical ++ setOperations) (connectiveNames ++ setNames) where
  named := .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <|
    .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <|
    .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type <|
    .cons same_type <| .cons same_type <| .cons same_type <| .cons same_type .nil
  distinct := by decide
  declared := by decide +kernel
  primitives := by kernel_rfl

/-! ## Definitions -/

/-- An equation of the page and the body of the definition in the environment: the kernel of Lean computes both normal
forms and the sorts that occur. -/
local macro "definition_line " body:term : term =>
  `(.definition _ _ _ _ _ 10 (by decide) rfl $body (fun _ _ => by kernel_rfl) (fun _ _ => by kernel_rfl)
    fun _ _ plain => ⟨plain_side _ plain (by kernel_rfl), plain_side _ plain (by kernel_rfl)⟩)

/-- The definitions of the connectives in the preamble. -/
def connectiveBodies : List Tm :=
  [Preamble.trueBody, Preamble.falseBody, Preamble.notBody, Preamble.andBody, Preamble.orBody, Preamble.iffBody,
    Preamble.eqBody, Preamble.exBody]

/-- The environment stores the definitions of the connectives. -/
def Defines (environment : Environment) : Prop := ∀ k : Fin 8,
  (Head.named (connectiveNames.getD k "")).body? environment = some (connectiveBodies.getD k blank)

/-- The place of a connective among the operations. -/
def connective (k : Fin 8) : Fin (logical ++ more).length := ⟨k.val, by
  rw [List.length_append]
  exact Nat.lt_of_lt_of_le k.isLt (Nat.le_add_right 8 more.length)⟩

/-- What the equations of `Logic()` define. -/
def definitionLabels : List (Fin (logical ++ more).length ⊕ Name) :=
  [.inl (connective 0), .inl (connective 1), .inl (connective 2), .inl (connective 3), .inl (connective 4),
    .inl (connective 5), .inl (connective 6), .inl (connective 7)]

/-- **The eight equations of the page are the eight definitions of the preamble.** -/
theorem definitions_transcribed {names : List Name} (defines : Defines environment) :
    List.Forall₂ (Transcribes environment (connectiveNames ++ names)) (definitions (more := more) (rs := rs))
      definitionLabels :=
  .cons (definition_line (defines 0 : _ = some Preamble.trueBody)) <|
  .cons (definition_line (defines 1 : _ = some Preamble.falseBody)) <|
  .cons (definition_line (defines 2 : _ = some Preamble.notBody)) <|
  .cons (definition_line (defines 3 : _ = some Preamble.andBody)) <|
  .cons (definition_line (defines 4 : _ = some Preamble.orBody)) <|
  .cons (definition_line (defines 5 : _ = some Preamble.iffBody)) <|
  .cons (definition_line (defines 6 : _ = some Preamble.eqBody)) <|
  .cons (definition_line (defines 7 : _ = some Preamble.exBody)) .nil

theorem connectives_define : Defines connectives := by unfold Defines; decide +kernel
theorem egal_define : Defines egal := by unfold Defines; decide +kernel

/-! ## The set theory -/

/-- A theorem of the page and the axiom of the environment with the name. -/
local macro "axiom_line " statement:term : term =>
  `(.known _ _ _ _ 10 (by decide) (by kernel_rfl : _ = some $statement) (by kernel_rfl) (fun _ _ => by kernel_rfl)
    fun _ _ plain => plain_statement _ plain (by kernel_rfl))

/-- A definition of the set theory. -/
local macro "set_line " body:term : term => `(definition_line (by kernel_rfl : _ = some $body))

/-- What the lines of the set theory state: the definitions of six operations, and thirteen axioms. -/
def setLabels : List (Fin (logical ++ setOperations).length ⊕ Name) :=
  [.inl ⟨10, by decide⟩, .inl ⟨16, by decide⟩, .inl ⟨17, by decide⟩, .inl ⟨18, by decide⟩, .inl ⟨19, by decide⟩,
    .inl ⟨20, by decide⟩, .inr "Eps_i_ax", .inr "func_ext", .inr "prop_ext", .inr "set_ext", .inr "In_ind",
    .inr "EmptyAx", .inr "UnionEq", .inr "PowerEq", .inr "ReplEq", .inr "UnivOf_In", .inr "UnivOf_TransSet",
    .inr "UnivOf_ZF_closed", .inr "UnivOf_Min"]

/-- **The further lines of the set theory are the definitions and the axioms of the preamble.** -/
theorem setLines_transcribed :
    List.Forall₂ (Transcribes egal (connectiveNames ++ setNames)) (setLines (rs := rs)) setLabels :=
  .cons (set_line Preamble.SubqBody) <|
  .cons (set_line Preamble.TransSetBody) <|
  .cons (set_line Preamble.Union_closedBody) <|
  .cons (set_line Preamble.Power_closedBody) <|
  .cons (set_line Preamble.Repl_closedBody) <|
  .cons (set_line Preamble.ZF_closedBody) <|
  .cons (axiom_line Preamble.Eps_i_ax) <|
  .cons (axiom_line Preamble.func_ext) <|
  .cons (axiom_line Preamble.prop_ext) <|
  .cons (axiom_line Preamble.set_ext) <|
  .cons (axiom_line Preamble.In_ind) <|
  .cons (axiom_line Preamble.EmptyAx) <|
  .cons (axiom_line Preamble.UnionEq) <|
  .cons (axiom_line Preamble.PowerEq) <|
  .cons (axiom_line Preamble.ReplEq) <|
  .cons (axiom_line Preamble.UnivOf_In) <|
  .cons (axiom_line Preamble.UnivOf_TransSet) <|
  .cons (axiom_line Preamble.UnivOf_ZF_closed) <|
  .cons (axiom_line Preamble.UnivOf_Min) .nil

/-! ## Nothing is missing -/

/-- Every definition of `connectives` has a line. -/
theorem connectives_defined : ∀ k : Fin (logical ++ []).length,
    ((Head.named (connectiveNames.getD k "")).body? connectives).isSome = true →
      Sum.inl k ∈ definitionLabels (more := []) := by decide +kernel

/-- Every definition of `egal` has a line. -/
theorem egal_defined : ∀ k : Fin (logical ++ setOperations).length,
    ((Head.named ((connectiveNames ++ setNames).getD k "")).body? egal).isSome = true →
      Sum.inl k ∈ definitionLabels ++ setLabels := by decide +kernel

/-- Every axiom of `egal` has a line. -/
theorem egal_known : ∀ t ∈ egal.known, Sum.inr t.name ∈ definitionLabels ++ setLabels := by decide +kernel

/-! ## There and back -/

/-- The next operation: the kernel of Lean computes the normal form of its function, and the sorts that occur. -/
local macro "next_operation" k:ident : tactic =>
  `(tactic| refine Fin.cases (fun _ _ => ⟨⟨10, by kernel_rfl⟩, fun plain => plain_returned _ plain (by kernel_rfl)⟩)
    (fun $k => ?_) $k)

/-- **The function of a connective is its name**, up to eta. -/
theorem connectives_returned : Returned (logical ++ []) connectiveNames := by
  intro k
  iterate 8 next_operation k
  exact k.elim0

/-- **The function of each operation of the set theory is its name**, up to eta. -/
theorem egal_returned : Returned (logical ++ setOperations) (connectiveNames ++ setNames) := by
  intro k
  iterate 21 next_operation k
  exact k.elim0

end Mettapedia.Logic.TierZero.Adequacy.MegalodonLogicSource
