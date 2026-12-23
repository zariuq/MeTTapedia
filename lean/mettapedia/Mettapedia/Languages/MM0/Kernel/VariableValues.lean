module

public import Mettapedia.Languages.MM0.Kernel.Conversion
public import Mettapedia.Languages.MM0.Kernel.TheoryInvariant

/-!
# Expressions that unfold to a variable

Some expressions are another way to write a variable. With `def first (a b: s): s = $ a $;` the expression `first x y`
unfolds to `x`. `Preterm.variableOf` computes this variable from a table that says which of its arguments a defined term
stands for.

* An admitted theory has such a table (`Theory.Runs.projections`). No definition stands for one of its dummy variables,
  because the free variables of its body are declared.
* Conversion does not change the variable of an expression (`Converts.variableOf_eq`). So variables that convert into
  each other are equal (`Theory.Runs.variable_eq`).

The admission of definitions is needed: if a constant is defined as its own dummy variable, all variables of this sort
convert into each other (`VariableValueExamples.variables_convert`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MM0.Kernel

namespace Preterm

/-- **The variable that an expression unfolds to**, if there is one. The term `f` stands for its argument number
`stands f`, and `values` are the variables of the arguments to which the expression is applied. -/
def variableOf (stands : Nat → Option Nat) : Preterm → List (Option Nat) → Option Nat
  | .var index, _ => some index
  | .term symbol, values => (stands symbol).bind fun position => values[position]?.join
  | .app function argument, values => variableOf stands function (variableOf stands argument [] :: values)

variable {stands : Nat → Option Nat} {signature : TermSignature} {context remaining : Context} {sort : Nat}

theorem variableOf_applyArgs (function : Preterm) (arguments : List Preterm) (values : List (Option Nat)) :
    variableOf stands (applyArgs function arguments) values =
      variableOf stands function (arguments.map (variableOf stands · []) ++ values) := by
  induction arguments generalizing function with
  | nil => rfl
  | cons argument arguments ih => exact ih (.app function argument)

/-- Only the declared terms matter. -/
theorem HasType.variableOf_congr {stands' : Nat → Option Nat} {source : Preterm}
    (typed : HasType signature context source remaining sort)
    (agree : ∀ symbol declaration, signature symbol = some declaration → stands' symbol = stands symbol) :
    ∀ values, source.variableOf stands' values = source.variableOf stands values := by
  induction typed with
  | var _ => exact fun _ => rfl
  | term known => exact fun values => congrArg (Option.bind · fun position => values[position]?.join) (agree _ _ known)
  | bound _ _ ih => exact fun values => ih (_ :: values)
  | @regular function argument _ _ _ _ _ _ ihFunction ihArgument =>
    exact fun values => (ihFunction (_ :: values)).trans
      (congrArg (fun value => function.variableOf stands (value :: values)) (ihArgument []))

/-- The variable that takes the place of a variable in a substitution. -/
def replaced (stands : Nat → Option Nat) (substitution : Substitution) (value : Option Nat) : Option Nat :=
  value.bind fun index => (substitution index).bind (variableOf stands · [])

/-- **The variable of an instance** is the one that takes the place of the variable of the expression. -/
theorem Substitutes.variableOf_eq {substitution : Substitution} {source result : Preterm}
    (substituted : Substitutes substitution source result) (typed : HasType signature context source remaining sort) :
    ∀ values : List (Option Nat), values.length = remaining.length →
      result.variableOf stands (values.map (replaced stands substitution)) =
        replaced stands substitution (source.variableOf stands values) := by
  induction typed generalizing result with
  | var _ =>
    intro values length
    obtain rfl := List.length_eq_zero_iff.mp length
    cases substituted with
    | var found => simp [variableOf, replaced, found]
  | @term symbol _ _ =>
    intro values _
    cases substituted
    cases stood : stands symbol with
    | none => simp [variableOf, replaced, stood]
    | some position =>
      cases value : values[position]? with
      | none => simp [variableOf, replaced, stood, value]
      | some value => simp [variableOf, stood, value]
  | @bound _ index _ _ _ _ _ ih =>
    intro values length
    cases substituted with
    | @app _ _ function' argument' head tail =>
      cases tail with
      | var found =>
        have here : replaced stands substitution (some index) = argument'.variableOf stands [] := by
          simp [replaced, found]
        exact (congrArg (fun value => function'.variableOf stands (value :: values.map (replaced stands substitution)))
          here.symm).trans (ih head (some index :: values) (congrArg (· + 1) length))
  | @regular _ argument _ _ _ _ _ _ ihFunction ihArgument =>
    intro values length
    cases substituted with
    | @app _ _ function' argument' head tail =>
      exact (congrArg (fun value => function'.variableOf stands (value :: values.map (replaced stands substitution)))
        (ihArgument tail [] rfl)).trans
          (ihFunction head (argument.variableOf stands [] :: values) (congrArg (· + 1) length))

end Preterm

/-! ## Tables of projections -/

/-- The variable `index` is declared. If it is bound, it is in `free`, and if it is regular, the variables on which it
depends are. -/
inductive Marked (context : Context) (index : Nat) (free : Finset Nat) : Prop where
  | bound {sort : Nat} : context[index]? = some (.bound sort) → index ∈ free → Marked context index free
  | regular {sort : Nat} {dependencies : Finset Nat} : context[index]? = some (.regular sort dependencies) →
      dependencies ⊆ free → Marked context index free

theorem Marked.lt {context : Context} {index : Nat} {free : Finset Nat} (marked : Marked context index free) :
    index < context.length := by
  cases marked with
  | bound known _ => exact (List.getElem?_eq_some_iff.mp known).1
  | regular known _ => exact (List.getElem?_eq_some_iff.mp known).1

theorem Marked.mono {context : Context} {index : Nat} {free more : Finset Nat} (marked : Marked context index free)
    (inside : free ⊆ more) : Marked context index more := by
  cases marked with
  | bound known member => exact .bound known (inside member)
  | regular known member => exact .regular known (member.trans inside)

/-- **A table that says which argument each defined term stands for.** The body of a definition unfolds to a variable
exactly when the defined term stands for an argument, and then to this argument. -/
structure Projections (signature : TermSignature) (definitions : Definition.Signature) (stands : Nat → Option Nat) :
    Prop where
  body : ∀ symbol body, definitions symbol = some body →
    (∃ context sort, Preterm.HasType signature context body.expression [] sort) ∧
      body.expression.variableOf stands [] = stands symbol
  position : ∀ symbol declaration position, signature symbol = some declaration → stands symbol = some position →
    Marked declaration.arguments position declaration.dependencies
  undeclared : ∀ symbol, signature symbol = none → stands symbol = none

section
variable {signature : TermSignature} {definitions : Definition.Signature} {stands : Nat → Option Nat}
  {context : Context}

/-- Unfolding a definition does not change the variable of an expression. -/
theorem Projections.unfolds (table : Projections signature definitions stands) {symbol : Nat} {arguments : List Preterm}
    {images : List Nat} {result : Preterm}
    (unfolded : Definition.Unfolds signature definitions context symbol arguments images result) :
    (Preterm.applyArgs (.term symbol) arguments).variableOf stands [] = result.variableOf stands [] := by
  cases unfolded with
  | @intro declaration body _ known defined fits _ substituted =>
    obtain ⟨⟨_, _, typed⟩, stood⟩ := table.body symbol body defined
    have read := substituted.variableOf_eq (stands := stands) typed [] rfl
    rw [List.map_nil, stood] at read
    rw [read, Preterm.variableOf_applyArgs, List.append_nil]
    cases here : stands symbol with
    | none => simp [Preterm.variableOf, Preterm.replaced, here]
    | some position =>
      have inside : position < arguments.length :=
        lt_of_lt_of_eq (table.position symbol declaration position known here).lt fits.length_eq.symm
      simp [Preterm.variableOf, Preterm.replaced, here, Substitution.ofList, Definition.substitutionValues,
        List.getElem?_append_left inside, inside]

/-- **Conversion does not change the variable of an expression.** -/
theorem Converts.variableOf_eq (table : Projections signature definitions stands) {left right : Preterm} {sort : Nat}
    (converts : Converts signature definitions context left right sort) :
    left.variableOf stands [] = right.variableOf stands [] := by
  induction converts using Converts.rec (motive_2 := fun lefts rights _ _ =>
    lefts.map (Preterm.variableOf stands · []) = rights.map (Preterm.variableOf stands · [])) with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ before after => exact before.trans after
  | congruence _ _ ih => rw [Preterm.variableOf_applyArgs, Preterm.variableOf_applyArgs, ih]
  | unfold _ unfolded _ => exact table.unfolds unfolded
  | nil => rfl
  | cons _ _ _ _ head tail => exact congrArg₂ List.cons head tail

/-- **Variables that convert into each other are equal.** -/
theorem Converts.variable_eq (table : Projections signature definitions stands) {index index' sort : Nat}
    (converts : Converts signature definitions context (.var index) (.var index') sort) : index = index' :=
  Option.some.inj (converts.variableOf_eq table)

end

/-! ## Free variables -/

/-- What a regular argument contributes to the free variables of an application. -/
theorem FreeVariables.Contributions.regular_argument {target formals formal : Context} {arguments : List Preterm}
    {freeSets : List (Finset Nat)} {result : Finset Nat}
    (contributed : Contributions target formals arguments formal freeSets result) :
    ∀ {position sort : Nat} {dependencies free : Finset Nat}, formal[position]? = some (.regular sort dependencies) →
      freeSets[position]? = some free →
        ∃ bound, Images target formals arguments dependencies bound ∧ free \ bound ⊆ result := by
  induction contributed with
  | nil => exact fun impossible => nomatch impossible
  | bound _ ih =>
    intro position sort dependencies free binder set
    cases position with
    | zero => cases binder
    | succ position => exact ih binder set
  | regular images _ ih =>
    intro position sort dependencies free binder set
    cases position with
    | zero =>
      cases binder
      cases set
      exact ⟨_, images, Finset.subset_union_left⟩
    | succ position =>
      obtain ⟨bound, images, inside⟩ := ih binder set
      exact ⟨bound, images, inside.trans Finset.subset_union_right⟩

/-- **If an expression unfolds to a variable, this variable is declared.** If it is bound, it is free in the expression,
and if it is regular, the variables on which it depends are. -/
theorem Preterm.FreeSpine.marked {signature : TermSignature} {context : Context} {stands : Nat → Option Nat}
    (positions : ∀ symbol declaration position, signature symbol = some declaration → stands symbol = some position →
      Marked declaration.arguments position declaration.dependencies)
    {source : Preterm} {arguments : List Preterm} {freeSets : List (Finset Nat)} {result : Finset Nat}
    (free : FreeSpine signature context source arguments freeSets result) :
    (∀ (position : Nat) (argument : Preterm) (set : Finset Nat), arguments[position]? = some argument →
      freeSets[position]? = some set → ∀ index, argument.variableOf stands [] = some index →
        Marked context index set) →
    ∀ index, source.variableOf stands (arguments.map (variableOf stands · [])) = some index →
      Marked context index result := by
  induction free with
  | var supported =>
    intro _ index same
    obtain rfl := Option.some.inj same
    cases supported with
    | bound known => exact .bound known (Finset.mem_singleton_self _)
    | regular known => exact .regular known (Finset.Subset.refl _)
  | app _ _ ihArgument ihFunction =>
    intro values index same
    refine ihFunction (fun position argument set argumentAt setAt => ?_) index same
    cases position with
    | zero =>
      cases argumentAt
      cases setAt
      exact ihArgument fun _ _ _ impossible => nomatch impossible
    | succ position => exact values position argument set argumentAt setAt
  | @term symbol declaration arguments freeSets contributed returned known fits contributions images =>
    intro values index same
    obtain ⟨position, stood, same⟩ := Option.bind_eq_some_iff.mp same
    have value := Option.join_eq_some_iff.mp same
    rw [List.getElem?_map] at value
    obtain ⟨argument, argumentAt, value⟩ := Option.map_eq_some_iff.mp value
    have mark := positions symbol declaration position known stood
    have setInside : position < freeSets.length := lt_of_lt_of_eq mark.lt contributions.length_eq.symm
    have marked := values position argument _ argumentAt (List.getElem?_eq_getElem setInside) index value
    cases mark with
    | bound formal member =>
      obtain ⟨image, imageOf⟩ := images.defined position member
      cases imageOf with
      | intro formalAt argumentIs target =>
        obtain rfl := Option.some.inj (argumentAt.symm.trans argumentIs)
        obtain rfl := Option.some.inj value
        exact .bound target
          (Finset.mem_union_right _ ((images.members _).mpr ⟨position, member, .intro formalAt argumentIs target⟩))
    | regular formal members =>
      obtain ⟨bound, boundImages, contributes⟩ :=
        contributions.regular_argument formal (List.getElem?_eq_getElem setInside)
      refine marked.mono fun x member => ?_
      by_cases removed : x ∈ bound
      · obtain ⟨place, inside, image⟩ := (boundImages.members x).mp removed
        exact Finset.mem_union_right _ ((images.members x).mpr ⟨place, members inside, image⟩)
      · exact Finset.mem_union_left _ (contributes (Finset.mem_sdiff.mpr ⟨member, removed⟩))

/-! ## Admitted theories -/

namespace Theory

private theorem lookup_cons {α : Type} {entries : List (Nat × α)} {index queried : Nat} {entry value : α}
    (found : ((index, entry) :: entries).lookup queried = some value) :
    queried = index ∧ value = entry ∨ entries.lookup queried = some value := by
  rw [List.lookup_cons] at found
  split at found
  · exact .inl ⟨eq_of_beq ‹_›, (Option.some.inj found).symm⟩
  · exact .inr found

private theorem lookup_cons_none {α : Type} {entries : List (Nat × α)} {index queried : Nat} {entry : α}
    (absent : ((index, entry) :: entries).lookup queried = none) :
    queried ≠ index ∧ entries.lookup queried = none := by
  rw [List.lookup_cons] at absent
  split at absent
  · cases absent
  · exact ⟨fun same => by simp_all, absent⟩

/-- An admission preserves the existence of a table of projections. -/
theorem Step.projections {before after : Theory} {admission : Admission} (step : Step before admission after)
    (valid : before.WellFormed)
    (table : ∃ stands, Projections before.termSignature before.definitionSignature stands) :
    ∃ stands, Projections after.termSignature after.definitionSignature stands := by
  have grows := step.extends
  obtain ⟨stands, table⟩ := table
  cases step with
  | intro authorized =>
    cases authorized with
    | sort _ => exact ⟨stands, table⟩
    | axiomDecl _ _ => exact ⟨stands, table⟩
    | theoremDecl _ _ _ _ => exact ⟨stands, table⟩
    | @term index declaration fresh _ =>
      refine ⟨stands, fun symbol body found => ?_, fun symbol known position found stood => ?_, fun symbol absent => ?_⟩
      · obtain ⟨⟨context, sort, typed⟩, same⟩ := table.body symbol body found
        exact ⟨⟨context, sort, typed.extendSignature grows.terms⟩, same⟩
      · rcases lookup_cons found with ⟨rfl, _⟩ | old
        · exact nomatch stood.symm.trans (table.undeclared symbol fresh)
        · exact table.position symbol known position old stood
      · exact table.undeclared symbol (lookup_cons_none absent).2
    | @definition index declaration body fresh _ formed admitted =>
      let stands' : Nat → Option Nat := fun symbol =>
        if symbol = index then body.expression.variableOf stands [] else stands symbol
      have here : stands' index = body.expression.variableOf stands [] := ite_eq_left rfl
      have agree : ∀ symbol known, before.termSignature symbol = some known → stands' symbol = stands symbol :=
        fun symbol known found => ite_eq_right fun same => nomatch (same ▸ found).symm.trans fresh
      refine ⟨stands', fun symbol body' found => ?_, fun symbol known position found stood => ?_,
        fun symbol absent => ?_⟩
      · rcases lookup_cons found with ⟨rfl, rfl⟩ | old
        · exact ⟨⟨_, _, admitted.typed.extendSignature grows.terms⟩,
            (admitted.typed.variableOf_congr agree []).trans here.symm⟩
        · obtain ⟨⟨context, sort, typed⟩, same⟩ := table.body symbol body' old
          obtain ⟨known, declared, _⟩ := valid.definitions symbol body' old
          exact ⟨⟨context, sort, typed.extendSignature grows.terms⟩,
            (typed.variableOf_congr agree []).trans (same.trans (agree symbol known declared).symm)⟩
      · rcases lookup_cons found with ⟨rfl, rfl⟩ | old
        · obtain ⟨free, freeVars, inside⟩ := admitted.free
          have marked := freeVars.marked table.position (fun _ _ _ impossible => nomatch impossible) position
            (here.symm.trans stood)
          cases marked with
          | bound _ member =>
            obtain ⟨_, formal⟩ := formed.dependencies position (inside member)
            exact .bound formal (inside member)
          | regular found members =>
            rw [Definition.Body.context, List.getElem?_append] at found
            split at found
            · exact .regular found (members.trans inside)
            · rw [List.getElem?_map] at found
              obtain ⟨_, _, impossible⟩ := Option.map_eq_some_iff.mp found
              cases impossible
        · exact table.position symbol known position old ((agree symbol known old).symm.trans stood)
      · obtain ⟨other, old⟩ := lookup_cons_none absent
        exact (ite_eq_right other).trans (table.undeclared symbol old)

theorem empty_projections :
    ∃ stands, Projections ({} : Theory).termSignature ({} : Theory).definitionSignature stands :=
  ⟨fun _ => none, fun _ _ found => (nomatch found), fun _ _ _ found => (nomatch found), fun _ _ => rfl⟩

/-- **An admitted theory has a table of projections.** -/
theorem Runs.projections {before after : Theory} {admissions : List Admission} (runs : Runs before admissions after)
    (valid : before.WellFormed)
    (table : ∃ stands, Projections before.termSignature before.definitionSignature stands) :
    ∃ stands, Projections after.termSignature after.definitionSignature stands := by
  induction runs with
  | nil _ => exact table
  | cons step _ ih => exact ih (step.wellFormed valid) (step.projections valid table)

/-- **In an admitted theory, variables that convert into each other are equal.** -/
theorem Runs.variable_eq {theory : Theory} {admissions : List Admission} (runs : Runs {} admissions theory)
    {context : Context} {index index' sort : Nat}
    (converts : Converts theory.termSignature theory.definitionSignature context (.var index) (.var index') sort) :
    index = index' := by
  obtain ⟨_, table⟩ := runs.projections empty_wellFormed empty_projections
  exact converts.variable_eq table

end Theory

/-! ## Examples -/

namespace VariableValueExamples

/-- Two variables of the sort 0. -/
def context : Context := [.bound 0, .bound 0]

/-- A table with one entry, number 0. -/
def only {α : Type} (entry : α) : Nat → Option α
  | 0 => some entry
  | _ + 1 => none

/-- `def first (a b: s): s = $ a $;`. -/
def first : TermDecl := ⟨[.regular 0 ∅, .regular 0 ∅], 0, ∅⟩

/-- `first` stands for its argument number 0. -/
theorem first_projections : Projections (only first) (only ⟨[], .var 0⟩) (only 0) where
  body symbol body found := by
    cases symbol with
    | zero =>
      cases found
      exact ⟨⟨[.regular 0 ∅], 0, .var (binder := .regular 0 ∅) rfl⟩, rfl⟩
    | succ _ => cases found
  position symbol declaration position known stood := by
    cases symbol with
    | zero =>
      cases known
      cases stood
      exact .regular rfl (Finset.Subset.refl _)
    | succ _ => cases known
  undeclared symbol absent := by
    cases symbol with
    | zero => cases absent
    | succ _ => rfl

/-- So `first x y` is another way to write `x`. -/
theorem first_variable (x y : Nat) :
    (Preterm.applyArgs (.term 0) [.var x, .var y]).variableOf (only 0) [] = some x := rfl

/-- A constant of the sort 0, -/
def undetermined : TermDecl := ⟨[], 0, ∅⟩

/-- defined as its own dummy variable: `def undetermined {.x: s}: s = $ x $;`. -/
def ownDummy : Definition.Body := ⟨[0], .var 0⟩

/-- It unfolds to every variable of its sort. -/
theorem undetermined_converts {index : Nat} (known : context[index]? = some (.bound 0)) :
    Converts (only undetermined) (only ownDummy) context (.term 0) (.var index) 0 :=
  .unfold (symbol := 0) (declaration := undetermined) (arguments := []) (images := [index]) rfl
    (.intro (declaration := undetermined) (body := ownDummy) rfl rfl .nil
      (.cons known (fun _ member => absurd member List.not_mem_nil) (.nil _)) (.var rfl))
    (.var (binder := .bound 0) known)

/-- **So two different variables convert into each other.** -/
theorem variables_convert : Converts (only undetermined) (only ownDummy) context (.var 0) (.var 1) 0 :=
  .trans (.symm (undetermined_converts rfl)) (undetermined_converts rfl)

/-- MM0 refuses this definition, because its body has a free variable that is not declared. -/
theorem undetermined_not_admitted (sorts : SortSignature) :
    ¬ Definition.AdmissibleBody sorts (only undetermined) undetermined ownDummy := by
  intro admitted
  obtain ⟨free, freeVars, inside⟩ := admitted.free
  have marked := freeVars.marked (stands := fun _ => none) (fun _ _ _ _ impossible => nomatch impossible)
    (fun _ _ _ impossible => nomatch impossible) 0 rfl
  cases marked with
  | bound _ member => exact absurd (inside member) (Finset.notMem_empty 0)
  | regular known _ => cases known

end VariableValueExamples

end Mettapedia.Languages.MM0.Kernel
