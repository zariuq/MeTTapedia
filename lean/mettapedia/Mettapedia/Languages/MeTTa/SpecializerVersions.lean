module

public import Mettapedia.Languages.MeTTa.EquationKernel.Judgment
public import Mathlib.Data.Set.Card

/-!
# Versions of equations at known arguments

A call may write an atom where the equation it uses has a parameter: `(app inc 5)` writes the name `inc`
at the parameter `$f` of `(= (app $f $x) ($f $x))`.  The version of the equation for such calls is its
right side with the atom written in, `(inc $x)`.  The calls in that text name atoms in their turn, so a
call there may use a version as well.

A program with versions keeps with each application the version it uses, if any (`Versioned`).  A step at
an application that uses a version puts the version's right side there, any other step the equation's own.
What is proved, for equations as pairs of atoms (`Program`; `ofSpace` reads them from the atoms `(= l r)`
of a space) and steps at any place of an atom:

* `instance_law`: at a call that has the known atoms at their places, the instance of the version's right
  side is the instance of the equation's.
* `Versions.next_exact`: from an atom whose versions are the right ones (`Sound`), a program with versions
  has the same steps as the program, each at the same place, by the same equation, with the same values;
  `Versions.next_sound`: the versions stay the right ones.
* `Versions.answers_eq`: so the runs that end in an answer are the same runs, and each answer is found as
  often (`Versions.multiplicity_eq`).
* `call_and_version_answers`: a call and its version, with the known atoms written in, have the same
  answers.  Here the texts are made by writing the known atoms in and by naming, at each call of the
  result, a version for its arguments as they are written.  Which calls get one is free, so the choice of
  the parameters worth a version (`SpecializerRelevance`) changes no answer.
* `named_call_answers`: this for every program whose equations are for applications and the names that its
  calls write, whichever parameters are worth a version.
* `space_answers_iff`: for the equations of a space, those answers are the atoms that `Reaches` leads to
  and `Step` leaves.

The two conditions on a known atom are that it is closed and that no equation applies in it.  A name has
both where every equation is for an application (`Program.inert_symbol`).  Soundness of the start is
needed: `wrong_version_differs` uses the version for `inc` at a call with `dec`.

The variables of the atom that takes the steps are constants, as in `Step`: a call binds none of them.
Which step a run may take next is a parameter (`Program.admits`), a condition on the atom as it is
written.  Orders of evaluation and declared types can be stated so; this module fixes none, and it says
nothing of a runtime that compiles versions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpecializerVersions

open Mettapedia.Languages.MeTTa.OSLFCore (Atom Atomspace GroundedValue)
open Mettapedia.Languages.MeTTa.SubstitutionAlgebra
open Mettapedia.Languages.MeTTa.EquationKernel (subatom? replaceAt? subst_expression Step Reaches)

universe u v

/-! ## Equations and their steps -/

/-- One use of an equation: the place in the atom, the equation, and the values of its variables. -/
structure Label (Index : Type u) where
  path : List Nat
  equation : Index
  values : Subst

/-- Equations, and which of their steps a run may take next from an atom.  The index is any type: the
stored copies of a space's equations (`ofSpace`), or an operation's, one closed equation for each list of
arguments. -/
structure Program where
  Index : Type u
  left : Index → Atom
  right : Index → Atom
  admits : Atom → Label Index → Bool

/-- The atom after the step LABEL names, or none where the atom has no such step. -/
def Program.next (program : Program.{u}) (label : Label program.Index) (atom : Atom) : Option Atom :=
  if program.admits atom label = true ∧
      subatom? atom label.path = some (subst label.values (program.left label.equation)) then
    replaceAt? atom label.path (subst label.values (program.right label.equation))
  else none

/-- No equation applies to the atom or inside it. -/
def Program.Inert (program : Program.{u}) (atom : Atom) : Prop :=
  ∀ path equation values, subatom? atom path ≠ some (subst values (program.left equation))

theorem Program.Inert.next {program : Program.{u}} {atom : Atom} (inert : program.Inert atom)
    (label : Label program.Index) : program.next label atom = none := by
  rw [Program.next, ite_eq_right fun applies => inert _ _ _ applies.2]

/-- In an application of inert items only the application itself takes a step. -/
theorem Program.next_of_inert_items {program : Program.{u}} {items : List Atom} {after : Atom}
    (inert : ∀ item ∈ items, program.Inert item) {label : Label program.Index}
    (step : program.next label (.expression items) = some after) :
    .expression items = subst label.values (program.left label.equation) ∧
      after = subst label.values (program.right label.equation) := by
  obtain ⟨path, equation, values⟩ := label
  unfold Program.next at step
  split at step
  · rename_i applies
    cases path with
    | nil =>
        exact ⟨by simpa [subatom?] using applies.2, by simpa [replaceAt?] using step.symm⟩
    | cons index path =>
        have found := applies.2
        simp only [subatom?] at found
        split at found
        · rename_i item isItem
          exact absurd found (inert item (List.mem_of_getElem? isItem) path equation values)
        · cases found
  · cases step

/-- Where every equation is for an application, a name is inert. -/
theorem Program.inert_symbol {program : Program.{u}}
    (applications : ∀ equation, ∃ items, program.left equation = .expression items) (name : String) :
    program.Inert (.symbol name) := by
  intro path equation values
  obtain ⟨items, left⟩ := applications equation
  cases path with
  | nil => simp [subatom?, left, subst]
  | cons index path => simp [subatom?]

theorem subatom?_place (items : List Atom) (place : Nat) :
    subatom? (.expression items) [place] = items[place]? := by
  simp only [subatom?]
  split <;> simp_all

theorem subatom?_subst (values : Subst) {atom part : Atom} {path : List Nat}
    (found : subatom? atom path = some part) :
    subatom? (subst values atom) path = some (subst values part) := by
  induction path generalizing atom with
  | nil => simpa [subatom?] using congrArg (Option.map (subst values)) found
  | cons index path ih =>
      cases atom with
      | expression items =>
          simp only [subatom?] at found
          split at found
          · rename_i item isItem
            simp only [subst_expression, subatom?, List.getElem?_map, isItem, Option.map_some]
            exact ih found
          · cases found
      | symbol name => cases found
      | var name => cases found
      | grounded value => cases found

/-! ## The version of one equation -/

/-- The call has the known atoms at their places (place 0 is the operation). -/
def Agrees (known : Nat → Option Atom) (call : Atom) : Prop :=
  ∀ place atom, known place = some atom → subatom? call [place] = some atom

/-- The known atoms, as values of the parameters that stand at their places in an equation's left side. -/
def given (known : Nat → Option Atom) (left : Atom) : Subst := fun name =>
  match left with
  | .expression formals =>
      (List.range formals.length).findSome? fun place =>
        if formals[place]? = some (.var name) then known place else none
  | _ => none

theorem given_spec {known : Nat → Option Atom} {left atom : Atom} {name : Var}
    (value : given known left name = some atom) :
    ∃ place, known place = some atom ∧ subatom? left [place] = some (.var name) := by
  cases left with
  | expression formals =>
      obtain ⟨place, _, found⟩ := List.exists_of_findSome?_eq_some value
      split at found
      · rename_i formal
        exact ⟨place, found, by rw [subatom?_place, formal]⟩
      · cases found
  | symbol name => cases value
  | var name => cases value
  | grounded value => cases value

/-- An equation's right side with the known atoms written in. -/
def written (known : Nat → Option Atom) (left right : Atom) : Atom := subst (given known left) right

@[simp] theorem written_nothing (left right : Atom) : written (fun _ => none) left right = right := by
  have silent : given (fun _ => none) left = empty := by
    funext name
    cases value : given (fun _ => none) left name with
    | none => rfl
    | some atom =>
        obtain ⟨_, isKnown, _⟩ := given_spec value
        cases isKnown
  rw [written, silent, subst_empty]

/-- At a call with the known atoms at their places, the text with the atoms written in has the instance
that the equation's right side has. -/
theorem instance_law {known : Nat → Option Atom}
    (closed : ∀ place atom, known place = some atom → vars atom = [])
    {left : Atom} {values : Subst} (agrees : Agrees known (subst values left)) (right : Atom) :
    subst values (written known left right) = subst values right := by
  rw [written, subst_subst]
  refine (subst_eq_iff_on_vars _ _ right).mpr fun name _ => ?_
  cases value : given known left name with
  | none => simp [subst, comp, value]
  | some atom =>
      obtain ⟨place, isKnown, formal⟩ := given_spec value
      have same : subst values (.var name) = atom :=
        Option.some.inj ((subatom?_subst values formal).symm.trans (agrees place atom isKnown))
      rw [same]
      simp [subst, comp, value, subst_of_vars_eq_nil values atom (closed place atom isKnown)]

/-- The same for a let that gives a variable a closed atom: its scope with the atom written in, at any
values, is the scope at those values and the variable's. -/
theorem scope_law (values : Subst) (name : Var) {atom : Atom} (closed : vars atom = []) (scope : Atom) :
    subst values (subst (Insertion.single name atom) scope) =
      subst (fun other => if other = name then some atom else values other) scope := by
  rw [subst_subst]
  congr 1
  funext other
  by_cases same : other = name
  · simp [comp, Insertion.single, same, subst_of_vars_eq_nil values atom closed]
  · simp [comp, Insertion.single, same]

/-! ## Atoms whose applications use versions -/

/-- An atom with, at each application, the version it uses, if any. -/
inductive Versioned (Version : Type v) where
  | symbol (name : String)
  | var (name : Var)
  | grounded (value : GroundedValue)
  | expression (version : Option Version) (items : List (Versioned Version))

namespace Versioned

variable {Version : Type v}

@[elab_as_elim]
theorem induction {motive : Versioned Version → Prop}
    (symbol : ∀ name, motive (.symbol name)) (var : ∀ name, motive (.var name))
    (grounded : ∀ value, motive (.grounded value))
    (expression : ∀ version items, (∀ item ∈ items, motive item) → motive (.expression version items))
    (atom : Versioned Version) : motive atom := by
  induction atom using Versioned.rec (motive_2 := fun items => ∀ item ∈ items, motive item) with
  | symbol name => exact symbol name
  | var name => exact var name
  | grounded value => exact grounded value
  | expression version items ih => exact expression version items ih
  | nil => rename_i item member; cases member
  | cons first rest head tail =>
      rename_i item member
      rcases List.mem_cons.mp member with rfl | later
      · exact head
      · exact tail item later

/-- The version that an application uses. -/
def version : Versioned Version → Option Version
  | .expression version _ => version
  | _ => none

/-- The atom as it is written, without versions. -/
def erase : Versioned Version → Atom
  | .symbol name => .symbol name
  | .var name => .var name
  | .grounded value => .grounded value
  | .expression _ items => .expression (eraseList items)
where
  eraseList : List (Versioned Version) → List Atom
    | [] => []
    | item :: items => erase item :: eraseList items

theorem eraseList_eq_map : ∀ items : List (Versioned Version), erase.eraseList items = items.map erase
  | [] => rfl
  | item :: items => by simp only [erase.eraseList, List.map_cons, eraseList_eq_map items]

@[simp] theorem erase_expression (version : Option Version) (items : List (Versioned Version)) :
    erase (.expression version items) = .expression (items.map erase) := by
  simp only [erase, eraseList_eq_map]

/-- A text whose applications use the versions that CHOOSE names for their items as they are written. -/
def annotate (choose : List Atom → Option Version) : Atom → Versioned Version
  | .symbol name => .symbol name
  | .var name => .var name
  | .grounded value => .grounded value
  | .expression items => .expression (choose items) (annotateList items)
where
  annotateList : List Atom → List (Versioned Version)
    | [] => []
    | item :: items => annotate choose item :: annotateList items

theorem annotateList_eq_map (choose : List Atom → Option Version) :
    ∀ items : List Atom, annotate.annotateList choose items = items.map (annotate choose)
  | [] => rfl
  | item :: items => by simp only [annotate.annotateList, List.map_cons, annotateList_eq_map choose items]

theorem annotate_expression (choose : List Atom → Option Version) (items : List Atom) :
    annotate choose (.expression items) = .expression (choose items) (items.map (annotate choose)) := by
  simp only [annotate, annotateList_eq_map]

@[simp] theorem erase_annotate (choose : List Atom → Option Version) (atom : Atom) :
    erase (annotate choose atom) = atom := by
  induction atom using Atom.rec
      (motive_2 := fun items => (items.map (annotate choose)).map erase = items) with
  | symbol name => rfl
  | var name => rfl
  | grounded value => rfl
  | expression items ih => rw [annotate_expression, erase_expression, ih]
  | nil => rfl
  | cons first rest head tail => simp only [List.map_cons, head, tail]

/-- An atom as it is written: no application uses a version. -/
abbrev plain (atom : Atom) : Versioned Version := annotate (fun _ => none) atom

/-- A text at the values of its variables.  A value is an atom as it is written: a run that comes to an
application in it uses the equations as they are. -/
def plant (values : Subst) : Versioned Version → Versioned Version
  | .symbol name => .symbol name
  | .var name => plain ((values name).getD (.var name))
  | .grounded value => .grounded value
  | .expression version items => .expression version (plantList items)
where
  plantList : List (Versioned Version) → List (Versioned Version)
    | [] => []
    | item :: items => plant values item :: plantList items

theorem plantList_eq_map (values : Subst) :
    ∀ items : List (Versioned Version), plant.plantList values items = items.map (plant values)
  | [] => rfl
  | item :: items => by simp only [plant.plantList, List.map_cons, plantList_eq_map values items]

@[simp] theorem plant_expression (values : Subst) (version : Option Version)
    (items : List (Versioned Version)) :
    plant values (.expression version items) = .expression version (items.map (plant values)) := by
  simp only [plant, plantList_eq_map]

@[simp] theorem erase_plant (values : Subst) (atom : Versioned Version) :
    erase (plant values atom) = subst values (erase atom) := by
  induction atom using Versioned.induction with
  | symbol name => rfl
  | var name => simp [plant, erase, subst]
  | grounded value => rfl
  | expression version items ih =>
      simp only [plant_expression, erase_expression, subst_expression, List.map_map]
      exact congrArg Atom.expression (List.map_congr_left fun item member => ih item member)

/-- The part at a path, with its versions. -/
def part? : Versioned Version → List Nat → Option (Versioned Version)
  | atom, [] => some atom
  | .expression _ items, index :: path =>
      match items[index]? with
      | some item => part? item path
      | none => none
  | _, _ :: _ => none

/-- Replace the part at a path; every other application keeps its version. -/
def replace? : Versioned Version → List Nat → Versioned Version → Option (Versioned Version)
  | _, [], replacement => some replacement
  | .expression version items, index :: path, replacement =>
      match items[index]? with
      | some item => (replace? item path replacement).map
          (fun replaced => .expression version (items.set index replaced))
      | none => none
  | _, _ :: _, _ => none

theorem erase_part? (atom : Versioned Version) (path : List Nat) :
    subatom? atom.erase path = (atom.part? path).map erase := by
  induction path generalizing atom with
  | nil => cases atom <;> rfl
  | cons index path ih =>
      cases atom with
      | expression version items =>
          simp only [erase_expression, subatom?, part?, List.getElem?_map]
          cases items[index]? with
          | none => rfl
          | some item => exact ih item
      | symbol name => rfl
      | var name => rfl
      | grounded value => rfl

theorem erase_replace? (atom replacement : Versioned Version) (path : List Nat) :
    replaceAt? atom.erase path replacement.erase = (atom.replace? path replacement).map erase := by
  induction path generalizing atom with
  | nil => cases atom <;> rfl
  | cons index path ih =>
      cases atom with
      | expression version items =>
          simp only [erase_expression, replaceAt?, replace?, List.getElem?_map]
          cases items[index]? with
          | none => rfl
          | some item =>
              simp only [Option.map_some, ih item, Option.map_map]
              congr 1
              funext replaced
              simp [List.map_set]
      | symbol name => rfl
      | var name => rfl
      | grounded value => rfl

end Versioned

open Versioned

variable {Version : Type v}

/-- What an application that uses VERSION, if it uses one, knows of its items. -/
def knownAt (known : Version → Nat → Option Atom) : Option Version → Nat → Option Atom
  | none, _ => none
  | some version, place => known version place

/-- Every application that uses a version has that version's atoms at their places. -/
inductive Sound (known : Version → Nat → Option Atom) : Versioned Version → Prop
  | symbol (name : String) : Sound known (.symbol name)
  | var (name : Var) : Sound known (.var name)
  | grounded (value : GroundedValue) : Sound known (.grounded value)
  | expression {version : Option Version} {items : List (Versioned Version)} :
      Agrees (knownAt known version) (.expression (items.map erase)) →
      (∀ item ∈ items, Sound known item) → Sound known (.expression version items)

theorem agrees_nothing (known : Version → Nat → Option Atom) (call : Atom) :
    Agrees (knownAt known none) call := by
  intro place atom isKnown
  cases isKnown

theorem Sound.agrees {known : Version → Nat → Option Atom} {atom : Versioned Version}
    (sound : Sound known atom) : Agrees (knownAt known atom.version) atom.erase := by
  cases sound with
  | expression agrees _ => simpa [Versioned.version] using agrees
  | symbol name => exact agrees_nothing known _
  | var name => exact agrees_nothing known _
  | grounded value => exact agrees_nothing known _

theorem Sound.part {known : Version → Nat → Option Atom} {atom part : Versioned Version}
    {path : List Nat} (sound : Sound known atom) (found : atom.part? path = some part) :
    Sound known part := by
  induction path generalizing atom with
  | nil =>
      have same : atom = part := by simpa [part?] using found
      exact same ▸ sound
  | cons index path ih =>
      cases sound with
      | expression _ items =>
          simp only [part?] at found
          split at found
          · rename_i item isItem
            exact ih (items item (List.mem_of_getElem? isItem)) found
          · cases found
      | symbol name => cases found
      | var name => cases found
      | grounded value => cases found

/-- A text whose versions are named from the items as they are written uses the right ones. -/
theorem sound_annotate {known : Version → Nat → Option Atom} {choose : List Atom → Option Version}
    (chosen : ∀ items version, choose items = some version → Agrees (known version) (.expression items))
    (atom : Atom) : Sound known (annotate choose atom) := by
  induction atom using Atom.rec
      (motive_2 := fun items => ∀ item ∈ items.map (annotate choose), Sound known item) with
  | symbol name => exact .symbol name
  | var name => exact .var name
  | grounded value => exact .grounded value
  | expression items ih =>
      rw [annotate_expression]
      refine .expression ?_ ih
      have text : (items.map (annotate choose)).map erase = items := by
        simp [List.map_map, Function.comp_def]
      rw [text]
      cases choice : choose items with
      | none => exact agrees_nothing known _
      | some version => exact chosen items version choice
  | nil => rename_i item member; cases member
  | cons first rest head tail =>
      rename_i item member
      rcases List.mem_cons.mp member with rfl | later
      · exact head
      · exact tail item later

theorem sound_plain (known : Version → Nat → Option Atom) (atom : Atom) : Sound known (plain atom) :=
  sound_annotate (fun _ _ choice => by cases choice) atom

theorem Sound.plant {known : Version → Nat → Option Atom}
    (closed : ∀ version place atom, known version place = some atom → vars atom = [])
    (values : Subst) {atom : Versioned Version} (sound : Sound known atom) :
    Sound known (plant values atom) := by
  induction sound with
  | symbol name => exact .symbol name
  | var name => exact sound_plain known _
  | grounded value => exact .grounded value
  | @expression version items agrees _ ih =>
      rw [plant_expression]
      refine .expression ?_ ?_
      · intro place atom isKnown
        have before := subatom?_subst values (agrees place atom isKnown)
        have same : subst values atom = atom := by
          cases version with
          | none => cases isKnown
          | some version => exact subst_of_vars_eq_nil values atom (closed version place atom isKnown)
        rw [same, subst_expression] at before
        rw [List.map_map] at before ⊢
        simpa [Function.comp_def] using before
      · intro item member
        obtain ⟨source, isItem, rfl⟩ := List.mem_map.mp member
        exact ih source isItem

/-! ## Programs with versions -/

/-- Versions of a program's equations: what each knows of a call's items, and the right side that a step
puts at an application using it (`none`: at one that uses no version).  The two laws of the texts: a text
is the equation's right side with the known atoms written in, and its own applications use the right
versions. -/
structure Versions (program : Program.{u}) (Version : Type v) where
  known : Version → Nat → Option Atom
  closed : ∀ version place atom, known version place = some atom → vars atom = []
  inert : ∀ version place atom, known version place = some atom → program.Inert atom
  text : Option Version → program.Index → Versioned Version
  erase_text : ∀ version equation, (text version equation).erase =
    written (knownAt known version) (program.left equation) (program.right equation)
  sound_text : ∀ version equation, Sound known (text version equation)

variable {program : Program.{u}}

/-- The atom after the step LABEL names in the program with versions. -/
def Versions.next (versions : Versions program Version) (label : Label program.Index)
    (atom : Versioned Version) : Option (Versioned Version) :=
  (atom.part? label.path).bind fun call =>
    if program.admits atom.erase label = true ∧
        call.erase = subst label.values (program.left label.equation) then
      atom.replace? label.path (plant label.values (versions.text call.version label.equation))
    else none

/-- From an atom that uses the right versions, the program with versions has the program's steps. -/
theorem Versions.next_exact (versions : Versions program Version) {atom : Versioned Version}
    (sound : Sound versions.known atom) (label : Label program.Index) :
    program.next label atom.erase = (versions.next label atom).map erase := by
  unfold Program.next Versions.next
  rw [erase_part?]
  cases found : atom.part? label.path with
  | none => simp
  | some call =>
      simp only [Option.map_some, Option.some.injEq, Option.bind_some]
      split
      · rename_i applies
        rw [← erase_replace?, erase_plant, versions.erase_text]
        refine congrArg (replaceAt? atom.erase label.path) (instance_law ?_ ?_ _).symm
        · intro place known isKnown
          cases uses : call.version with
          | none => rw [uses] at isKnown; cases isKnown
          | some version => rw [uses] at isKnown; exact versions.closed version place known isKnown
        · exact applies.2 ▸ (sound.part found).agrees
      · rfl

theorem Sound.replace {known : Version → Nat → Option Atom}
    (inert : ∀ version place atom, known version place = some atom → program.Inert atom)
    {equation : program.Index} {values : Subst} {path : List Nat}
    {atom call replacement after : Versioned Version} (sound : Sound known atom)
    (found : atom.part? path = some call)
    (applies : call.erase = subst values (program.left equation))
    (right : Sound known replacement) (replaced : atom.replace? path replacement = some after) :
    Sound known after := by
  induction path generalizing atom after with
  | nil =>
      have same : replacement = after := by simpa [replace?] using replaced
      exact same ▸ right
  | cons index path ih =>
      cases sound with
      | symbol name => cases found
      | var name => cases found
      | grounded value => cases found
      | @expression version items agrees each =>
          simp only [part?] at found
          simp only [replace?] at replaced
          cases isItem : items[index]? with
          | none => simp [isItem] at found
          | some item =>
              simp only [isItem] at found replaced
              obtain ⟨new, isNew, rfl⟩ := Option.map_eq_some_iff.mp replaced
              have itemSound := each item (List.mem_of_getElem? isItem)
              refine .expression ?_ ?_
              · intro place atom isKnown
                have before := agrees place atom isKnown
                rw [subatom?_place, List.getElem?_map] at before ⊢
                by_cases same : place = index
                · subst same
                  rw [isItem] at before
                  have isAtom : item.erase = atom := by simpa using before
                  cases version with
                  | none => cases isKnown
                  | some version =>
                      refine absurd ?_ (inert version place atom isKnown path equation values)
                      rw [← isAtom, erase_part?, found, Option.map_some, applies]
                · rw [List.getElem?_set_ne (Ne.symm same)]
                  exact before
              · intro other member
                rcases List.mem_or_eq_of_mem_set member with old | rfl
                · exact each other old
                · exact ih itemSound found isNew

/-- A step leaves an atom that uses the right versions. -/
theorem Versions.next_sound (versions : Versions program Version) {atom after : Versioned Version}
    (sound : Sound versions.known atom) {label : Label program.Index}
    (step : versions.next label atom = some after) : Sound versions.known after := by
  unfold Versions.next at step
  obtain ⟨call, found, step⟩ := Option.bind_eq_some_iff.mp step
  split at step
  · rename_i applies
    exact sound.replace versions.inert found applies.2
      ((versions.sound_text call.version label.equation).plant versions.closed label.values) step
  · cases step

/-! ## Runs and answers -/

/-- The state after a run, given by the labels of its steps. -/
def runFrom {State : Type*} {Index : Type u} (next : Label Index → State → Option State) :
    List (Label Index) → State → Option State
  | [], state => some state
  | label :: labels, state => (next label state).bind (runFrom next labels)

/-- The runs from START that end at ANSWER, where no step is left. -/
def Program.answers (program : Program.{u}) (start answer : Atom) : Set (List (Label program.Index)) :=
  {labels | runFrom program.next labels start = some answer ∧ ∀ label, program.next label answer = none}

/-- The runs of the program with versions that end at an atom written ANSWER, where no step is left. -/
def Versions.answers (versions : Versions program Version) (start : Versioned Version) (answer : Atom) :
    Set (List (Label program.Index)) :=
  {labels | ∃ last, runFrom versions.next labels start = some last ∧ last.erase = answer ∧
    ∀ label, versions.next label last = none}

theorem Versions.run_exact (versions : Versions program Version) {start : Versioned Version}
    (sound : Sound versions.known start) (labels : List (Label program.Index)) :
    runFrom program.next labels start.erase = (runFrom versions.next labels start).map erase ∧
      ∀ last, runFrom versions.next labels start = some last → Sound versions.known last := by
  induction labels generalizing start with
  | nil =>
      refine ⟨rfl, fun last ended => ?_⟩
      have same : start = last := by simpa [runFrom] using ended
      exact same ▸ sound
  | cons label labels ih =>
      simp only [runFrom, versions.next_exact sound label]
      cases step : versions.next label start with
      | none => simp
      | some after =>
          simp only [Option.map_some, Option.bind_some]
          exact ih (versions.next_sound sound step)

/-- From a start that uses the right versions, the runs that end in an answer are the same. -/
theorem Versions.answers_eq (versions : Versions program Version) {start : Versioned Version}
    (sound : Sound versions.known start) (answer : Atom) :
    versions.answers start answer = program.answers start.erase answer := by
  ext labels
  obtain ⟨sameRun, stays⟩ := versions.run_exact sound labels
  constructor
  · rintro ⟨last, ended, rfl, final⟩
    refine ⟨by rw [sameRun, ended, Option.map_some], fun label => ?_⟩
    rw [versions.next_exact (stays last ended), final label, Option.map_none]
  · rintro ⟨ended, final⟩
    rw [sameRun] at ended
    obtain ⟨last, isLast, rfl⟩ := Option.map_eq_some_iff.mp ended
    refine ⟨last, isLast, rfl, fun label => ?_⟩
    have left := final label
    rw [versions.next_exact (stays last isLast)] at left
    exact Option.map_eq_none_iff.mp left

/-- Each answer is found as often. -/
theorem Versions.multiplicity_eq (versions : Versions program Version) {start : Versioned Version}
    (sound : Sound versions.known start) (answer : Atom) :
    (versions.answers start answer).encard = (program.answers start.erase answer).encard := by
  rw [versions.answers_eq sound]

/-! ## The versions with the known atoms written in -/

/-- The versions whose texts are the equations' right sides with the known atoms written in, each call of
a text using the version that CHOOSE names for its items as they are written. -/
def Versions.ofKnown (program : Program.{u}) (known : Version → Nat → Option Atom)
    (closed : ∀ version place atom, known version place = some atom → vars atom = [])
    (inert : ∀ version place atom, known version place = some atom → program.Inert atom)
    (choose : List Atom → Option Version)
    (chosen : ∀ items version, choose items = some version → Agrees (known version) (.expression items)) :
    Versions program Version where
  known := known
  closed := closed
  inert := inert
  text version equation :=
    annotate choose (written (knownAt known version) (program.left equation) (program.right equation))
  erase_text _ _ := erase_annotate choose _
  sound_text _ _ := sound_annotate chosen _

/-- A call and its version with the known atoms written in have the same answers, by the same runs.  The
choice of the calls that use a version is free. -/
theorem call_and_version_answers {known : Version → Nat → Option Atom}
    (closed : ∀ version place atom, known version place = some atom → vars atom = [])
    (inert : ∀ version place atom, known version place = some atom → program.Inert atom)
    (choose : List Atom → Option Version)
    (chosen : ∀ items version, choose items = some version → Agrees (known version) (.expression items))
    (call answer : Atom) :
    (Versions.ofKnown program known closed inert choose chosen).answers (annotate choose call) answer =
      program.answers call answer := by
  rw [Versions.answers_eq _ (sound_annotate chosen call), erase_annotate]

/-- The names that a call writes at the places that WORTH picks. -/
def namesAt (worth : List Atom → Nat → Bool) (items : List Atom) (place : Nat) : Option String :=
  match items[place]? with
  | some (.symbol name) => if worth items place then some name else none
  | _ => none

theorem namesAt_agrees (worth : List Atom → Nat → Bool) (items : List Atom) :
    Agrees (fun place => (namesAt worth items place).map .symbol) (.expression items) := by
  intro place atom isKnown
  obtain ⟨name, named, rfl⟩ := Option.map_eq_some_iff.mp isKnown
  unfold namesAt at named
  split at named
  · rename_i written isItem
    split at named
    · rw [subatom?_place, isItem, Option.some.inj named]
    · cases named
  · cases named

/-- A version for every list of names that a call writes at the places WORTH picks. -/
def Versions.ofNames (program : Program.{u})
    (applications : ∀ equation, ∃ items, program.left equation = .expression items)
    (worth : List Atom → Nat → Bool) : Versions program (Nat → Option String) :=
  .ofKnown program (fun names place => (names place).map .symbol)
    (fun _ _ _ isKnown => by obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp isKnown; rfl)
    (fun _ _ _ isKnown => by
      obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp isKnown
      exact Program.inert_symbol applications _)
    (fun items => some (namesAt worth items))
    (fun items _ choice => Option.some.inj choice ▸ namesAt_agrees worth items)

/-- Where every equation is for an application: a call that names functions and its version with those
names written in have the same answers, by the same runs, whichever parameters are worth a version. -/
theorem named_call_answers (applications : ∀ equation, ∃ items, program.left equation = .expression items)
    (worth : List Atom → Nat → Bool) (call answer : Atom) :
    (Versions.ofNames program applications worth).answers
        (annotate (fun items => some (namesAt worth items)) call) answer =
      program.answers call answer :=
  call_and_version_answers _ _ _ _ call answer

/-! ## The equations of a space -/

/-- The equations `(= l r)` of a space, each stored copy one equation; every step is admitted. -/
def ofSpace (space : Atomspace) : Program where
  Index := {copy : Atom × Atom × Nat // copy.2.2 < space.atoms.count (Atom.equality copy.1 copy.2.1)}
  left copy := copy.1.1
  right copy := copy.1.2.1
  admits _ _ := true

theorem step_iff_next {space : Atomspace} {source target : Atom} :
    Step space source target ↔ ∃ label, (ofSpace space).next label source = some target := by
  constructor
  · intro step
    obtain ⟨left, right, path, values, stored, found, replaced⟩ := step.exists_path
    refine ⟨⟨path, ⟨(left, right, 0), Multiset.count_pos.mpr stored⟩, values⟩, ?_⟩
    simp only [Program.next, ofSpace, found, true_and, ite_true]
    exact replaced
  · rintro ⟨⟨path, ⟨⟨left, right, copy⟩, stored⟩, values⟩, next⟩
    simp only [Program.next, ofSpace, true_and] at next
    split at next
    · rename_i found
      exact Step.of_path (Multiset.count_pos.mp (Nat.lt_of_le_of_lt (Nat.zero_le _) stored)) found next
    · cases next

theorem reaches_iff_run {space : Atomspace} {source target : Atom} :
    Reaches space source target ↔
      ∃ labels, runFrom (ofSpace space).next labels source = some target := by
  constructor
  · intro reaches
    induction reaches using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], rfl⟩
    | head step _ ih =>
        obtain ⟨labels, ran⟩ := ih
        obtain ⟨label, next⟩ := step_iff_next.mp step
        exact ⟨label :: labels, by rw [runFrom, next]; exact ran⟩
  · rintro ⟨labels, ran⟩
    induction labels generalizing source with
    | nil =>
        have same : source = target := by simpa [runFrom] using ran
        exact same ▸ .refl
    | cons label labels ih =>
        rw [runFrom] at ran
        obtain ⟨middle, next, rest⟩ := Option.bind_eq_some_iff.mp ran
        exact .head (step_iff_next.mpr ⟨label, next⟩) (ih rest)

/-- For the equations of a space: the answers of a call's version with the known atoms written in are the
atoms that the call reaches and that no step leaves. -/
theorem space_answers_iff {space : Atomspace} {known : Version → Nat → Option Atom}
    (closed : ∀ version place atom, known version place = some atom → vars atom = [])
    (inert : ∀ version place atom, known version place = some atom → (ofSpace space).Inert atom)
    (choose : List Atom → Option Version)
    (chosen : ∀ items version, choose items = some version → Agrees (known version) (.expression items))
    (call answer : Atom) :
    ((Versions.ofKnown (ofSpace space) known closed inert choose chosen).answers
        (annotate choose call) answer).Nonempty ↔
      Reaches space call answer ∧ ∀ target, ¬ Step space answer target := by
  rw [call_and_version_answers closed inert choose chosen call answer, reaches_iff_run]
  constructor
  · rintro ⟨labels, ran, final⟩
    refine ⟨⟨labels, ran⟩, fun target step => ?_⟩
    obtain ⟨label, next⟩ := step_iff_next.mp step
    rw [final label] at next
    cases next
  · rintro ⟨⟨labels, ran⟩, final⟩
    refine ⟨labels, ran, fun label => ?_⟩
    cases next : (ofSpace space).next label answer with
    | none => rfl
    | some target => exact absurd (step_iff_next.mpr ⟨label, next⟩) (final target)

/-! ## Examples -/

namespace Examples

inductive Function | app | inc | dec

def call (function : String) (arguments : List Atom) : Atom :=
  .expression (.symbol function :: arguments)
def zero : Atom := .symbol "Z"
def successor (number : Atom) : Atom := call "S" [number]

/-- `(= (app $f $x) ($f $x))`, `(= (inc $x) (S $x))` and `(= (dec (S $x)) $x)`. -/
def functions : Program where
  Index := Function
  left
    | .app => call "app" [.var "f", .var "x"]
    | .inc => call "inc" [.var "x"]
    | .dec => call "dec" [successor (.var "x")]
  right
    | .app => .expression [.var "f", .var "x"]
    | .inc => successor (.var "x")
    | .dec => .var "x"
  admits _ _ := true

theorem functions_applications (equation : Function) :
    ∃ items, functions.left equation = .expression items := by
  cases equation <;> exact ⟨_, rfl⟩

theorem functions_inert_symbol (name : String) : functions.Inert (.symbol name) :=
  Program.inert_symbol functions_applications name

theorem functions_inert_zero : functions.Inert zero := functions_inert_symbol "Z"

theorem functions_inert_successor {number : Atom} (inert : functions.Inert number) :
    functions.Inert (successor number) := by
  intro path equation values found
  match path, found with
  | [], found =>
      cases equation <;> simp [functions, successor, call, subatom?, subst, subst.substList] at found
  | 0 :: path, found => exact functions_inert_symbol "S" path equation values found
  | 1 :: path, found => exact inert path equation values found
  | (place + 2) :: path, found => simp [successor, call, subatom?] at found

/-- Versions for the names that calls write at the first parameter. -/
def versions : Versions functions (Nat → Option String) :=
  .ofNames functions functions_applications fun _ place => place == 1

/-- The version for `inc` there. -/
def atInc (place : Nat) : Option String := if place = 1 then some "inc" else none

/-- Its text is `(inc $x)`; the equation's own is `($f $x)`. -/
example : (versions.text (some atInc) .app).erase = call "inc" [.var "x"] ∧
    (versions.text none .app).erase = .expression [.var "f", .var "x"] := by
  constructor <;> rfl

/-- The run that applies the equation of `app` and then that of `inc`, each at the whole atom. -/
def appThenInc (function argument : Atom) : List (Label Function) :=
  let values : Subst := fun name => if name = "f" then some function else some argument
  [⟨[], .app, values⟩, ⟨[], .inc, values⟩]

/-- `(app inc Z)`, using the version for `inc`. -/
def rightStart : Versioned (Nat → Option String) :=
  .expression (some atInc) [.symbol "app", .symbol "inc", .symbol "Z"]

theorem rightStart_sound : Sound versions.known rightStart := by
  refine .expression ?_ ?_
  · intro place atom isKnown
    obtain ⟨name, named, rfl⟩ := Option.map_eq_some_iff.mp isKnown
    unfold atInc at named
    split at named
    · rename_i same
      rw [same, ← Option.some.inj named]
      rfl
    · cases named
  · intro item member
    simp only [List.mem_cons, List.not_mem_nil, or_false] at member
    rcases member with rfl | rfl | rfl <;> exact .symbol _

/-- There the version finds the program's answer `(S Z)`, by the same run. -/
theorem right_version :
    appThenInc (.symbol "inc") zero ∈ versions.answers rightStart (successor zero) := by
  rw [versions.answers_eq rightStart_sound]
  exact ⟨rfl, (functions_inert_successor functions_inert_zero).next⟩

/-- `(app dec (S Z))`, using the version for `inc`. -/
def wrongStart : Versioned (Nat → Option String) :=
  .expression (some atInc) [.symbol "app", .symbol "dec", plain (successor zero)]

theorem wrongStart_not_sound : ¬ Sound versions.known wrongStart := by
  intro sound
  have same := sound.agrees 1 (.symbol "inc") rfl
  simp [wrongStart, subatom?, erase] at same

/-- The atoms that the program reaches from `(app dec (S Z))`. -/
theorem reached_from_app_dec (labels : List (Label functions.Index)) {start last : Atom}
    (isStart : start = call "app" [.symbol "dec", successor zero] ∨
      start = call "dec" [successor zero] ∨ start = zero)
    (ran : runFrom functions.next labels start = some last) :
    last = call "app" [.symbol "dec", successor zero] ∨ last = call "dec" [successor zero] ∨
      last = zero := by
  induction labels generalizing start with
  | nil =>
      have same : start = last := by simpa [runFrom] using ran
      exact same ▸ isStart
  | cons label labels ih =>
      rw [runFrom] at ran
      obtain ⟨middle, step, rest⟩ := Option.bind_eq_some_iff.mp ran
      refine ih ?_ rest
      rcases isStart with rfl | rfl | rfl
      · obtain ⟨left, right⟩ := Program.next_of_inert_items (by
          intro item member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl | rfl
          · exact functions_inert_symbol _
          · exact functions_inert_symbol _
          · exact functions_inert_successor functions_inert_zero) step
        cases equation : label.equation <;>
          simp [equation, functions, call, subst, subst.substList] at left right
        exact .inr (.inl (by rw [right, ← left.1, ← left.2]; rfl))
      · obtain ⟨left, right⟩ := Program.next_of_inert_items (by
          intro item member
          simp only [List.mem_cons, List.not_mem_nil, or_false] at member
          rcases member with rfl | rfl
          · exact functions_inert_symbol _
          · exact functions_inert_successor functions_inert_zero) step
        cases equation : label.equation <;>
          simp [equation, functions, call, successor, subst, subst.substList] at left right
        exact .inr (.inr (by rw [right, ← left]))
      · rw [functions_inert_zero.next label] at step
        cases step

/-- There the version finds the answer `(S (S Z))`, which the program does not have. -/
theorem wrong_version_differs :
    (versions.answers wrongStart (successor (successor zero))).Nonempty ∧
      functions.answers wrongStart.erase (successor (successor zero)) = ∅ := by
  constructor
  · refine ⟨appThenInc (.symbol "dec") (successor zero), _, rfl, rfl, fun label => ?_⟩
    have left := (functions_inert_successor (functions_inert_successor functions_inert_zero)).next label
    exact Option.map_eq_none_iff.mp
      ((versions.next_exact ((versions.sound_text _ .inc).plant versions.closed _) label).symm.trans left)
  · refine Set.eq_empty_iff_forall_notMem.mpr fun labels answer => ?_
    have reached := reached_from_app_dec labels (start := wrongStart.erase) (.inl rfl) answer.1
    exact absurd reached (by decide)

end Examples

end Mettapedia.Languages.MeTTa.SpecializerVersions
