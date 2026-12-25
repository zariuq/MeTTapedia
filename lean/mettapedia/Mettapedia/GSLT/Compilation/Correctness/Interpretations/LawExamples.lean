module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.ValuePreservation
import all Init.Prelude
import all Init.Data.String.Basic
import all Init.Data.List.Basic
import all Init.Data.Repr
import all Mettapedia.GSLT.Compilation.Correctness.DependentPrograms
import all Mettapedia.GSLT.LanguageDef.ModuleSource.LbnfDecode
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Instances.UniverseProfiles
import all Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Maps that keep and maps that lose a law

Parallel composition takes a bag of processes, splices nested bags and
has a unit. The laws survive the addition of a constant, a renaming of
the sort and of all operators, the exchange of two operators with the
same laws and the identification of these. They do not survive a change
of the kind of collections, of the unit, or the loss of the splicing.

A map that keeps the laws can still make two values equal, if it
identifies two constants or sends an operator to one that has another
law. The values stay apart in a language with one more operator, also if
an old constant is the unit of that operator.

A constructor can go to a template in which all its fields can be read. If
the template drops a field, puts it below an operator with laws, or can
agree with the image of another constructor, values can become equal.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.LawExamples

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section)
open ConstantExpansion (Bodies)
open ConstructorNames (collLit)
open TemplateInstances (clash)

def constant (sort name : String) : GrammarRule :=
  { label := name, category := sort, params := [], syntaxPattern := [] }

def operator (sort name : String) (kind : CollType) (flatten : Bool) (unit : String) : GrammarRule :=
  { label := name, category := sort,
    params := [.simple "ps" (.collection kind (.base sort))], syntaxPattern := [],
    algebra? := some { flatten := flatten, unit := some unit } }

/-- A constructor of `Item` with fields of this sort. -/
def node (name : String) (fields : List String) : GrammarRule :=
  { label := name, category := "Item", params := fields.map fun f => .simple f (.base "Item"),
    syntaxPattern := [] }

inductive Language where
  | constants | parallel | extended | renamed | choice | list | set | nested
  | tagged | boxed | pooled | sorts | sort
  deriving DecidableEq

def Language.types : Language → List String
  | .renamed => ["Process"]
  | .tagged | .boxed | .pooled | .sort => ["Item"]
  | .sorts => ["Item","Other"]
  | _ => ["Proc"]

def Language.terms : Language → List GrammarRule
  | .constants => [constant "Proc" "Zero",constant "Proc" "Stop"]
  | .parallel => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero"]
  | .extended =>
    [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero",constant "Proc" "Stop"]
  | .renamed => [constant "Process" "Nil",operator "Process" "Both" .hashBag true "Nil"]
  | .choice => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero",
      operator "Proc" "Sum" .hashBag true "Zero"]
  | .list => [constant "Proc" "Zero",operator "Proc" "Par" .vec true "Zero"]
  | .set => [constant "Proc" "Zero",operator "Proc" "Par" .hashSet true "Zero"]
  | .nested => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag false "Zero"]
  | .tagged => [constant "Item" "Rest",node "Tag" ["x"],node "Pair" ["x","y"]]
  | .boxed => [constant "Item" "Rest",node "Wrap" ["x"],node "Box" ["x"],node "Both" ["x","y"]]
  | .pooled => [constant "Item" "Rest",operator "Item" "Par" .hashBag true "Rest",
      node "Both" ["x","y"]]
  | .sorts => [constant "Item" "Rest",constant "Other" "Stop"]
  | .sort => [constant "Item" "Rest",constant "Item" "Stop"]

def Language.parts (l : Language) : List Section :=
  [.objects (.types (l.types.map .plain)),.objects (.terms l.terms [])]

def Language.source (l : Language) : MovementTelescopes.Selection where
  target := ["LawExamples"]
  parts := l.parts
  sites := []
  distinct := by simp

set_option maxRecDepth 100000 in
theorem Language.decoded (l : Language) :
    (assemble l.parts (Motion.collections l.source)).toOption.isSome := by
  cases l <;> kernel_reflexivity

set_option maxRecDepth 100000 in
def Language.theory (l : Language) : Theory where
  source := l.source
  entry := (assemble l.parts (Motion.collections l.source)).toOption.get l.decoded
  judgments := []
  sites := []
  advice := fun _ _ {_} _ _ => none
  objects := by cases l <;> kernel_reflexivity
  headers := by cases l <;> kernel_reflexivity
  installed := by cases l <;> kernel_reflexivity

/-- The map of constants given by these pairs. -/
def names (pairs : List (DeclName × DeclName)) : Bodies Tower.Head :=
  fun c => .const ((pairs.lookup c).getD c)

def keeps (pairs : List (DeclName × DeclName)) (source target : Language) : Bool :=
  lawsSent (names pairs) source.theory target.theory

/-- Different values have different images. -/
def separates (pairs : List (DeclName × DeclName)) (source target : Language) : Bool :=
  valuesSent (names pairs) source.theory target.theory

set_option maxRecDepth 100000

theorem parallel_has_a_law :
    plainTerms Language.parallel.theory = false ∧ lawsRead Language.parallel.theory = true := by
  constructor <;> kernel_reflexivity

theorem adding_a_constant : keeps [] .parallel .extended = true := by kernel_reflexivity

theorem renaming_all_names :
    keeps [(`Proc,`Process),(`Zero,`Nil),(`Par,`Both)] .parallel .renamed = true := by
  kernel_reflexivity

theorem exchanging_two_operators :
    keeps [(`Par,`Sum),(`Sum,`Par)] .choice .choice = true := by kernel_reflexivity

theorem identifying_two_operators : keeps [(`Sum,`Par)] .choice .parallel = true := by
  kernel_reflexivity

theorem gaining_the_splicing : keeps [] .nested .parallel = true := by kernel_reflexivity

theorem bags_are_not_lists : keeps [] .parallel .list = false := by kernel_reflexivity

theorem sets_are_not_bags : keeps [] .set .parallel = false := by kernel_reflexivity

theorem another_constant_is_no_unit :
    keeps [(`Zero,`Stop)] .parallel .extended = false := by kernel_reflexivity

theorem losing_the_splicing : keeps [] .parallel .nested = false := by kernel_reflexivity

/-! ### Values -/

theorem values_with_another_constant : separates [] .parallel .extended = true := by
  kernel_reflexivity

theorem values_renamed :
    separates [(`Proc,`Process),(`Zero,`Nil),(`Par,`Both)] .parallel .renamed = true := by
  kernel_reflexivity

theorem values_exchanged :
    separates [(`Par,`Sum),(`Sum,`Par)] .choice .choice = true := by kernel_reflexivity

/-- The old constant `Zero` is the unit of the new operator. -/
theorem values_with_another_operator : separates [] .constants .extended = true := by
  kernel_reflexivity

theorem values_of_identified_constants :
    keeps [(`Stop,`Zero)] .constants .parallel = true ∧
      separates [(`Stop,`Zero)] .constants .parallel = false := by
  constructor <;> kernel_reflexivity

theorem values_of_identified_operators :
    keeps [(`Sum,`Par)] .choice .parallel = true ∧
      separates [(`Sum,`Par)] .choice .parallel = false := by
  constructor <;> kernel_reflexivity

/-- A bag inside a bag is a value of its own until the operator splices. -/
theorem values_and_another_law :
    keeps [] .nested .parallel = true ∧ separates [] .nested .parallel = false := by
  constructor <;> kernel_reflexivity

/-! ### Templates -/

/-- `Tag` goes to the first template, `Pair` to the second. -/
def templates (tag pair : Term 0) : Bodies Tower.Head := fun c =>
  if c = `Tag then tag else if c = `Pair then pair else .const c

/-- `Wrap` around `Box` around the field. -/
def wrapped : Term 0 := .lam (.app (.const `Wrap) (.app (.const `Box) (.var 0)))

/-- The two fields in exchanged order, the second one in a `Box`. -/
def exchanged : Term 0 :=
  .lam (.lam (.app (.app (.const `Both) (.app (.const `Box) (.var 0))) (.var 1)))

theorem values_in_templates :
    valuesSent (templates wrapped exchanged)
      Language.tagged.theory Language.boxed.theory = true := by
  kernel_reflexivity

theorem values_without_a_field :
    valuesSent (templates wrapped (.lam (.lam (.app (.const `Box) (.var 0)))))
      Language.tagged.theory Language.boxed.theory = false := by kernel_reflexivity

/-- `Wrap x` and `Wrap (Both x y)` agree for some `x`. -/
theorem values_in_overlapping_templates :
    valuesSent (templates (.lam (.app (.const `Wrap) (.var 0)))
      (.lam (.lam (.app (.const `Wrap) (.app (.app (.const `Both) (.var 1)) (.var 0))))))
      Language.tagged.theory Language.boxed.theory = false := by kernel_reflexivity

/-- The bag that contains one item is this item. -/
theorem values_below_an_operator :
    valuesSent (templates (.lam (.app (.const `Par) (collLit .hashBag (.const `Item) [.var 0])))
      (.lam (.lam (.app (.app (.const `Both) (.var 1)) (.var 0)))))
      Language.tagged.theory Language.pooled.theory = false := by kernel_reflexivity

/-! ### Some values only -/

/-- Two sorts go to one. A free name can then have the image of a name of the
other sort. A term without the two sorts still has an image of its own. -/
theorem values_of_identified_sorts :
    let b := names [(`Other,`Item)]
    keepsMost b Language.sorts.theory Language.sort.theory = true ∧
      valuesSent b Language.sorts.theory Language.sort.theory = false ∧
      unshared b Language.sorts.theory.entry `Rest = true ∧
      unshared b Language.sorts.theory.entry `Item = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_reflexivity

/-- `Pair` goes to its second field. The images of `Rest` and of `Tag x`
differ for every `x`, those of `Rest` and of `Pair x y` do not. -/
theorem images_of_two_terms :
    let b := templates wrapped (.lam (.lam (.var 0)))
    let image (t : Term 2) := pressed b t []
    let T := Language.tagged.theory
    let U := Language.boxed.theory
    keepsProofs b T U = true ∧ keepsMost b T U = false ∧
      clash (laws U) (image (.const `Rest)) (image (.app (.const `Tag) (.var 0))) = true ∧
      clash (laws U) (image (.const `Rest))
        (image (.app (.app (.const `Pair) (.var 0)) (.var 1))) = false := by
  refine ⟨?_,?_,?_,?_⟩ <;> kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.LawExamples
