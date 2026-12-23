module

public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation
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
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.LawExamples

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType GrammarRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource
open JudgmentTelescopes (Section)
open ConstantExpansion (Bodies)

def constant (sort name : String) : GrammarRule :=
  { label := name, category := sort, params := [], syntaxPattern := [] }

def operator (sort name : String) (kind : CollType) (flatten : Bool) (unit : String) : GrammarRule :=
  { label := name, category := sort,
    params := [.simple "ps" (.collection kind (.base sort))], syntaxPattern := [],
    algebra? := some { flatten := flatten, unit := some unit } }

inductive Language where
  | parallel | extended | renamed | choice | list | set | nested
  deriving DecidableEq

def Language.sort : Language → String
  | .renamed => "Process"
  | _ => "Proc"

def Language.terms : Language → List GrammarRule
  | .parallel => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero"]
  | .extended =>
    [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero",constant "Proc" "Stop"]
  | .renamed => [constant "Process" "Nil",operator "Process" "Both" .hashBag true "Nil"]
  | .choice => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag true "Zero",
      operator "Proc" "Sum" .hashBag true "Zero"]
  | .list => [constant "Proc" "Zero",operator "Proc" "Par" .vec true "Zero"]
  | .set => [constant "Proc" "Zero",operator "Proc" "Par" .hashSet true "Zero"]
  | .nested => [constant "Proc" "Zero",operator "Proc" "Par" .hashBag false "Zero"]

def Language.parts (l : Language) : List Section :=
  [.objects (.types [.plain l.sort]),.objects (.terms l.terms [])]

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

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display.LawExamples
