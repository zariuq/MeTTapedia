module

public import Mettapedia.GSLT.Control.LocalStrategySyntax
public import Mettapedia.GSLT.LanguageDef.ModuleSource.Syntax

/-! # Inert strategy declarations attached to a module presentation -/

@[expose] public section
set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus

inductive Mark where
  | hole | value | wildcard
  deriving Repr, DecidableEq, BEq

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus

namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Named

structure Block where
  name : String
  theoryName : String
  values : List (String × Nat)
  sequences : List (String × List String)
  deriving DecidableEq, Repr

/-- The names in Given select input positions. The other positions are
results. Keep the names as written for printing and for arithmetic rows. -/
structure Given where
  judgment : String
  fields : List (Option String)
  deriving DecidableEq, Repr

inductive Operand where
  | found
  | known (name : String)
  | pattern (head : String) (fields : List String)
  deriving DecidableEq, Repr

structure Calculation where
  judgment : String
  arguments : List Operand
  operation : String
  deriving DecidableEq, Repr

inductive DigitForm where
  | head (name : String)
  | term (name : String)
  deriving DecidableEq, Repr

structure Arithmetic where
  digits : List DigitForm
  calculations : List Calculation
  deriving DecidableEq, Repr

inductive Instruction where
  | word (name : String)
  | units (amount : Nat)
  deriving DecidableEq, Repr

/-- A missing label denotes the fallback row. These instructions
govern judgment search independently of constructor evaluation. -/
structure QuestionPlan where
  inputs : List Given
  numbers : Option Arithmetic
  rows : List (Option String × List Instruction)
  deriving DecidableEq, Repr

inductive Directives where
  | seq (rows : List (String × List String))
  | focus (rows : List (String × List Focus.Mark))
  | words (finish : LocalStrategy.Completion) (rows : LocalStrategy.NamedRows)
      (fallback : Option (List LocalStrategy.FallbackItem) := none)
  | questions (plan : QuestionPlan)
  deriving DecidableEq, Repr

/-- Each mark says whether that immediate field must itself be a value. -/
abbrev ValuePatterns := List (String × List Bool)

inductive StrategyBlock where
  | named (block : Block)
  | focus (name theoryName : String) (values : List (String × Nat)) (contexts : List (String × List Focus.Mark))
  | structural (name theoryName : String) (values : ValuePatterns) (body : Directives)
  deriving DecidableEq, Repr

def StrategyBlock.ofPatterns (name theoryName : String) (vs : ValuePatterns) (body : Directives) : StrategyBlock :=
  if vs.any (fun v => v.2.contains true) then .structural name theoryName vs body
  else
    let arities := vs.map fun (c,marks) => (c,marks.length)
    match body with
    | .seq rows => .named ⟨name,theoryName,arities,rows⟩
    | .focus rows => .focus name theoryName arities rows
    | .words .. | .questions _ => .structural name theoryName vs body

def StrategyBlock.patterns : StrategyBlock → ValuePatterns
  | .named b => b.values.map (fun (c,n) => (c,List.replicate n false))
  | .focus _ _ vs _ => vs.map (fun (c,n) => (c,List.replicate n false))
  | .structural _ _ vs _ => vs

def StrategyBlock.directives : StrategyBlock → Directives
  | .named b => .seq b.sequences
  | .focus _ _ _ rs => .focus rs
  | .structural _ _ _ body => body

def StrategyBlock.label : StrategyBlock → String
  | .named b => b.name
  | .focus name _ _ _ | .structural name _ _ _ => name

def StrategyBlock.target : StrategyBlock → String
  | .named b => b.theoryName
  | .focus _ theoryName _ _ | .structural _ theoryName _ _ => theoryName

def StrategyBlock.renameTheory (f : String → String) : StrategyBlock → StrategyBlock
  | .structural key target vs body => .structural key (f target) vs body
  | .named b => .named {b with theoryName := f b.theoryName}
  | .focus key target vs rs => .focus key (f target) vs rs

@[simp] theorem StrategyBlock.renamed_target (f : String → String) (b : StrategyBlock) :
    (renameTheory f b).target = f b.target := by cases b <;> rfl

@[simp] theorem StrategyBlock.renamed_label (f : String → String) (b : StrategyBlock) :
    (renameTheory f b).label = b.label := by cases b <;> rfl

theorem StrategyBlock.rename_comp (f g : String → String) (b : StrategyBlock) :
    renameTheory g (renameTheory f b) = renameTheory (g ∘ f) b := by cases b <;> rfl

end Mettapedia.GSLT.Control.AuthoredEvaluation.Named

namespace Mettapedia.GSLT.LanguageDef.ModuleSource
open Control.AuthoredEvaluation.Named (StrategyBlock)

/-- Local declarations have their own scope. The module algebra and its
library keep using the presentation carried by this document. -/
structure Document where
  presentation : Module
  strategies : List StrategyBlock
  deriving Repr

inductive StrategyError where
  | missing (target name : String)
  | ambiguous (target name : String) (occurrences : Nat)
  deriving Repr, DecidableEq

def matching (blocks : List StrategyBlock) (target name : String) :=
  blocks.filter (fun b => b.target == target && b.label == name)

def selectStrategy (blocks : List StrategyBlock) (target name : String) : Except StrategyError StrategyBlock :=
  match matching blocks target name with
  | [] => .error (.missing target name)
  | [b] => .ok b
  | _ :: _ :: more => .error (.ambiguous target name (more.length + 2))

/-- Select the presentation independently of the strategy. A named theory
supplied by the caller is applied to no arguments, while a written entry
preserves its arguments. A single local theory is the implicit entry. -/
def Document.atTheory (d : Document) (overrideName : Option String := none) : Option Module :=
  match overrideName, d.presentation.entry, d.presentation.theories with
  | some name, _, _ => some { d.presentation with entry := some (name.splitOn ".",[]) }
  | none, some _, _ => some d.presentation
  | none, none, [t] => some { d.presentation with entry := some ([t.name],[]) }
  | none, none, _ => none

end Mettapedia.GSLT.LanguageDef.ModuleSource
