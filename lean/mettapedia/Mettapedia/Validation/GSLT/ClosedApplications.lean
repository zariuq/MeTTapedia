module

public import Mettapedia.GSLT.Compilation.Correctness.Binding.FormationDepth
public import Mettapedia.Validation.GSLT.DependentMovement
public import Mettapedia.Validation.GSLT.DeclarationChoices
public import Mettapedia.Validation.GSLT.MovementProofs

/-!
# Closed applications of the judgment examples

Choose a closed theory by its authored name. The selected predecessor
slice determines whether its parameters require a dependent telescope.
The selected movement and inference clauses are formed together,
including in the presence of dependent families. The sort parameters
of a judgment are the first fields of its telescope. A rigid index
mismatch is a refutation. Failure to find a typing certificate
remains unresolved. A theory that has no reading is listed with the
reason.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Validation.GSLT.ClosedApplications

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list)

abbrev Ordinary := ModuleGrammar.Movements.Assembly
abbrev Indexed := DependentJudgments.Motion.Theory

def theories (tree : Atom) : Decode (List (Theory × List Atom)) := do
  let (_, _ :: _ :: items :: _) ← node tree | throw "missing local declarations"
  (← list items).mapM ParametricAssembly.theory

def roots (tree : Atom) : Decode (List String) := do
  return (← theories tree).filterMap fun (t,_) =>
    if t.params.isEmpty then some t.name else none

def indexed (tree : Atom) (name : String) : Decode Bool := do
  let selected ← TheorySelection.retain tree [name]
  for (_,blocks) in ← theories selected do
    for block in blocks do
      match ← node block with
      | ("BInductives",_) | ("BOperations",_) => return true
      | ("BJudgments",[items]) | ("BInferences",[items]) =>
        for item in ← list items do
          let (label,_) ← node item
          if label.startsWith "JTelescope" || label.startsWith "ITelescope" ||
            label.endsWith "Poly" then return true
      | _ => pure ()
  return false

namespace Checks

open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments

inductive Outcome where
  | ordinary (result : Ordinary)
  | indexed (l : Indexed) (certificate : Receipts l.declarations)
      (checked : replay l.entry l.declarations certificate)
  | refused (l : Indexed) (different : Motion.refuted l)

def read (tree : Atom) (name : String) : Decode Outcome := do
  if ← indexed tree name then
    let l ← Motion.read [] tree (some name) Motion.infer
    if bad : Motion.refuted l then return .refused l bad
    let some h := propose l.entry (Motion.allowanceFor l.entry l.declarations) l.declarations
      | throw s!"unresolved dependent declaration {name}"
    if ok : replay l.entry l.declarations h then return .indexed l h ok
    throw s!"the dependent certificate does not replay at {name}"
  else
    let source ← Movements.read tree [name]
    return .ordinary (← ModuleGrammar.Movements.select ⟨[],source⟩ 0)

def Valid : Outcome → Prop
  | .ordinary s => FamilyFormation.Admissible s.typed.signature
  | .indexed l .. => l.Formed
  | .refused l _ => ¬ l.Formed

theorem valid (result : Outcome) : Valid result := by
  cases result with
  | ordinary s => exact s.admitted
  | indexed l h good => exact l.verified.mp ⟨h,good⟩
  | refused l bad => exact Motion.refutation bad

end Checks

structure Totals where
  ordinary : Nat := 0
  heads : Nat := 0
  steps : Nat := 0
  equations : Nat := 0
  inferences : Nat := 0
  indexed : Nat := 0
  indexedHeads : Nat := 0
  indexedInferences : Nat := 0
  indexedSteps : Nat := 0
  indexedEquations : Nat := 0
  refused : List String := []
  unread : List (String × String) := []

def add (t : Totals) (owner : String) : Checks.Outcome → Totals
  | .ordinary s =>
    let sites := s.origins.map (·.declaration)
    {t with
      ordinary := t.ordinary + 1
      heads := t.heads + s.typed.signature.judgments.length
      steps := t.steps + sites.countP (fun | .movement m => !m.producesEquation | _ => false)
      equations := t.equations + sites.countP (fun | .movement m => m.producesEquation | _ => false)
      inferences := t.inferences + sites.countP (fun | .inference _ => true | _ => false)}
  | .indexed l .. =>
    let sites := l.source.sites.map (·.statement)
    {t with
      indexed := t.indexed + 1
      indexedHeads := t.indexedHeads + l.judgments.length
      indexedInferences := t.indexedInferences + sites.countP (fun | .inference _ => true | _ => false)
      indexedSteps := t.indexedSteps + sites.countP (fun | .movement m => !m.producesEquation | _ => false)
      indexedEquations := t.indexedEquations + sites.countP (fun | .movement m => m.producesEquation | _ => false)}
  | .refused .. => {t with refused := owner :: t.refused}

def inspect (t : Totals) (file : String) (tree : Atom) : Decode Totals := do
  let mut counts := t
  for name in ← roots tree do
    let owner := file ++ "/" ++ name
    counts := match Checks.read tree name with
      | .ok answer => add counts owner answer
      | .error reason => {counts with unread := (owner,reason) :: counts.unread}
  return counts

end Mettapedia.Validation.GSLT.ClosedApplications
