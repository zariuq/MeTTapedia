import Mettapedia.Validation.GSLT.ModuleTree
import Mettapedia.Logic.TierZero.Certification.ReconstructionSource
import Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource
import Mettapedia.GSLT.LanguageDef.ModuleSource.Elaborate
import Lean

/-!
Run from the Lean package with CETTA_ROOT set to the CeTTa checkout.
Read the three proof modules through the grammar parser and compare
the decoded inference data with LeanHypothetical, before evaluation of
any object-language term. The comparison is an executable source check.
-/

set_option autoImplicit false
set_option maxRecDepth 8192

namespace CheckJudgmentSources

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Logic.TierZero.Adequacy.LeanHypothetical (leanDecls leanRows)

def inspect : IO Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throw (IO.userError "set CETTA_ROOT")
  let mut library : List (String × Module) := []
  for name in ["LeanLogic", "LeanLogicFixtures", "LeanLogicFormationBlindWitness"] do
    let file := name ++ ".module"
    let tree ← readTree root ("../../metta/gslt/module/" ++ file)
    let (src, evidence) ← IO.ofExcept (document tree)
    let theory := fun n => evidence.lookup n
    if name == "LeanLogic" then
      unless evidence = Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource.LeanLogic.judgments do
        throw (IO.userError "the grammar and module commands read different judgments")
      let some base := theory "Lean" | throw (IO.userError "missing Lean")
      unless base.formation = [("Expr","eq")] do throw (IO.userError "unexpected formation judgment")
      let some ext := theory "LeanExt" | throw (IO.userError "missing LeanExt")
      unless ext.declarations.map (·.name) == ["vlookup","fstep","levelZero","neverProp"] &&
          ext.inferences.map (·.name) == ["VarZeta","Let","Zeta","FstepFree","FstepProp"] do
        throw (IO.userError "unexpected extension signature")
    if name == "LeanLogicFixtures" then
      let some fixtures := theory "Environment" | throw (IO.userError "missing environment")
      unless fixtures.inferences.map (·.name) =
          ["LevelZero","LevelOne","LevelScheme","ConstNat","ConstNatZero","ConstId"] do
        throw (IO.userError "unexpected environment")
    for (n,data) in evidence do
      IO.println s!"{name}.{n} {data.declarations.length} declarations {data.inferences.length} inferences {repr data.formation}"
      if name == "LeanLogic" && n == "Lean" then
        unless data.declarations = leanDecls do throw (IO.userError "judgments disagree")
        unless data.inferences = leanRows do
          for (actual,expected) in data.inferences.zip leanRows do
            unless actual = expected do throw (IO.userError s!"{repr actual} versus {repr expected}")
          throw (IO.userError "different number of inferences")
        let some beta := data.inferences.find? (·.name == "Beta") | throw (IO.userError "missing Beta")
        let changed := data.inferences.map fun rule =>
          if rule.name == "Beta" then {beta with premises := beta.premises.reverse} else rule
        if changed = leanRows then throw (IO.userError "lost order of Beta premises")
    match elaborate library src with
    | .error e => throw (IO.userError s!"{file} {repr e}")
    | .ok l =>
      let expected := match name with
        | "LeanLogic" => (13,0)
        | "LeanLogicFixtures" => (16,0)
        | _ => (16,1)
      unless (l.terms.length,l.equations.length) == expected do
        throw (IO.userError s!"unexpected language inventory for {name}")
      IO.println s!"{file} {l.terms.length} constructors {l.equations.length} equations"
    library := (file,src) :: library

#eval inspect

/-- Exercise the ordinary module frontend on independent edits of the text.
A change to the entry, a binder, a formal's argument, a formation annotation,
or a premise order must be visible to the core correspondence check. -/
unsafe def inspectEdits : Lean.Elab.Command.CommandElabM Unit := do
  let file := "../../metta/gslt/module/LeanLogic.module"
  let text ← IO.FS.readFile file
  let agrees := fun s => do
    let (m, bs) ← Judgments.Commands.readJudgmentText s
    let core := Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource.core? m bs
    return decide (Mettapedia.Logic.TierZero.Adequacy.LeanLogicSource.rules? core = some leanRows)
  unless ← agrees text do throwError "authored core does not agree"
  let edits :=
    [("entry", "theory Lean()", "theory Extended()"),
     ("binding", "^x.b:[Expr -> Expr]", "b:Expr"),
     ("formal argument", "?B[a]", "?B[f]"),
     ("formation", "Formation { Expr : eq; }", "Formation { Expr : lookup; }"),
     ("premise order", "eq(a, b, T), eq(b, c, T)", "eq(b, c, T), eq(a, b, T)"),
     ("assumption", "with lookup(x, A)", "with lookup(x, C)")]
  for (label,before,after) in edits do
    let variant := text.replace before after
    if variant == text then throwError "no source change for {label}"
    if ← agrees variant then throwError "undetected source change for {label}"
  IO.println s!"Core correspondence distinguished {edits.length} source edits."

#eval inspectEdits

/-- Exercise the grammar reader against the four authored state operations. -/
unsafe def inspectReconstruction : Lean.Elab.Command.CommandElabM Unit := do
  let some root ← IO.getEnv "CETTA_ROOT" | throwError "set CETTA_ROOT"
  let file := "../../metta/gslt/module/ProofReconstruction.module"
  let tree ← readTree root file
  let (_,evidence) ← IO.ofExcept (document tree)
  unless evidence = Mettapedia.Logic.TierZero.ReconstructionSource.ProofReconstruction.judgments do
    throwError "reconstruction inference data disagree"
  let text ← IO.FS.readFile file
  let agrees := fun s => do
    let (m,bs) ← Judgments.Commands.readJudgmentText s
    return decide (Mettapedia.Logic.TierZero.ReconstructionSource.read? m bs =
      some Mettapedia.Logic.TierZero.ReconstructionSource.rules)
  unless ← agrees text do throwError "reconstruction source mismatch"
  for (before,after) in [("\"readChildren\"(s)", "\"applyRule\"(s)"),
      ("accepts(\"finished\"(s))","accepts(s)")] do
    if ← agrees (text.replace before after) then throwError "undetected reconstruction edit"
  IO.println "Reconstruction correspondence distinguished both source edits."

#eval inspectReconstruction


/-- Check the other judgment modes on a standalone theory without an explicit base. -/
unsafe def inspectModes : Lean.Elab.Command.CommandElabM Unit := do
  let (_, [("Rules", blocks)]) ← Judgments.Commands.readJudgmentText
      "Module JD {
        Theory Rules() {
          Types { A; B; }
          Terms { \"pair\". fresh:A, with:A |- \"pair\" fresh with : B; }
          Judgments { decideJ(A); outJ(A) -> (B); stepJ(A) ~> (B); convJ(A) == (A); }
          Inferences {
            Observe . a:A, b:B, c:A |
              [A] a /= c, [A] a == c, [A] a ~> c, [A,B] a ~> b,
              [A] a ~>* c, [A,B] a ~>* b |- outJ(a,b);
          }
        }
        theory Rules()
      }" | throwError "expected one theory"
  let a := Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr.base "A"
  let b := Mettapedia.OSLF.MeTTaIL.Syntax.TypeExpr.base "B"
  unless blocks.declarations =
      [⟨"decideJ",[a],[],.ordinary⟩, ⟨"outJ",[a],[b],.ordinary⟩,
       ⟨"stepJ",[a],[b],.step⟩, ⟨"convJ",[a],[a],.equation⟩] do
    throwError "judgment input/output modes disagree"
  let [rule] := blocks.inferences | throwError "expected one inference"
  unless rule.premises =
      [.proving .apart a a (.fvar "a") (.fvar "c"),
       .proving (.holds .equation) a a (.fvar "a") (.fvar "c"),
       .proving (.holds .step) a a (.fvar "a") (.fvar "c"),
       .proving (.holds .step) a b (.fvar "a") (.fvar "b"),
       .proving .path a a (.fvar "a") (.fvar "c"),
       .proving .path a b (.fvar "a") (.fvar "b")] do
    throwError "judgment conditions disagree"

#eval inspectModes

end CheckJudgmentSources
