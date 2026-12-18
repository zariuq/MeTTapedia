module

public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSourceSites
public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementControls

/-!
# A shared import followed by a sort export and two replacements

The application takes the previously parsed Mid theory as an argument
and joins the same instance with itself. The second replacement sees
both the new sort and the first replacement's name. Changing just the
requested name gives a missing-constructor diagnostic at that same input.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource.Controls

open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.ModuleSource.SignatureInterpretation (renameGrammarRuleSort)
open Mettapedia.GSLT.LanguageDef.ModuleSource.InterpretationControls (nestedPairRule nestedSwapRule)
open Mettapedia.GSLT.LanguageDef.ModuleSource.ReplacementTransport (checkTermLabelsCoherent)
open CoherentInterpretations.Replacement.Controls (mislabeled wrong_key)

def library : List (String × ModuleData) := [("Base", NestedDerivedMid.module)]

def prefixModule : ModuleData :=
  mkModule [mkImport "Base" "dep"] "Client"
    [mkTheory "Clone" [mkParam "arg" ["dep","Mid"]]
      (.letIn "same" (.ref "arg") (.join (.ref "same") (.ref "same")))] none

def site : Site where
  base := some (.apply ["Clone"] [.apply ["dep","Mid"] []])
  earlier := [.exports [mkExport "T" (some "U")]]
  prior := [mkReplacement "Pair" (renameGrammarRuleSort "T" "U" nestedSwapRule)]
  row := mkReplacement "Swap" { renameGrammarRuleSort "T" "U" nestedPairRule with label := "Final" }
  remaining := []
  later := [.exports [mkExport "U" none]]

def client : ModuleData :=
  { prefixModule with theories := prefixModule.theories ++ [mkTheory "Use" [] site.whole]
                      entry := some (["Use"],[]) }

def env := (theoriesOf library 2 prefixModule).toOption.getD []
theorem prepared : theoriesOf library 2 prefixModule = .ok env := by rfl

def labels (v : Value) := (termRules v.entries).map fun g => (g.label,g.category)

theorem application :
    (applyTheory library client ["Use"] []).toOption.map (fun p => (p.1,labels p.2)) =
      some ("Client.Use",[("Box","U"),("Final","U"),("Bind","U")]) := by
  decide +kernel

theorem body : ∃ v, evalExpr ⟨env,[]⟩ 0 site.whole 1 = .ok (v,3) := by
  have ran : (evalExpr ⟨env,[]⟩ 0 site.whole 1).toOption.map Prod.snd = some 3 := by decide +kernel
  cases result : evalExpr ⟨env,[]⟩ 0 site.whole 1 with
  | error bad => rw [result] at ran; contradiction
  | ok p =>
    rw [result] at ran
    exact ⟨p.1, congrArg Except.ok (Prod.ext rfl (Option.some.inj ran))⟩

theorem actual_input :
    ∃ before after,
      evalExpr ⟨env,[]⟩ 0 site.prefixExpr 1 = .ok (before,3) ∧
      labels before = [("Box","U"),("Swap","U"),("Bind","U")] ∧
      elaborateReplacement before site.row = .ok after ∧
      checkTermLabelsCoherent before ∧ checkTermLabelsCoherent after ∧
      elaborateReplacement before {site.row with old := "Pair"} = .error (.replaceMissing "Pair") := by
  have ready := theories (policy := .nominal) library 2 prefixModule _ prepared
  obtain ⟨_,ran⟩ := body
  obtain ⟨before,after,first,middle,_,prior,post⟩ :=
    site.occurred (s := ⟨env,[]⟩) ready (fun _ h => nomatch h) ran
  refine ⟨before,after,first,?_,middle,prior.keys,post.keys,?_⟩
  · have read : (evalExpr ⟨env,[]⟩ 0 site.prefixExpr 1).toOption.map (fun p => labels p.1) =
        some [("Box","U"),("Swap","U"),("Bind","U")] := by decide +kernel
    rw [first] at read
    exact Option.some.inj read
  · have absent : (evalExpr ⟨env,[]⟩ 0 site.prefixExpr 1).toOption.map (fun p =>
        p.1.entries.any (·.label == (.term,"Pair"))) = some false := by decide +kernel
    rw [first] at absent
    have miss : before.entries.find? (·.label == (.term,"Pair")) = none :=
      List.find?_eq_none.mpr (List.any_eq_false.mp (Option.some.inj absent))
    unfold elaborateReplacement
    rw [miss]

/-- The record with an incorrect key accepted by the standalone edit
cannot arise by any of the object-building operations. -/
theorem unreachable : ¬ Built mislabeled := by
  intro built
  exact Bool.false_ne_true (wrong_key.2.1.symm.trans built.keys)

#print axioms application
#print axioms actual_input
#print axioms unreachable

end Mettapedia.GSLT.Compilation.Correctness.CoherentInterpretations.ReplacementSource.Controls
