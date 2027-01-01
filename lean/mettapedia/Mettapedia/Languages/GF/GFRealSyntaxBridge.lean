module

public import GFCore.Syntax
public import Mettapedia.OSLF.MeTTaIL.Syntax
public import Mettapedia.OSLF.Formula
public import Mettapedia.OSLF.Framework.TypeSynthesis
public import Mettapedia.OSLF.MeTTaIL.Engine

/-!
# GF Real Syntax → OSLF Bridge

Minimal authoritative bridge for the real GFCore → `LanguageDef.Source` lane.

This file contains only the syntax-side material needed to map generated or
checked GF artifacts into the MeTTaIL DSL:

- `GFCore.CheckedExpr -> Pattern`
- `GFCore.FunDecl / GrammarSig -> LanguageDef.Source`
- the OSLF of the syntax presentation (`gfSyntaxLanguageDef`, `gfSyntaxOSLF`)
- generic soundness lemmas for checked GF trees

It intentionally excludes the legacy authored semantic overlay. That older
overlay remains in `lean/mettapedia/Mettapedia/Languages/GF/OSLFBridge.lean`
for explicitly legacy modules, but trust-critical GF imports should prefer this
file.
-/


@[expose] public section

namespace Mettapedia.Languages.GF.GFCoreOSLFBridge

open GFCore
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.Formula
open Mettapedia.OSLF.Framework.TypeSynthesis
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis

/-- Convert a checked GF tree into the canonical MeTTaIL pattern syntax. -/
def gfCheckedExprToPattern (e : CheckedExpr) : Pattern :=
  match e with
  | .node decl args =>
    .apply decl.name (args.toList.map fun a => gfCheckedExprToPattern a)
termination_by sizeOf e
decreasing_by
  simp_wf
  have h1 := List.sizeOf_lt_of_mem ‹a ∈ args.toList›
  cases args with
  | mk data =>
      simp only [Array.mk.sizeOf_spec] at h1 ⊢
      omega

/-- Lower a GF declaration to a `LanguageDef.Source` grammar rule. -/
def gfFunDeclToGrammarRule (d : FunDecl) : GrammarRule :=
  let indexed := d.argCats.toList.zip (List.range d.argCats.size)
  let params := indexed.map fun (cat, i) =>
    TermParam.simple s!"arg{i}" (TypeExpr.base cat)
  let synPat := indexed.map fun (_, i) =>
    SyntaxItem.nonTerminal s!"arg{i}"
  { label := d.name
  , category := d.resultCat
  , params := params
  , syntaxPattern := synPat }

/-- Kernel-reducible `LanguageDef.Source` construction from a literal function list. -/
def gfFunsListToLanguageDef
    (grammarName : String)
    (funs : List (String × FunDecl))
    (extraTypes : List TypeDecl := [])
    (extraTerms : List GrammarRule := [])
    (rwRules : List RewriteRule := [])
    (eqRules : List Equation := []) : LanguageDef.Source :=
  let allCats := funs.foldl (init := ([] : List String)) fun acc (_, d) =>
    acc ++ d.argCats.toList ++ [d.resultCat]
  let termRules := funs.foldl (init := []) fun acc (_, d) =>
    gfFunDeclToGrammarRule d :: acc
  LanguageDef.Source.ofRows
    grammarName
    ((allCats.eraseDups.map TypeDecl.plain) ++ extraTypes).eraseDups
    (termRules ++ extraTerms)
    eqRules
    rwRules

/-- `LanguageDef.Source` construction from a real GFCore `GrammarSig`. -/
def gfSigToLanguageDef
    (sig : GrammarSig)
    (extraTypes : List TypeDecl := [])
    (extraTerms : List GrammarRule := [])
    (rwRules : List RewriteRule := [])
    (eqRules : List Equation := []) : LanguageDef.Source :=
  let allCats := sig.funs.fold (init := ([] : List String)) fun acc _ d =>
    acc ++ d.argCats.toList ++ [d.resultCat]
  let termRules := sig.funs.fold (init := []) fun acc _ d =>
    gfFunDeclToGrammarRule d :: acc
  LanguageDef.Source.ofRows
    sig.grammar
    ((allCats.eraseDups.map TypeDecl.plain) ++ extraTypes).eraseDups
    (termRules ++ extraTerms)
    eqRules
    rwRules

/-- Authoritative syntax-only `LanguageDef.Source` from a literal GF function list. -/
def gfSyntaxLanguageDefFromList
    (grammarName : String)
    (funs : List (String × FunDecl)) : LanguageDef.Source :=
  gfFunsListToLanguageDef grammarName funs [] [] [] []

/-- Authoritative syntax-only `LanguageDef.Source` from a real `GrammarSig`. -/
def gfSyntaxLanguageDef (sig : GrammarSig) : LanguageDef.Source :=
  gfSigToLanguageDef sig [] [] [] []

/-- Syntax-only rewrite system induced by the real GF grammar. -/
noncomputable def gfSyntaxRewriteSystem (sig : GrammarSig) :=
  langRewriteSystem (gfSyntaxLanguageDef sig) "S"

/-- Syntax-only OSLF layer induced by the real GF grammar. -/
noncomputable def gfSyntaxOSLF (sig : GrammarSig) :=
  langOSLF (gfSyntaxLanguageDef sig) "S"

/-- Galois connection for the syntax-only GF lane. -/
theorem gfSyntaxGrammar_galois (sig : GrammarSig) :
    GaloisConnection
      (langDiamond (gfSyntaxLanguageDef sig))
      (langBox (gfSyntaxLanguageDef sig)) :=
  langGalois (gfSyntaxLanguageDef sig)

open Mettapedia.OSLF.MeTTaIL.Engine
open Mettapedia.OSLF.MeTTaIL.ContextualStep

/-- If `checkLangUsing` reports `sat` on a checked GF tree, semantics hold. -/
theorem gfCheckedExpr_checkSat_sound
    {lang : LanguageDef.Source}
    {I_check : AtomCheck} {I_sem : EquationAtomSem lang}
    (h_atoms : ∀ a p, I_check a p = true → (I_sem a).1 p)
    {fuel : Nat} {node : CheckedExpr} {φ : OSLFFormula}
    (h : checkLangUsing .empty lang I_check fuel
           (gfCheckedExprToPattern node) φ = .sat) :
    scopedLangFormulaSemUsing .empty lang I_sem φ (gfCheckedExprToPattern node) :=
  checkLangUsing_scoped_sound h_atoms h

/-- A checked GF tree that reduces witnesses `◇`. -/
theorem gfCheckedExpr_diamond_of_reduces
    {lang : LanguageDef.Source}
    {φ : EquationPredicate (langGSLT lang)} {node : CheckedExpr} {q : Pattern}
    (hReduce : langReduces lang (gfCheckedExprToPattern node) q)
    (hφ : φ.1 q) :
    langDiamond lang φ (gfCheckedExprToPattern node) := by
  rw [langDiamond_spec]
  exact ⟨q, langReduces_to_semantic lang hReduce, hφ⟩

/-- Membership in the bounded contextual compiler for a checked GF tree
implies the least authored reduction relation. -/
theorem gfCheckedExpr_mem_rewriteAt_implies_reduces
    {lang : LanguageDef.Source} {contextDepth : Nat}
    {node : CheckedExpr} {q : Pattern}
    (h : q ∈ rewriteAt (engineBasePremises RelationEnv.empty) lang contextDepth
      (gfCheckedExprToPattern node)) :
    langReduces lang (gfCheckedExprToPattern node) q :=
  exec_to_langReducesUsing .empty lang
    ⟨contextDepth, h⟩

/-- Practical checked-tree bridge from executable reduction to `◇`. -/
theorem gfCheckedExpr_diamond_of_rewriteAt
    {lang : LanguageDef.Source} {contextDepth : Nat}
    {φ : EquationPredicate (langGSLT lang)} {node : CheckedExpr} {q : Pattern}
    (hExec : q ∈ rewriteAt (engineBasePremises RelationEnv.empty) lang contextDepth
      (gfCheckedExprToPattern node))
    (hφ : φ.1 q) :
    langDiamond lang φ (gfCheckedExprToPattern node) :=
  gfCheckedExpr_diamond_of_reduces
    (gfCheckedExpr_mem_rewriteAt_implies_reduces hExec) hφ

end Mettapedia.Languages.GF.GFCoreOSLFBridge
