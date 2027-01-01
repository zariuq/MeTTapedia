module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface

/-! # Projecting a supplier's formation signature

A module with neither binary collection replacements nor lexical
directives determines its type and constructor tables directly from the
written signature. This projection avoids normalizing every rewrite when
certifying an inclusion of formation signatures.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface

open Mettapedia.OSLF.MeTTaIL.Syntax

private theorem declareAlgebras_nil (l : LanguageDef.Source) : declareAlgebras l [] = l := by
  have keep : ∀ (rows : List GrammarRule) (acc : LanguageDef.Source),
      rows.foldl (extractAlgebra l []) acc = acc := by
    intro rows
    induction rows with
    | nil => intro acc; rfl
    | cons h t ih =>
      intro acc
      simp only [List.foldl_cons,ih]
      simp [extractAlgebra]
  exact keep _ _

def compactSignature (value : Value) : LanguageDef.Source :=
  let written : LanguageDef.Source := { LanguageDef.Source.empty "" with
    «types» := value.entries.filterMap fun i => match i.body with | .sort d => some d | _ => none
    terms := value.entries.filterMap fun i => match i.body with | .term r => some r | _ => none }
  let grammar := keepDeclaredBare value.declaredBare (retainSharedCollectionLabels written [])
  { LanguageDef.Source.empty "signature" with
    «types» := grammar.types ++ implicitSorts grammar
    terms := grammar.terms.map Mettapedia.OSLF.MeTTaIL.CoreReduction.canonicalGrammarRule }

theorem compactSignature_correct (n : String) (v : Value) (basic : v.binaryCollections = []) (plain : v.lexical = []) :
    ({ LanguageDef.Source.empty "signature" with «types» := (represent n v).types, terms := (represent n v).terms } : LanguageDef.Source) =
      compactSignature v := by
  have noBinary : binaryCollectionLabels v = [] := by simp [binaryCollectionLabels,basic]
  simp only [represent,normalizeSyntax,flatten,presented,noBinary,presentationGrammar,plain,List.isEmpty_nil,ite_true,declareAlgebras_nil]
  rfl

/-- All other signatures retain the complete original representation pass. -/
theorem supplied_projection (lib : List (String × Module)) (m : Module) (p : Path) (args : List Expr) :
    suppliedSignature lib m p args =
      (applyTheory lib m p args).toOption.map (fun (n,v) =>
        if v.binaryCollections.isEmpty && v.lexical.isEmpty then compactSignature v else
        { LanguageDef.Source.empty "signature" with «types» := (represent n v).types, terms := (represent n v).terms }) := by
  unfold suppliedSignature
  cases h : (applyTheory lib m p args).toOption with
  | none => rfl
  | some pair =>
    obtain ⟨n,v⟩ := pair
    simp only [Option.map_some,Option.some.injEq]
    split
    · rename_i h
      rw [Bool.and_eq_true,List.isEmpty_iff,List.isEmpty_iff] at h
      exact compactSignature_correct _ _ h.1 h.2
    · rfl

end Mettapedia.GSLT.LanguageDef.ModuleSource.StaticInterface
