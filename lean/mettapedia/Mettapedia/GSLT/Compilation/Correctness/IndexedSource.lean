module

public import Mettapedia.GSLT.Compilation.Correctness.ModuleDependentFamilies
public import Mettapedia.GSLT.Compilation.Correctness.CoherentReplacementSourceEntries

/-!
# Selecting indexed declarations as a grammar

The common dependent projection retains each complete operation
telescope. Here the grammar also observes the family head sorts.
An optional selection overrides only the entry application.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndexedSource

open Mettapedia.GSLT.LanguageDef
open ModuleSource
open InductiveSyntax (Binder)
open ContextualOperationDeclarations (Operation Argument)

abbrev Library := DependentFormation.Library
abbrev Choice := Path × List Expr

def operationScoped (op : Operation) : Bool :=
  decide (op.arguments.map Argument.name).Nodup && op.arguments.all fun a =>
    decide (a.locals.map Binder.name).Nodup

theorem operationScoped_iff (op : Operation) :
    operationScoped op ↔ (op.arguments.map Argument.name).Nodup ∧
      ∀ a ∈ op.arguments, (a.locals.map Binder.name).Nodup := by
  simp [operationScoped]

def choose (m : ModuleData) (pick : Option Choice) : ModuleData :=
  {m with entry := pick <|> m.entry}

def select (lib : Library) (m : ModuleData) (pick : Option Choice := none)
    (policy : ApplicationPolicy := .nominal) : Except Error (String × Value) :=
  DependentFormation.select lib (choose m pick) policy .grammar

theorem provenance {lib : Library} {m : ModuleData} {pick : Option Choice} {policy : ApplicationPolicy}
    {owner : String} {v : Value} (selected : select lib m pick policy = .ok (owner,v)) :
    CoherentInterpretations.ReplacementSource.Built v := by
  obtain ⟨path,xs,_,ran⟩ := DependentFormation.select_iff.mp selected
  exact CoherentInterpretations.ReplacementSource.applied (policy := policy)
    _ _ path (DependentFormation.asExpressions .grammar xs) _ ran

#print axioms provenance

end Mettapedia.GSLT.Compilation.Correctness.IndexedSource
