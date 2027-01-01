module

public import Mettapedia.GSLT.Compilation.ModuleProgram
public import Mettapedia.GSLT.Compilation.CompiledDemandRunner
public import Mettapedia.GSLT.Compilation.SortCheckingPolicies

/-! # Static type queries for an authored module

A type query needs the grammar even when the presentation has no rewrites.
The static program selects the compiler's existing typing and collection
clauses independently of the object move relations. Its answers include
the existential context extension used by the source typing judgment.
-/

@[expose] public section

namespace Mettapedia.GSLT.Compilation.ModuleTyping

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Engine (RelationEnv)
open Mettapedia.GSLT.LanguageDef.WellSorted (HasType FreeTypeContext)
open Mettapedia.GSLT.Compilation.Uniform
open DemandTransformation (Clause Moded Derives Moves)
open TypingClauses (TypedProgram typedRelation contextRow typeRow)
open RootRewritesOnTheStep (encode)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.NamesOnTheStep (Expr)

def clauses (language : LanguageDef.Source) : List Clause :=
  EquationRules.collectionClauses ++ EquationRules.lawProgramClauses language

private theorem moded (language : LanguageDef.Source) : ∀ c ∈ clauses language, Moded c := by
  intro c member
  rcases List.mem_append.mp member with h | h
  · exact EquationRules.collectionClauses_moded c h
  · exact EquationRules.lawProgramClauses_moded language c h

private theorem typed (language : LanguageDef.Source) :
    TypedProgram language (DemandRules.premiseRelations RelationEnv.empty language) (clauses language) := by
  apply CollectionLaws.LawProgram.typed
  apply EquationRules.lawProgram_of (fun _ h => List.mem_append_right _ h) _
    _ (EquationRules.premiseRelations_names RelationEnv.empty language)
  · apply EquationRules.collectionProgram_of (fun _ h => List.mem_append_left _ h)
    intro c member
    rcases List.mem_append.mp member with h | h
    · exact Or.inl h
    · right; right
      rcases EquationRules.lawProgramClauses_relation h with
        ⟨_,h,_⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h,_⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h,_⟩ | ⟨_,h⟩ <;> omega
  · intro c member
    rcases List.mem_append.mp member with h | h
    · right; left
      rcases EquationRules.collectionClauses_relation h with ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ | ⟨_,h⟩ <;> rw [h] <;> decide
    · exact Or.inl h

/-- The actual read-and-produce Transform rules for formation queries. -/
def rules (entry : ModuleProgram.Entry) : ModuleProgram.Target :=
  DemandRunner.readRules (clauses entry.language) [typedRelation]

/-- A typing query reads the label-free representative of its input. -/
def input (bound : List TypeExpr) (term : Pattern) (type : TypeExpr) : Expr :=
  .app (contextRow bound) (.app (encode term.eraseBinderMetadata) (typeRow type))

/-- Execute the selected type query for a bounded number of saturation rounds. -/
def answers (entry : ModuleProgram.Entry) (bound : List TypeExpr) (term : Pattern) (type : TypeExpr)
    (fuel : Nat) : List Expr :=
  DemandRunner.successors (DemandPremises.source RelationEnv.empty entry.language)
    (clauses entry.language) [typedRelation] (input bound term type) fuel

theorem answers_iff (entry : ModuleProgram.Entry) (bound : List TypeExpr) (term : Pattern) (type : TypeExpr) :
    (∃ fuel, Expr.sym 0 ∈ answers entry bound term type fuel) ↔
      ∃ (free : FreeTypeContext) (extra : List TypeExpr), HasType entry.language free (bound ++ extra) term type := by
  unfold answers
  rw [DemandRunner.moves_iff _ (moded _)]
  simpa [Moves,input] using TypingClauses.typed_eraseBinderMetadata_iff (typed entry.language) bound term type

/-- Every fast-path decision about the expected type agrees with the eventual
answer of the emitted rules, at the exact context admitted by that policy. -/
theorem direct_iff {entry : ModuleProgram.Entry} {strategy free bound term type decision}
    (settled : SortCheckingPolicies.directAnswer? strategy entry.language free bound term type = some decision) :
    decision = true ↔ ∃ fuel, Expr.sym 0 ∈ answers entry bound term type fuel := by
  rw [answers_iff, ← TypingClauses.typed_eraseBinderMetadata_iff (typed entry.language)]
  exact SortCheckingPolicies.directAnswer?_correct (typed entry.language) settled

end Mettapedia.GSLT.Compilation.ModuleTyping
