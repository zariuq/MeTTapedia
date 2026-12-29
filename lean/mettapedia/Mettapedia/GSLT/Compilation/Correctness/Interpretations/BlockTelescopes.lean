module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.JudgmentTelescopes
public import Mettapedia.Data.ScopedString

/-!
# Typed introduction of variable-width abstractions

Each width supplies one polymorphic operation. Its first two arguments
are the domain and codomain. Transporting an abstraction to another
constructor or instantiating the sort of a term preserves that head.
Abstractions at different widths retain separate telescopes.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.GSLT.LanguageDef
open ModuleSource
open ContextualOperationDeclarations (Operation)
open JudgmentTelescopes (blockType)

def packName (k : Nat) : String := ScopedString.encode k "$$pack"

theorem packing_unique {m n : Nat} : packName m = packName n ↔ m = n := by
  simp [packName,ScopedString.encode_equal_iff]

theorem packing_private (k : Nat) (x : String) : packName k ≠ Pattern.literalHead x := by
  intro eq
  have chars := congrArg String.toList eq
  unfold Pattern.literalHead at chars
  split at chars
  · simp [packName,ScopedString.encode] at chars
  · rename_i h
    simp [packName,ScopedString.encode] at chars
    exact h _ chars.symm

theorem family_private (x : String) : JudgmentTelescopes.blockName ≠ Pattern.literalHead x := by
  intro eq
  have chars := congrArg String.toList eq
  unfold Pattern.literalHead at chars
  split at chars
  · simp [JudgmentTelescopes.blockName] at chars
  · rename_i h
    simp [JudgmentTelescopes.blockName] at chars
    exact h _ chars.symm

def locals (a : InductiveSyntax.Term) (n : Nat) : List InductiveSyntax.Binder :=
  (List.range n).map fun i => ⟨s!"i{i}",a⟩

def packing (k : Nat) : Operation :=
  ⟨packName k,[⟨"domain",[],.name "Type"⟩,⟨"body",[],.name "Type"⟩,
    ⟨"value",locals (.name "domain") k,.name "body"⟩],blockType (.name "domain") (.name "body")⟩

theorem packed_telescope (k : Nat) :
    (packing k).arguments.map (fun arg => (arg.locals.map (·.type),arg.result)) =
      [([],.name "Type"),([],.name "Type"),(List.replicate k (.name "domain"),.name "body")] := by
  simp [packing,locals,Function.comp_def]

/-- At a polymorphic constructor the sort of a field may refer to a
previous argument. Resolve it at the very same application. -/
def actual (env : List (String × Pattern)) : InductiveSyntax.Term → Option Pattern
  | .name x => return (env.lookup x).getD (.apply x [])
  | .app f x => do
    let .apply head args ← actual env f | none
    return .apply head (args ++ [← actual env x])
  | .arrow a b => return .apply "Arrow" [← actual env a,← actual env b]
  | .pi .. | .project .. => none

def fieldType : InductiveSyntax.Term → Option (InductiveSyntax.Term × InductiveSyntax.Term)
  | .app (.app (.name f) a) b => if f == JudgmentTelescopes.blockName then some (a,b) else none
  | _ => none

theorem fieldType_iff {t a b : InductiveSyntax.Term} :
    fieldType t = some (a,b) ↔ t = blockType a b := by
  unfold fieldType
  split
  · split <;> simp_all [blockType]
  · rename_i no
    exact iff_of_false (by simp) (no _ _ _)

structure Profile where
  domain : Pattern
  body : Pattern
  count : Nat
  deriving DecidableEq

def profile (env : List (String × Pattern)) (t : InductiveSyntax.Term) (x : Pattern) : Option Profile := do
  let (a,b) ← fieldType t
  let .multiLambda k _ _ := x | none
  return ⟨← actual env a,← actual env b,k⟩

theorem at_parameter (x : String) (s : Pattern) (k : Nat) (xs : List String) (p : Pattern) :
    profile [(x,s)] (blockType (.name x) (.name x)) (.multiLambda k xs p) = some ⟨s,s,k⟩ := by
  simp [profile,fieldType,blockType,actual]

#print axioms packing_unique
#print axioms packed_telescope
#print axioms fieldType_iff
#print axioms at_parameter

end Mettapedia.GSLT.Compilation.Correctness.IndCompiler.Contextual.Blocks
