module

public import Mettapedia.GSLT.Compilation.EvaluationClosedPremiseJoins
public import Mettapedia.GSLT.Compilation.EvaluationConstructorEquality

/-! # Checking the sorts of a raw guest rule

The source rank and premise interface come from the closed-premise
compiler. This check also types each premise reply and the rule result
at the sorts fixed by its constructor signature.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.ClosedPremises.SourceTyping
open Mettapedia.OSLF.MeTTaIL Syntax
open ConstructorEquality (sortedPattern)
open ConstructorEquality.Wire (signature)
open ConstructorEquality.Probe (sortOf)

def sortedArm (l : LanguageDef.Source) (a : Arm) : Bool :=
  match a.rule.left with
  | .apply h _ =>
    (signature l h).any fun (s,_) =>
      sortedPattern (signature l) (sortOf a.rule) s a.rule.left &&
      sortedPattern (signature l) (sortOf a.rule) s a.rule.right &&
      a.qs.all (fun q => sortedPattern (signature l) (sortOf a.rule) (sortOf a.rule q.input) q.target)
  | _ => false

structure Checked (l : LanguageDef.Source) where
  program : ClosedPremises.Program l
  sorted : ∀ a ∈ program.arms, sortedArm l a = true

def check (l : LanguageDef.Source) : Except String (Checked l) := do
  let program ← ClosedPremises.compile l
  match found : program.arms.find? (fun a => ! sortedArm l a) with
  | some a => throw s!"{a.rule.name}: a raw rule has a term outside its constructor sort"
  | none => return ⟨program,fun a member => by
      have ok := List.find?_eq_none.mp found a member
      simpa using ok⟩

end Mettapedia.GSLT.Compilation.ClosedPremises.SourceTyping
