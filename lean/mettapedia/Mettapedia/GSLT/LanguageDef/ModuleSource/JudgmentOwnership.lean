module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.AnnotatedModules

/-!
# Judgment declarations at their original module positions

Consecutive proof sections can occur before, between or after ordinary
declarations. The count of earlier object blocks determines which later
exports and replacements act on a section. Erasing these positions
recovers the original readback of declarations grouped by owner.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.Owned

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open LbnfDecode (Decode node list token)
open Judgments (Blocks)

def combine (parts : List (Placement Blocks)) : Blocks :=
  ⟨parts.flatMap (·.declaration.declarations),parts.flatMap (·.declaration.formation),
    parts.flatMap (·.declaration.inferences)⟩

def grouped (src : Source Blocks) : List (String × Blocks) :=
  src.declarations.map fun p => (p.1,combine p.2)

def layout (items : List Atom) : Decode (List (Placement Blocks)) := do
  let mut count := 0
  let mut positions := #[]
  for item in items do
    let (claims,terms) ← Judgments.Decode.splitBlocks [item]
    if terms.isEmpty then positions := positions.push (Placement.mk count claims)
    else count := count + 1
  return positions.toList

def theoryLayout (item : Atom) : Decode (String × List (Placement Blocks)) := do
  let ("MTheory",[name,_,expr]) ← node (← DefinitionSyntax.theory item) | throw "missing theory owner"
  let items ← match ← node expr with
    | ("MExtend",[_,first,more]) | ("MBlocks",[first,more]) => pure (first :: (← list more))
    | _ => pure []
  return (← token name,← layout items)

def read (tree : Atom) : Decode (Source Blocks) := do
  let (doc,statements) ← Judgments.Decode.annotated tree
  let (_, _ :: _ :: theories :: _) ← node tree | throw "missing theory list"
  let src : Source Blocks := ⟨doc,← (← list theories).mapM theoryLayout⟩
  unless grouped src = statements do throw "the proof blocks disagree with their owner positions"
  return src

theorem projected {tree : Atom} {src : Source Blocks} (ok : read tree = .ok src) :
    Judgments.Decode.annotated tree = .ok (src.document,grouped src) := by
  unfold read at ok
  simp only [Bind.bind,Except.bind] at ok
  split at ok
  · contradiction
  · rename_i received
    split at ok
    · contradiction
    · split at ok
      · split at ok
        · contradiction
        · split at ok
          · contradiction
          · split at ok
            · rename_i same
              cases ok
              rw [same,received]
            · contradiction
      · contradiction

end Mettapedia.GSLT.LanguageDef.ModuleSource.Owned

#print axioms Mettapedia.GSLT.LanguageDef.ModuleSource.Owned.projected
