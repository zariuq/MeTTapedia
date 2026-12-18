module

public import Mettapedia.GSLT.Compilation.Correctness.AuthoredInterpretations

/-!
# Checked readback and interpretation arrows

A replacement is useful even in a context containing untrusted proof
data. First check the source tree, then read the result in the receiving
grammar. Invalid trees cannot become evidence by dropping a key during
readback. Both the translated term and its proof come from the supplied
source proof.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep Match
open LanguageDef.ModuleSource
open Control.OperatorTemplates (term)


open AuthoredStages (Stage)
open AuthoredStages.Structural.Table (unrestricted)
open AuthoredStages.Interpretations (Action Object Arrow)

namespace ReplacementMap

variable {A B : Stage} (m : ReplacementMap A B)

/-- A declaration at a rule port controls the list of expected keys.
Check the entire old list before reading positions in the new one. -/
def certify (x : Pattern) (w : Witness) : Option (Witness × Pattern) := do
  let y ← checkStep .empty A.definition x w
  let d ← m.replay w
  return (d,term m.image.action y)

theorem accepted (x : Pattern) (w : Witness) :
    (m.certify x w).isSome = (checkStep .empty A.definition x w).isSome := by
  unfold certify
  cases h : checkStep .empty A.definition x w with
  | none => rfl
  | some y =>
    obtain ⟨d,seen,_⟩ := m.replayed h
    rw [seen]
    rfl

theorem checked_image {x y : Pattern} {w d : Witness} (ok : m.certify x w = some (d,y)) :
    (∃ t, StepValid .empty A.definition x w t ∧ y = term m.image.action t) ∧
      Carries m.image.action m.checked.rules.index w d ∧
      StepValid .empty B.definition (term m.image.action x) d y := by
  obtain ⟨t,read,rest⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨p,hp,eq⟩ := Option.bind_eq_some_iff.mp rest
  cases eq
  have source := (checkStep_eq_some_iff _ _ _).mp read
  obtain ⟨q,how,yes⟩ := m.checked.rules.raw (Supplies.empty _ .empty) source
  have same : m.replay w = some q := Readback.direct how yes
  obtain rfl := Option.some.inj (hp.symm.trans same)
  exact ⟨⟨t,source,rfl⟩,how,yes⟩

def arrow (ok : m.rawFrames) :
    Arrow (Object.mk (unrestricted A)) (Object.mk (unrestricted B)) :=
  ⟨.permuted m.link,.permutation m.link (m.raw ok)⟩

theorem stored {x y : Pattern} {w d : Witness} (h : m.certify x w = some (d,y)) :
    checkStep .empty B.definition (term m.image.action x) d = some y :=
  (checkStep_eq_some_iff ..).mpr (m.checked_image h).2.2

#print axioms accepted
#print axioms checked_image
#print axioms stored

end ReplacementMap

def interpretation (A B : Stage) (before after : String) :
    Option (Arrow (Object.mk (unrestricted A)) (Object.mk (unrestricted B))) := do
  let m ← select A B before after
  if ok : m.rawFrames then some (m.arrow ok) else none

end Mettapedia.GSLT.Compilation.Correctness.ReplacementInterpretations
