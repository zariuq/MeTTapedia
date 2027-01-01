module

public import Mettapedia.GSLT.LanguageDef.FormationFibred.AddressSorts
public import Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts.ScopedFrames

/-!
# The scoped addressed step keeps formation

The scoped encoding makes binders and collections nodes, and the scoped step contracts at an address
the frame set allows (`ScopedFramed`). On the encoding of a pattern it is exactly the framed step at
that address, and its result is the encoding of the framed step's result (`scoped_framedAt_iff`).
So on the encoding of a term formed at a base sort, over a sorted declaration:
* the step lands on the encoding of a term formed at the same sort, for any root that keeps
  formation at every sort (`scopedFramed_formed_carriers`);
* rooted in the authored steps, it is a fibred conversion over the checked signature
  (`scopedFramed_formed_checked`);
* the declarations the checked source term gives along the address are defined and read the type
  of the step's holes (`scopedFramed_reads`).

None of these uses determinism. Under determinism the conversion is also one over the searched
signature (`scopedFramed_formed`).
-/

set_option autoImplicit false

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.FormationFibred.Authored

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.ContextualStep (BasePremiseEvaluator)
open Mettapedia.GSLT.LanguageDef.WellSorted
open Mettapedia.GSLT.Control (FrameSet FramedAt)
open Mettapedia.GSLT.Compilation.Hosting.EvaluationContexts (ScopedFramed scoped_framedAt_iff)
open Mettapedia.GSLT.Compilation.EvaluationScopedValues (scope)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ScopedPositions
  (Address)
open Mettapedia.Logic.Relation.Fibred

section

variable {language : LanguageDef.Source} (check : declaredSortedCheck language = true)
include check

/-- **The scoped step keeps formation**, for any root that keeps formation at every sort. -/
theorem scopedFramed_formed_carriers {root : Pattern → Pattern → Prop}
    (rootFormed : ∀ {s r r'}, root r r' → Formed language s r → Formed language s r')
    {s : Index} (base : BaseSort s) {a : Pattern} {p : Address} {z : Tree}
    (formed : Formed language s a)
    (step : ScopedFramed (FrameSet.declared language) root (scope a) p z) :
    ∃ b, z = scope b ∧ Formed language s b := by
  obtain ⟨b, at', same⟩ := (scoped_framedAt_iff _ _ a p z).mp step
  exact ⟨b, same.symm, framedAt_formed_carriers check rootFormed at' base formed⟩

/-- **The scoped step is a fibred conversion**: rooted in the authored steps, from the encoding of a
term formed at a base sort, it lands on the encoding of a term formed there, converted to the start
over the checked signature. -/
theorem scopedFramed_formed_checked (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (framesChecked language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a : Pattern} {p : Address} {z : Tree}
    (ha : Formed language s a)
    (step : ScopedFramed (FrameSet.declared language) (sortedRoot base language) (scope a) p z) :
    ∃ b, z = scope b ∧ ∃ hb : Formed language s b, Conversion ((signatureChecked language).declaration
      ((signatureChecked language).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨b, at', same⟩ := (scoped_framedAt_iff _ _ a p z).mp step
  obtain ⟨hb, conversion⟩ := framedAt_formed_checked check base noSets baseSort ha at'
  exact ⟨b, same.symm, hb, conversion⟩

/-- **The witness reads the scoped step's holes**: along a scoped step from the encoding of a term
formed at a base sort, the declarations the checked source term gives are defined, and the type read
from them is a base type, the type of the step's holes. -/
theorem scopedFramed_reads {root : Pattern → Pattern → Prop} {s : Index} (base : BaseSort s)
    {a : Pattern} {p : Address} {z : Tree} (formed : Formed language s a)
    (step : ScopedFramed (FrameSet.declared language) root (scope a) p z) :
    ∃ via t, viaChecked language s.1 [] s.2 a p = some via ∧
      typeAtVia language s.2 a p via = some t ∧ isBase t = true ∧
      HoleAt language (framesChecked language) s a p t := by
  obtain ⟨b, at', -⟩ := (scoped_framedAt_iff _ _ a p z).mp step
  exact typeAtVia_of_framedAt check at' base formed

end

/-- **Under determinism, the scoped step is a conversion over the searched signature.** -/
theorem scopedFramed_formed {language : LanguageDef.Source} (deterministic : Deterministic language)
    (check : declaredSortedCheck language = true) (base : BasePremiseEvaluator)
    (noSets : ∀ s elems rest i, (frames language).element s .hashSet elems rest i = none)
    {s : Index} (baseSort : BaseSort s) {a : Pattern} {p : Address} {z : Tree}
    (ha : Formed language s a)
    (step : ScopedFramed (FrameSet.declared language) (sortedRoot base language) (scope a) p z) :
    ∃ b, z = scope b ∧ ∃ hb : Formed language s b, Conversion ((signature language deterministic).declaration
      ((signature language deterministic).induced (laws base language))) s ⟨a, ha⟩ ⟨b, hb⟩ := by
  obtain ⟨b, at', same⟩ := (scoped_framedAt_iff _ _ a p z).mp step
  obtain ⟨hb, conversion⟩ := framedAt_formed deterministic check base noSets baseSort ha at'
  exact ⟨b, same.symm, hb, conversion⟩

/-! ## Axiom audit -/

#print axioms scopedFramed_formed_carriers
#print axioms scopedFramed_formed_checked
#print axioms scopedFramed_reads
#print axioms scopedFramed_formed

end Mettapedia.GSLT.LanguageDef.FormationFibred.Authored
