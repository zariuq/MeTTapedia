module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.CataloguePublication
public import Mettapedia.GSLT.Compilation.EvaluationStoredEquationExact

/-! # Reflection of arbitrary physical firings of a checked residual

Write authority may fix an occurrence and path while leaving the produced
tree unconstrained. Every firing of the issued clause must then publish the
source result at that address. The physical read occurrence is a further
labelled observation supplied by the prepared receipt.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.EvaluationStoredEquation
open Mettapedia.OSLF.MeTTaIL
open Syntax
open Control.AuthoredEvaluation (Machine)
open EvaluationMachineLowering.SourceInventory (OrdinarySource FirstOrderRows)
open Mettapedia.Algorithms.Compression.FramedTree (Tree)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting
open RuleSyntax RuleSyntax.Metagraph Publication RuleDomains
open ClosedValues (ground)
open EvaluationMetagraphValues (tree)
open Hosting.EvaluationContexts (licence)

variable {O : Type} [DecidableEq O]
@[inherit_doc CataloguePublication.writeAt] abbrev writeAt (dst : Address O) : Write O → Bool :=
  CataloguePublication.writeAt dst

/-- The asserted write permission fixes the occurrence and path. Inverting
the actual firing determines the produced tree and the entire output store.
This applies to both the direct and the packed value representations. -/
theorem literal_output (read redex result updated : Tree) (dst : Address O) (st : Store O) {out : Store O}
    {policy : RulePositions.Policy} (k k' : EquationStore Tree)
    (physical : Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts policy (ScopedTransferFiring.code read redex result))
      ground (Interchange.state () k st) (Interchange.state () k' out) (writeAt dst))
    (current : Edit (st.label dst.1) dst.2 result updated) :
    out = {st with label := Function.update st.label dst.1 updated} :=
  CataloguePublication.literal_output _ _ _ _ _ _ _ _ physical current

/-- An arbitrary addressed target firing under authority for the selected
write port yields exactly the new source term at exactly that occurrence. -/
theorem fires_reflect {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) {snap : Snapshot O m.language} {st out : Store O} {subject whole r}
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (apart : ∀ i, snap.occurrence i ≠ subject) (issued : r ∈ issue m snap st subject whole) {k k' : EquationStore Tree}
    (physical : Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts (licence m.spec.declaration) r.code) ground
      (Interchange.state () k st) (Interchange.state () k' out) (writeAt r.destination)) :
    out = r.published st ∧ snap.Held out ∧
      PositionedEvaluation.sourceAt m.spec.declaration (Control.AuthoredEvaluation.Root env m.language m.spec) whole r.path r.result := by
  obtain ⟨i,u⟩ := (issued_all_iff m ordinary fo env snap st subject whole r held live input apart).mp issued
  have g := u.geometry
  have edit := g.2.2.2.2.2.2
  rw [←input,←g.2.1] at edit
  obtain rfl := literal_output _ _ _ _ r.destination st _ _ physical edit
  exact ⟨rfl,u.held_after held apart,u.source_step⟩

/-- Exact correspondence to arbitrary firings of the issued clause: a target
may choose any physical witnesses, but can publish only at the selected
destination. The authority does not inspect the value to be written. -/
theorem commit_iff_fires {m : Machine} (ordinary : OrdinarySource m.language) (fo : FirstOrderRows m.language)
    (env : Engine.RelationEnv) {snap : Snapshot O m.language} {st out : Store O} {subject whole r}
    (held : snap.Held st) (live : subject ∈ st.live) (input : st.label subject = tree whole)
    (apart : ∀ i, snap.occurrence i ≠ subject) (issued : r ∈ issue m snap st subject whole)
    (k : EquationStore Tree) (consistent : ground.Models (a := ()) (b := ()) () k) :
    commit? m snap st subject whole r (writeAt r.destination) = some out ↔ ∃ k',
      Fires (E := Extensions.identity.{0,0,0,0} ground) (.parts (licence m.spec.declaration) r.code) ground
        (Interchange.state () k st) (Interchange.state () k' out) (writeAt r.destination) := by
  constructor
  · intro commit
    exact ⟨_,(commit_fires ordinary fo env held live input apart commit k consistent).2.1⟩
  · rintro ⟨_,target⟩
    have observed := fires_reflect ordinary fo env held live input apart issued target
    exact (commit_iff_use m ordinary fo env snap st subject whole r _ out held live input apart).mpr
      ⟨(issued_all_iff m ordinary fo env snap st subject whole r held live input apart).mp issued,
        decide_eq_true rfl,observed.1⟩

#print axioms commit_iff_fires
#print axioms fires_reflect
end Mettapedia.GSLT.Compilation.EvaluationStoredEquation
