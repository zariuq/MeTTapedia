module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.IndependentRegistrations

/-!
# Structural typing of a combined theory

Both declaration and equation witnesses stay in the component
that first supplied them until they are weakened into the union.
One component may retain its computations while the other supplies
only the signatures of its constants and structures.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open TypeGeneration (Generation)

namespace IndependentSignatures

variable {a b t : Theory} {s : _root_.Lean.DefinitionSafety}

theorem Join.keeping_right (parts : Join a b t) (valid : b.Valid) :
    Join (IndependentSignatures.headers a) b (keeping b t) where
  left := {
    revision := parts.left.revision
    projection := parts.left.projection
    names := parts.left.names
    features := parts.left.features
    equations := by nofun }
  right := includes parts.right
  cover := parts.cover
  apart := parts.apart
  first := parts.first
  second := parts.second
  equations _ h := .inr ((laws parts.right valid).mp h)

theorem Join.generation (parts : Join a b t) (l : Generation a s) (r : Generation b s) :
    Generation t s := by
  refine ⟨parts.closed l.closed r.closed,⟨⟨?_,?_⟩,?_,?_⟩,⟨?_,?_⟩⟩
  · intro _ _ _ hit safe body _ _ wf size
    rcases parts.cover hit with old | old
    · exact (l.types.products.definition old safe body wf size).grow parts.left
    · exact (r.types.products.definition old safe body wf size).grow parts.right
  · intro _ law safe _ _ wf size
    rcases parts.equations law with old | old
    · obtain ⟨x,y⟩ := l.types.products.equation old safe wf size
      exact ⟨x.grow parts.left,y.grow parts.left⟩
    · obtain ⟨x,y⟩ := r.types.products.equation old safe wf size
      exact ⟨x.grow parts.right,y.grow parts.right⟩
  · intro _ _ hit safe _ _ wf size
    rcases parts.cover hit with old | old
    · exact TypeFormation.grow (l.types.constant old safe wf size) parts.left
    · exact TypeFormation.grow (r.types.constant old safe wf size) parts.right
  · intro _ law safe _ _ wf size
    rcases parts.equations law with old | old
    · exact TypeFormation.grow (l.types.rule old safe wf size) parts.left
    · exact TypeFormation.grow (r.types.rule old safe wf size) parts.right
  · intro _ _ _ hit safe body _ _ wf size
    rcases parts.cover hit with old | old
    · exact (l.exposed.definition old safe body wf size).grow parts.left
    · exact (r.exposed.definition old safe body wf size).grow parts.right
  · intro _ law safe _ _ wf size
    rcases parts.equations law with old | old
    · obtain ⟨x,y⟩ := l.exposed.rule old safe wf size
      exact ⟨x.grow parts.left,y.grow parts.left⟩
    · obtain ⟨x,y⟩ := r.exposed.rule old safe wf size
      exact ⟨x.grow parts.right,y.grow parts.right⟩

end IndependentSignatures
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
