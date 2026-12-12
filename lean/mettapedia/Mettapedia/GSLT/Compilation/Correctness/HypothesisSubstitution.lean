module

public import Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments

/-!
# Substitution of hypothetical premises

A proof of a hypothesis must be available after the enclosing object context
is renamed. This lets a derivation use the supplied proof inside a premise
that opens further binders. A premise keeps its own hypotheses and weakens
the supplied proofs into their scope.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments

open Mettapedia.OSLF.Binding (Signature Ctx Ren MetaArity renameArgs renameArgs_comp renameArgs_id weakenVar)
open Mettapedia.OSLF.Binding.ContextualFamily (Assignment signature)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)

local notation "inst" => Mettapedia.OSLF.Binding.ContextualFamily.instantiate

variable {S : Signature} {Head : Type} {arity : Head → List (MetaArity S)} {B : Frame S}

namespace JudgmentAt

def rename {Γ Δ : Ctx S} (ρ : Ren S Γ Δ) (judgment : JudgmentAt arity B Γ) :
    JudgmentAt arity B Δ :=
  ⟨judgment.head, renameArgs (S := signature S B.arity) ρ judgment.arguments⟩

@[simp] theorem rename_id {Γ : Ctx S} (judgment : JudgmentAt arity B Γ) :
    judgment.rename (fun _ x => x) = judgment :=
  congrArg (JudgmentAt.mk judgment.head) (renameArgs_id judgment.arguments)

theorem rename_rename {Γ Δ Θ : Ctx S} (ρ : Ren S Γ Δ) (τ : Ren S Δ Θ)
    (judgment : JudgmentAt arity B Γ) :
    (judgment.rename ρ).rename τ = judgment.rename (fun sort x => τ sort (ρ sort x)) := by
  simp [rename, renameArgs_comp]

theorem rename_weaken {Γ Δ : Ctx S} (binders : Ctx S) (ρ : Ren S (binders ++ Γ) Δ)
    (judgment : JudgmentAt arity B Γ) :
    (judgment.weaken binders).rename ρ = judgment.rename (fun sort x => ρ sort (weakenVar binders x)) := by
  simp [weaken, rename, renameArgs_comp]

end JudgmentAt

namespace HypotheticalPresentation

variable (G : HypotheticalPresentation arity)

/-- A hypothetical derivation can be specialized by a contextual assignment,
including in premises that open their own object binders. -/
theorem derives_instantiate {s : Sequent arity B} (proof : G.Derives s) :
    ∀ {C : Frame S} (σ : Assignment B.arity C.arity), G.Derives (s.instantiate σ) := by
  induction proof with
  | hypothesis assumed =>
      intro C σ
      exact .hypothesis (List.mem_map.mpr ⟨_, assumed, rfl⟩)
  | rule site assignment hypotheses _ ih =>
      intro C σ
      have children (premise : HypotheticalPremise arity (G.rule site).frame (G.rule site).context)
          (member : premise ∈ (G.rule site).premises) :
          G.Derives (premise.sequent (fun name => inst σ (assignment name))
            (hypotheses.map (·.instantiate σ))) := by
        rw [← premise.sequent_instantiate assignment hypotheses σ]
        exact ih premise member σ
      simpa only [Sequent.instantiate, JudgmentAt.instantiate_instantiate] using
        (Derives.rule (G := G) (B := C) site (fun name => inst σ (assignment name))
          (hypotheses.map (·.instantiate σ)) children)

/-- Positive hypothetical derivations can use any extension of their hypotheses. -/
theorem derives_of_included_hypotheses {s : Sequent arity B} (proof : G.Derives s) :
    ∀ {hypotheses : List (JudgmentAt arity B s.context)},
      (∀ j ∈ s.hypotheses, j ∈ hypotheses) → G.Derives ⟨s.context, hypotheses, s.conclusion⟩ := by
  induction proof with
  | hypothesis assumed =>
      intro _ included
      exact .hypothesis (included _ assumed)
  | rule site assignment original _ ih =>
      intro hypotheses included
      refine .rule site assignment hypotheses fun premise member => ?_
      apply ih premise member
      intro judgment occurs
      let added := premise.hypotheses.map (·.instantiate assignment)
      change judgment ∈ added ++ original.map (·.weaken premise.binders) at occurs
      change judgment ∈ added ++ hypotheses.map (·.weaken premise.binders)
      rcases List.mem_append.mp occurs with present | inherited
      · exact List.mem_append.mpr (.inl present)
      · obtain ⟨fact, available, rfl⟩ := List.mem_map.mp inherited
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨fact, included fact available, rfl⟩))

/-- `provided` supports `requested` in every renaming of their object context. -/
def Supports {Γ : Ctx S} (provided requested : List (JudgmentAt arity B Γ)) : Prop :=
  ∀ {Δ : Ctx S} (ρ : Ren S Γ Δ) (judgment : JudgmentAt arity B Γ), judgment ∈ requested →
    G.Derives ⟨Δ, provided.map (·.rename ρ), judgment.rename ρ⟩

/-- Under a premise, retain its local hypotheses and use the support at the extended context. -/
theorem supports_under_binders {Γ : Ctx S} {provided requested : List (JudgmentAt arity B Γ)}
    (support : G.Supports provided requested) (binders : Ctx S)
    (added : List (JudgmentAt arity B (binders ++ Γ))) :
    G.Supports (added ++ provided.map (·.weaken binders)) (added ++ requested.map (·.weaken binders)) := by
  intro Δ ρ judgment member
  rcases List.mem_append.mp member with available | inherited
  · exact .hypothesis (List.mem_map.mpr ⟨judgment, List.mem_append.mpr (.inl available), rfl⟩)
  · obtain ⟨fact, used, rfl⟩ := List.mem_map.mp inherited
    rw [JudgmentAt.rename_weaken]
    apply G.derives_of_included_hypotheses (support (fun sort x => ρ sort (weakenVar binders x)) fact used)
    intro j inProvided
    have mapped : (provided.map (·.weaken binders)).map (·.rename ρ) =
        provided.map (·.rename (fun sort x => ρ sort (weakenVar binders x))) := by
      rw [List.map_map]
      exact List.map_congr_left fun fact _ => JudgmentAt.rename_weaken binders ρ fact
    rw [List.map_append, mapped]
    exact List.mem_append.mpr (.inr inProvided)

/-- Cut a derivation with a family of proofs of its hypotheses. -/
theorem substitute_hypotheses {s : Sequent arity B} (proof : G.Derives s) :
    ∀ (provided : List (JudgmentAt arity B s.context)), G.Supports provided s.hypotheses →
      G.Derives ⟨s.context, provided, s.conclusion⟩ := by
  induction proof with
  | hypothesis assumed =>
      intro _ supported
      simpa using supported (fun _ x => x) _ assumed
  | rule site assignment original _ ih =>
      intro provided supported
      refine .rule site assignment provided fun premise member => ?_
      let added := premise.hypotheses.map (·.instantiate assignment)
      let next := added ++ provided.map (·.weaken premise.binders)
      have lifted : G.Supports next (premise.sequent assignment original).hypotheses :=
        G.supports_under_binders (provided := provided) (requested := original)
          supported premise.binders added
      exact ih premise member next lifted

/-- Apply a schematic proof with both contextual term arguments and proofs
of its specialized hypotheses. -/
theorem apply_open_derivation {C : Frame S} {s : Sequent arity B} (proof : G.Derives s)
    (σ : Assignment B.arity C.arity) (provided : List (JudgmentAt arity C s.context))
    (supports : G.Supports provided (s.instantiate σ).hypotheses) :
    G.Derives ⟨s.context, provided, s.conclusion.instantiate σ⟩ :=
  G.substitute_hypotheses (G.derives_instantiate proof σ) provided supports

theorem supports_refl {Γ : Ctx S} (hypotheses : List (JudgmentAt arity B Γ)) :
    G.Supports hypotheses hypotheses := by
  intro Δ ρ judgment member
  exact .hypothesis (List.mem_map.mpr ⟨judgment, member, rfl⟩)

/-- Composing families of scoped proofs gives another family of scoped proofs. -/
theorem supports_trans {Γ : Ctx S} {provided middle requested : List (JudgmentAt arity B Γ)}
    (first : G.Supports provided middle) (second : G.Supports middle requested) :
    G.Supports provided requested := by
  intro Δ ρ judgment member
  apply G.substitute_hypotheses (second ρ judgment member)
  intro Θ τ fact available
  obtain ⟨original, inMiddle, rfl⟩ := List.mem_map.mp available
  simpa only [List.map_map, Function.comp_def, JudgmentAt.rename_rename]
    using first (fun sort x => τ sort (ρ sort x)) original inMiddle

end HypotheticalPresentation

namespace HypothesisSubstitutionControls

open Controls (closed sig judgeArity logic truth pF conjF allF derives_iff atom_underivable pairFrame)
open Mettapedia.OSLF.Binding.ContextualFamily (generator)

private theorem pair_support : logic.Supports (B := closed) (Γ := [])
    [truth pF] [truth (conjF pF pF)] := by
  intro Γ ρ judgment member
  obtain rfl := List.mem_singleton.mp member
  change logic.Derives ⟨Γ, [truth pF], truth (conjF pF pF)⟩
  exact (derives_iff _ _).mpr (.inr (.inr (.inl
    ⟨pF, pF, rfl, .hypothesis (.head []), .hypothesis (.head [])⟩)))

/-- Give the proof of a conjunction as the argument of a schematic proof. -/
theorem apply_proof_with_parameter :
    logic.Derives (B := closed) ⟨[], [truth pF], truth (conjF pF pF)⟩ := by
  let parameter := truth (generator (pairFrame []).arity false)
  let schematic : Sequent judgeArity (pairFrame []) := ⟨[], [parameter], parameter⟩
  let arguments : Assignment (pairFrame []).arity closed.arity := fun _ => conjF pF pF
  have proof : logic.Derives schematic := .hypothesis (.head [])
  have supplies : logic.Supports [truth pF] (schematic.instantiate arguments).hypotheses := by
    change logic.Supports [truth pF] [truth (conjF pF pF)]
    exact pair_support
  exact logic.apply_open_derivation proof arguments [truth pF] supplies

/-- Supply the proof of `p ∧ p` from `p` inside the quantified premise. -/
theorem substitute_under_quantifier :
    logic.Derives (B := closed) ⟨[], [truth pF], truth (allF (conjF pF pF))⟩ := by
  have original : logic.Derives (B := closed)
      ⟨[], [truth (conjF pF pF)], truth (allF (conjF pF pF))⟩ :=
    (derives_iff _ _).mpr (.inr (.inr (.inr ⟨conjF pF pF, rfl, .hypothesis (.head [])⟩)))
  exact logic.substitute_hypotheses original _ pair_support

/-- A requested hypothesis needs evidence even at the identity renaming. -/
theorem missing_hypothesis_refused : ¬ logic.Supports (B := closed) (Γ := []) [] [truth pF] := by
  intro supported
  apply atom_underivable (Γ := [])
  simpa using supported (fun _ x => x) (truth pF) (.head [])

end HypothesisSubstitutionControls

#print axioms HypotheticalPresentation.derives_of_included_hypotheses
#print axioms HypotheticalPresentation.derives_instantiate
#print axioms HypotheticalPresentation.apply_open_derivation
#print axioms HypotheticalPresentation.supports_under_binders
#print axioms HypotheticalPresentation.substitute_hypotheses
#print axioms HypotheticalPresentation.supports_trans
#print axioms HypothesisSubstitutionControls.apply_proof_with_parameter
#print axioms HypothesisSubstitutionControls.substitute_under_quantifier
#print axioms HypothesisSubstitutionControls.missing_hypothesis_refused

end Mettapedia.GSLT.Compilation.Correctness.HypotheticalJudgments
