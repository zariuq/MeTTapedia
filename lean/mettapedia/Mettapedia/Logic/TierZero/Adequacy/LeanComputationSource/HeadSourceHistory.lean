module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadTransparent
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadOpaque

/-!
# Reducing an ordinary suffix to type-only declarations

At every step, a definition retracts to its earlier body, whereas
a symbol with a hidden body extends the target model by its public
type. The final reduction is a conservative retraction to this
new signature for any starting theory meeting the local visibility
conditions, independently of any chosen inversion model.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)

namespace HeadAction

open LeanDeclarations.Revised (Admits constant_iff)
open ProjectionUniverses (Stable)
open TypeGeneration (Generation ProofRecords)
open IndependentFamilies (Sequence)
open Revision.Core (Event result)

structure SourceHistory (p : AxiomPolicy) (t : Theory) : Prop where
  history : Revision.History p t
  pinned : p.allowUnsafe = false
  proofs : ProofRecords t
  numbers : t.visible.lookup natName = some natInductInfo → NumericImport.Installed t

variable {t : Theory} {p : AxiomPolicy} {ci : ConstInfo} {es : List Event}

theorem opaque_safe (pinned : p.allowUnsafe = false) (step : Revision.Single p t ci)
    (fixed : ci.hideProof.deltaValue? = none) : constAllowed .safe ci.hideProof := by
  cases step with
  | definition => cases fixed
  | assumption auth =>
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (auth.2.1 h))).elim,by nofun⟩
  | proof => exact ⟨by nofun,by nofun⟩
  | opaqueValue auth =>
    exact ⟨fun h => (Bool.false_ne_true (pinned.symm.trans (auth h))).elim,by nofun⟩

theorem stable_of_proofs (proofs : ProofRecords t) : Stable t := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit grant _ _ _ _ _ _ _ arity
  exact .inl (.inl (proofs hit grant arity))

namespace SourceHistory

variable (prior : SourceHistory p t)
include prior

theorem stable : Stable t := stable_of_proofs prior.proofs

theorem generation : Generation t .safe :=
  .of_history prior.history prior.stable (.of_history prior.pinned prior.history)

theorem add (step : Admits p t (.constant ci)) : SourceHistory p (t.append [ci]) := by
  have valid := prior.history.valid
  obtain ⟨more,next⟩ := step.step.preserves valid
  have single := (constant_iff.mp step).2.2
  have proofs : ProofRecords (t.append [ci]) := by
    intro _ _ _ _ _ _ _ _ _ _ _ hit grant
    exact prior.proofs (record_before valid single hit .family) grant
  refine ⟨.step prior.history step.step,prior.pinned,proofs,?_⟩
  · intro header
    have old := prior.numbers (record_before valid single header .family)
    exact ⟨next.hidden,header,more.visible.lookup old.zero,more.visible.lookup old.successor⟩

theorem sequence (run : Sequence p t es) (direct : ∀ e ∈ es, ∃ item, e = .constant item) :
    SourceHistory p (result t es) := by
  induction run with
  | empty => exact prior
  | @next t e es here rest ih =>
    obtain ⟨item,rfl⟩ := direct e List.mem_cons_self
    rw [result,List.foldl_cons,Event.next_eq]
    exact ih (prior.add here) (fun d m => direct d (.tail _ m))

theorem reduction {u : Theory} {φ : Expr → Expr}
    (initial : Reduction t u φ) (valid : u.Valid)
    (run : Sequence p t es) (direct : ∀ e ∈ es, ∃ item, e = .constant item) :
    ∃ (v : Theory) (ψ : Expr → Expr), Declarations u v ∧ Reduction (result t es) v ψ := by
  induction run generalizing u φ with
  | empty => exact ⟨_,_,.start,initial⟩
  | @next t e es here rest ih =>
    obtain ⟨item,rfl⟩ := direct e List.mem_cons_self
    have later (d) (m : d ∈ es) := direct d (.tail _ m)
    have current := prior.add here
    rw [result,List.foldl_cons,Event.next_eq]
    cases body : item.hideProof.deltaValue? with
    | none =>
      have legal := opaque_safe prior.pinned (constant_iff.mp here).2.2 body
      have entry := initial.opaque_type prior.history.valid prior.stable here legal
      have moved := initial.opaque_entry prior.history.valid valid prior.generation prior.stable here legal body
      have extension : Declarations u _ := .add .start entry
      obtain ⟨v,ψ,tail,reduce⟩ := ih current moved (extension.valid valid) later
      exact ⟨v,ψ,extension.trans tail,reduce⟩
    | some v =>
      have expand := Reduction.transparent prior.history prior.pinned prior.stable prior.numbers here body
      exact ih current (initial.compose expand current.generation prior.generation) valid later

end SourceHistory

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
