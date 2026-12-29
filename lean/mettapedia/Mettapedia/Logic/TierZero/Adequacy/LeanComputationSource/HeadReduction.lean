module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.HeadActionRetraction
public import Mettapedia.Languages.Lean.Spec.PropStructInversion

/-!
# Eliminating computational heads

The reverse interpretation keeps terms fixed. The forward
interpretation acts at named constants only, and the original
theory proves each such replacement. Names absent from the source
are available unchanged for the next declaration.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open InversionTransfer (ConservativeRetraction)
open Lean4Lean (VLevel)

namespace HeadAction

open PropStructInversion (HasIffRecElim elimIffRec elimIffRec_instL elimIffRec_const_ne
  elimIffRec_iffRec iffRecTerm iffRecTerm_closed iffRecInfo elimIffRec_natLitToConstructor)
open Lean4Lean (recName)
open TypeGeneration (Generation ProofRecords)

structure Reduction (t u : Theory) (φ : Expr → Expr) : Prop where
  forward : Interprets t u φ
  backward : Interprets u t id
  reduces : Reduces t φ
  fresh : ∀ ⦃n⦄, t.env.lookup n = none →
    u.env.lookup n = none ∧ ∀ ls, φ (.const n ls) = .const n ls

variable {t u : Theory} {φ : Expr → Expr}

theorem Reduction.identity (valid : t.Valid) : Reduction t t id :=
  ⟨.growth valid.revision (.refl _) valid.hidden,.growth valid.revision (.refl _) valid.hidden,
    .identity _,fun _ free => ⟨free,fun _ => rfl⟩⟩

theorem Reduction.retraction (h : Reduction t u φ) (ok : Generation t .safe) (U : Nat) :
    ConservativeRetraction t u U φ :=
  h.reduces.conservative ok h.forward h.backward U

theorem Reduction.proofs (h : Reduction t u φ) (old : ProofRecords t) : ProofRecords u := by
  intro _ _ _ _ _ _ _ _ _ _ _ hit grant
  exact old (h.backward.record hit .family).1 (h.backward.projections grant)

theorem iff_action : Action elimIffRec where
  variableAt _ := rfl
  sort _ := rfl
  literal _ := rfl
  app _ _ := rfl
  lam _ _ := rfl
  pi _ _ := rfl
  letE _ _ _ := rfl
  project _ _ _ := rfl
  bound n ls := by
    match ls with
    | [] | _ :: _ :: _ => exact trivial
    | [l] =>
      simp only [elimIffRec]
      split
      · exact iffRecTerm_closed l
      · exact trivial
  scope n ls U wf := by
    match ls with
    | [] | _ :: _ :: _ => exact wf
    | [l] =>
      simp only [elimIffRec]
      split
      · have hl := wf l List.mem_cons_self
        simp [iffRecTerm,Expr.LevelWF,Expr.appN,VLevel.WF,hl]
      · exact wf
  level n ls us := elimIffRec_instL (.const n ls) us

theorem Reduction.equivalence (h : HasIffRecElim t u) : Reduction t u elimIffRec := by
  have hit : t.visible.lookup (recName iffName) = some iffRecInfo := h.same_visible ▸ h.iff_rec
  refine ⟨.restrict ?_ iff_action h.closed_sub h.forward,
    .growth h.rev_sub h.grows h.closed_t,?_,?_⟩
  · refine ⟨h.rev_t,h.rev_sub,?_,fun _ p => (h.same_allow _ _).symm.trans p,
      fun _ p => (h.same_allow _ _).symm.trans p,fun _ => elimIffRec_natLitToConstructor⟩
    intro n ci seen kind
    have ne : n ≠ recName iffName := by
      rintro rfl
      obtain rfl := Option.some.inj (seen.symm.trans hit)
      cases kind
    exact ⟨h.same_visible ▸ seen,h.const_types_no_iffRec seen,elimIffRec_const_ne ne⟩
  · intro U c ci ls seen legal dom wf size
    by_cases eq : c = recName iffName
    · subst c
      obtain rfl := Option.some.inj (seen.symm.trans hit)
      obtain ⟨l,rfl⟩ := List.length_eq_one_iff.mp (show ls.length = 1 from size)
      rw [elimIffRec_iffRec]
      exact h.iffRec_eq_term (wf _ List.mem_cons_self)
    · rw [elimIffRec_const_ne eq]
      exact .constDF seen legal dom wf wf size (ReferenceConversion.reflexive _)
  · intro n absent
    refine ⟨h.same_env ▸ absent,elimIffRec_const_ne ?_⟩
    rintro rfl
    rw [Theory.visible,h.rev_t] at hit
    change (t.env.lookup _).map ConstInfo.hideProof = some iffRecInfo at hit
    rw [absent] at hit
    cases hit

end HeadAction
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
