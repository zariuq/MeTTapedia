module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEditSelections

/-! # Replacing seeds and rule weights at a finite derivation depth

Use the existing positive, read-only fact-store stages. A rule absent on
one side has zero coefficient there. This comparison starts each version
from its own base, not from yesterday's derived atoms. It is not a
termination theorem or an implementation of weighted stable-model search. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
open Mettapedia.GSLT.Causality.ResourceInteraction
open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Presence)
variable {R K : Type*} [DecidableEq R] [CommSemiring K] (S : System R)

theorem stages (rules : List S.Entry) (seeds : R → Change K) (coeff : S.Entry → Change K)
    (n : Nat) (r : R) :
    let c := S.kStage rules seeds coeff n r
    c.kept = S.kStage rules (Change.common ∘ seeds) (Change.common ∘ coeff) n r ∧
    c.kept+c.lost = S.kStage rules (Change.total false ∘ seeds) (Change.total false ∘ coeff) n r ∧
    c.kept+c.gained = S.kStage rules (Change.total true ∘ seeds) (Change.total true ∘ coeff) n r :=
  ⟨congrFun (S.map_kStage Change.common rules seeds coeff n) r,
   congrFun (S.map_kStage (Change.total false) rules seeds coeff n) r,
   congrFun (S.map_kStage (Change.total true) rules seeds coeff n) r⟩

/-- In the positive fact-store observer, a zero-weight rule can be left
out of the catalogue altogether. This does not equate its firing shape
or cost with there being no rule. -/
theorem filter_stage (rules : List S.Entry) (keep : S.Entry → Bool) (seed : R → K)
    (w : S.Entry → K) (n : Nat) :
    S.kStage rules seed (fun e => if keep e then w e else 0) n =
      S.kStage (rules.filter keep) seed w n := by
  have step (f : R → K) :
      S.kStep rules seed (fun e => if keep e then w e else 0) f =
      S.kStep (rules.filter keep) seed w f := by
    funext r
    simp only [System.kStep]
    congr 1
    induction rules with
    | nil => rfl
    | cons e es ih => cases h : keep e <;> simp [h,System.firingValue] at ih ⊢ <;> rw [ih]
  induction n with
  | zero => rfl
  | succ n ih => rw [System.kStage_succ,System.kStage_succ,ih,step]

/-- Source data and authored rules can be withdrawn or inserted together.
All three reference runs use their own physical rule lists; repeated rules
are not deduplicated. -/
theorem edited_rules (rules : List S.Entry) (old new : S.Entry → Bool)
    (seeds : R → Change K) (w : S.Entry → K) (n : Nat) (r : R) :
    let c := S.kStage rules seeds (fun e => tag (old e) (new e) (w e)) n r
    c.kept = S.kStage (rules.filter (fun e => old e && new e)) (Change.common ∘ seeds) w n r ∧
    Change.total false c = S.kStage (rules.filter old) (Change.total false ∘ seeds) w n r ∧
    Change.total true c = S.kStage (rules.filter new) (Change.total true ∘ seeds) w n r := by
  have hs := stages S rules seeds (fun e => tag (old e) (new e) (w e)) n r
  dsimp only at hs ⊢
  refine ⟨hs.1.trans ?_, hs.2.1.trans ?_, hs.2.2.trans ?_⟩ <;>
    rw [← filter_stage] <;> congr 2 <;> funext e <;>
    cases h : old e <;> cases j : new e <;> simp [tag,h,j]

/-- In the self-supporting rule, withdrawing the only seed removes *every*
bounded proof. Before withdrawal there is one for each permitted depth. -/
theorem withdraw_cycle (n : Nat) :
    SemiringControls.selfFeeding.kStage SemiringControls.selfCatalogue
      (fun _ => (Change.removed : Change Nat)) (fun _ => 1) n () = ⟨0,n,0⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [System.kStage_succ,SemiringControls.selfFeeding_kStep,one_mul,ih]
    simp [Change.removed,Nat.add_comm]

/-- The two uses of a premise are two choices. An unchanged choice of weight
2, retired choice of weight 3, and inserted choice of weight 5 give 25
before and 49 after, of which only 4 is supported in both. -/
theorem repeated_read :
    let c : Change Nat := ⟨2,3,5⟩
    c*c = ⟨4,21,45⟩ ∧ Change.total false (c*c) = 25 ∧ Change.total true (c*c) = 49 := by decide

/-- Even exact natural counts before and after cannot distinguish retaining
one witness from replacing it by a different witness of the same weight. -/
theorem no_survival_from_counts :
    ¬ ∃ decode : Nat → Nat → Nat,
      ∀ c : Change Nat, decode (Change.total false c) (Change.total true c) = c.kept := by
  rintro ⟨decode,h⟩
  have a : decode 1 1 = 1 := h ⟨1,0,0⟩
  have b : decode 1 1 = 0 := h ⟨0,1,1⟩
  omega

/-- Even knowing the old, new *and common* presence cannot tell whether an
old-only alternative was withdrawn behind an unchanged alternative. -/
theorem no_lost_from_presence :
    ¬ ∃ decode : Presence → Presence → Presence → Presence,
      ∀ c : Change Presence, decode c.kept (Change.total false c) (Change.total true c) = c.lost := by
  rintro ⟨decode,h⟩
  have a : decode 1 1 1 = 0 := h ⟨1,0,0⟩
  have b : decode 1 1 1 = 1 := h ⟨1,1,0⟩
  exact (by decide : (0 : Presence) ≠ 1) (a.symm.trans b)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.WeightedEdits
