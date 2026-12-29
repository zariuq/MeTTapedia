module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.LoopJudgments
public meta import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Text
import all Init.Data.Repr
import all Lean.Level

/-!
# A chosen bit determines the table entry

A successful choice identifies an actual bit and selects the
corresponding expression. The two expressions may coincide.
The bit remains determined even in that case.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option Elab.async false
set_option smartUnfolding false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs
open Mettapedia.OSLF.Binding
open FamilyFormation
open FamilyFormation.WrittenOut (noSorts T)
open Articles (Judged)
open GuardedPremises (Query Facts)
open Files (Names Issued)
open Ordinary (From)
open SelectedSpine (TermAt)
open Arithmetic (bit bitTerm)
open LoopJudgments (chosen choices read_choices choice choose)
open ContextualAssumptions (Locals)
open DeclarationOrder (Library)
open CodedDerivations
open scoped UnseenValues
open scoped Mettapedia.GSLT.Compilation.Correctness.CodedDerivations.Values

namespace ChosenBit

noncomputable section

variable {N : Type} {old : Library N} {Ω : List (Ty H Empty)} {hs : Facts Judged (Names N) Ω}
    {i : T (Names N) Ω bit} {x y z : TermAt N Ω}

def Answer (q : Query Judged (Names N)) :=
  Locals q.hypotheses → ∀ i x y z, q.conclusion = chosen i x y z →
    ∃ b : Bool, i = bitTerm b ∧ z = if b then x else y

theorem cover : Focus.Covers (judgment% "chosen") choices [] (fun _ => false) :=
  ⟨by kernel_reflexivity,by simp⟩

theorem form (b : Bool) : From (Issued old)
    ⟨Ω,hs,chosen (bitTerm b) x y (if b then x else y)⟩ := by
  obtain ⟨I⟩ := exists_interpretation (Names N)
  have rule := LocalBinding.included (D := From (Issued old)) read_choices (by kernel_reflexivity)
    (pageOf logicText).derivesBy_closed I (choice b) (by cases b <;> simp)
  exact (choose b hs noSorts (two (kernel! x) (kernel! y))).mp (rule _ _ _ hs)

theorem step (I : GuardedPremises.Interpretation (Names N)) (b : Bool) :
    (choice b).Holds (Names N) I (fun q => From (Issued old) q ∧ Answer q) := by
  intro Γ σ θ facts
  refine (choose b facts σ θ).mpr ⟨form b,?_⟩
  intro locals j x y z eq
  cases eq
  exact ⟨b,rfl,rfl⟩

theorem exact_choice (locals : Locals hs) :
    From (Issued old) ⟨Ω,hs,chosen i x y z⟩ ↔ ∃ b : Bool, i = bitTerm b ∧ z = if b then x else y := by
  constructor
  · intro seen
    obtain ⟨I⟩ := exists_interpretation (Names N)
    have clear : ∀ q : Query Judged (Names N),
        q.conclusion.head.index ≠ .inl (judgment% "chosen") → Answer q := by
      intro q outside _ i a b c eq
      exact (outside (by rw [eq];rfl)).elim
    have closed := cover.closed (D := From (Issued old)) (E := Answer) I
      (pageOf logicText).derivesBy_closed (by
        intro Δ facts j mem valid i a b c eq
        cases valid _ mem <;> cases eq) clear (by simp) (by
        rw [Introductions.selected read_choices (by kernel_reflexivity) I]
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
        exact ⟨step I true,step I false⟩)
    refine (seen _ closed ?_).2 locals _ _ _ _ rfl
    intro ps goal law all
    refine ⟨(pageOf logicText).derivesBy_holds _ _ law (fun a mem => (all a mem).1),clear goal ?_⟩
    rcases law with test | line
    · cases test; nofun
    · cases line with
      | line _ hit => obtain ⟨_,_,rfl⟩ := hit; nofun
  · rintro ⟨b,rfl,rfl⟩
    exact form b

theorem different (locals : Locals hs) (distinct : x ≠ y) :
    ¬ From (Issued old) ⟨Ω,hs,chosen (bitTerm true) x y y⟩ := by
  intro given
  obtain ⟨b,eq,reply⟩ := (exact_choice locals).mp given
  cases b
  · cases eq
  · exact distinct reply.symm

end
end ChosenBit
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
