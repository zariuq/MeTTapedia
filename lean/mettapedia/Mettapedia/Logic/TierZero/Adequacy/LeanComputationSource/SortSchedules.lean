module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SortMovement
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedNumerals
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleEquationWitness
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleEquationSet

/-!
# Active equality and arithmetic at a mixed article prefix

Equality, existence, choice and natural publications may be
interleaved with ordinary declarations. The large natural
signature supplies the observation model for either elimination
policy. The choice dependency is retained by the order check.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open NatShapeLattice
open _root_.Lean (Name)

namespace SortObservation

open BranchSchedule
open BranchSchedule.Interleaving
open Mettapedia.GSLT.Compilation.Correctness.CodedDerivations (Places)
open DeclarationOrder (Library)
open Revision (Theory)
open _root_.Lean (Name)
open ReadbackTerms (Entered)
open NatLitArith (litE)
open TypeGeneration (Proposition)

noncomputable section

abbrev topics : List Entry :=
  [.standard .equality,.standard .existence,.standard .choice,.standard .natural]

variable {xs : List Command} {t : Theory}

theorem scheduled (good : ordered [] xs = true) (cover : published xs ⊆ topics)
    (equality : Entry.standard .equality ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs) : Sparse true (finalTheory true xs) := by
  have none : Entry.standard .equivalence ∉ published xs := by
    intro hit
    have := cover hit
    simp [topics] at this
  refine ⟨⟨equality_extension true good equality,(library true good).2.1.valid.hidden,
    fun _ _ hit => no_value true good hit,fun n => (inactive true good none n).1,
    fun n => (inactive true good none n).2⟩,fun _ => large_extension good numbers,?_⟩
  intro d active
  obtain ⟨e,member,row⟩ := List.mem_flatMap.mp (row_origin true good active)
  have legal := cover member
  simp only [topics,List.mem_cons,List.not_mem_nil,or_false] at legal
  rcases legal with rfl | rfl | rfl | rfl
  · exact .inl ((List.mem_singleton.mp row).trans EqualityRecursion.canonical)
  · cases row
  · cases row
  · exact .inr ⟨rfl,(List.mem_cons.mp row).imp_right List.mem_singleton.mp⟩

theorem numerical (good : ordered [] xs = true) (cover : published xs ⊆ topics)
    (equality : Entry.standard .equality ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs) (large : Bool) :
    Numerical (finalTheory large xs) := by
  have valid := (library true good).2.1.valid
  have identity := HeadAction.Reduction.identity valid
  have direct : Numerical (finalTheory true xs) :=
    ⟨_,_,identity.forward,identity.fresh,valid,large_extension good numbers,generation true good,
      (equivalence_only true good).proof_records,scheduled good cover equality numbers⟩
  cases large with
  | true => exact direct
  | false => exact direct.pullback (expansion good numbers).interprets (reserved_recipient good numbers)

variable {N : Type} [DecidableEq N] {D : Index N} {M : Places N} {f : Key → N} {large : Bool}
    {all : List Command} {old : Library N} {Γ : List LocalDecl} {U i j : Nat} {P : Name → Prop}
    {A R yes no op c : Expr} {a b d : Bool}
    (cut : BranchSchedule.Interleaving.State M D f large all xs old t)
    (cover : published xs ⊆ topics)
    (equality : Entry.standard .equality ∈ published xs)
    (numbers : Entry.standard .natural ∈ published xs)
include cut cover equality numbers

theorem current_model : Numerical t := by
  obtain ⟨_,_,stored⟩ := cut.sorted
  obtain ⟨_,direct,run,rfl⟩ := suffix stored
  exact (numerical cut.good cover equality numbers large).extend (fun _ _ _ _ => Sparse.add)
    (scheduled_history large cut.good) run direct

theorem current_levels (U : Nat) (P : Name → Prop) : LevelsAt t U P :=
  numerical_levels (current_model cut cover equality numbers) U P

variable (ctx : Entered .introduced U P t .safe Γ)
include ctx

theorem current_numbers (typed : Revision.Derives t U .safe Γ (litE i) (litE j) A) : i = j :=
  reflected (current_model cut cover equality numbers) ctx typed

theorem current_operations (table : ConditionalRounds.Table t U .safe Γ R yes no op c a b d) :
    ¬ Proposition t U .safe Γ R ∧ CommonCalls.Operations t U .safe Γ R op c :=
  operations (current_model cut cover equality numbers) ctx (cut.installed numbers) table

end

end SortObservation
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
