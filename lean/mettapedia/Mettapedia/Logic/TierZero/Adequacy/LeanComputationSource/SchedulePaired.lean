module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleMixedTarget
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalObservations
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.TypingSaturation
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleNaturalDistinct

/-!
# Mixed natural and equivalence comparisons in both elimination policies

The equivalence recursor is removed by a retraction which retains
both projections and the natural equations. The remaining claims
are proved in the actual target signature. The large natural
recursor also distinguishes arbitrary literals in this library.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.GSLT.Compilation.Correctness
open CodedDerivations (Places)
open Mettapedia.Languages.Lean.Spec
open _root_.Lean (Name)
open SelectedSpine (Host)
open Execution (Checks)

namespace BranchSchedule

noncomputable section

open TypeGeneration (ShapeLaws SortsApart)
open NatIffInversion (natIffTheory_largeNatPropStruct natIff_sort_forallE_false)
open InertShapeInversion (PropStructTheory propStruct_sort_forallE_false)
open NatLitArith (litE natE)
open EliminationInversion (naturalElimTheory smallNat_inert)

variable {xs ys : List Command} {N : Type} [DecidableEq N] {D : Index N} {f : Key → N}

theorem large_join (first : ordered [] ys = true) (whole : ordered [] xs = true)
    (order : (published xs).Perm (published ys ++ published natural))
    (ranked : PropStructTheory (finalTheory true ys)) :
    NatIffInversion.LargeNatPropStructTheory (finalTheory true xs) := by
  have parts := signature_join (ys := natural) first rfl whole order true
  rw [natural_theory] at parts
  exact parts.arithmetic ranked

theorem small_target :
    PropStructTheory (Revision.signature (naturalElimTheory false) PropStructInversion.iffRequest) := by
  rw [← mixed_target false paired_order.1 (.refl _)]
  have quiet : ∀ df, ¬ (finalTheory false natural).equations df := by
    rw [natural_theory]
    exact smallNat_inert.no_equations
  rw [IndependentSignatures.no_registrations _ (library false rfl).2.1.valid quiet]
  exact paired_headers paired_order.1 (.refl _) (equivalence_headers false)

theorem paired_laws (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (U : Nat) (P : Name → Prop) :
    ShapeLaws (finalTheory large xs) U .safe P := by
  cases large with
  | false => exact small_laws good pair U P
  | true =>
    exact mixed_laws good pair (UniverseObservation.arithmetic_laws natIffTheory_largeNatPropStruct
      (mixed_generation true) (mixed_proof_records true) U P)

theorem paired_apart (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (U : Nat) :
    SortsApart (finalTheory large xs) U := by
  intro Γ l A B ctx
  apply (mixed_retraction large good pair U).transfer_sort_forallE_false _ ctx
  cases large with
  | false => exact propStruct_sort_forallE_false small_target
  | true => exact natIff_sort_forallE_false

theorem paired_conditions (large : Bool) (good : ordered [] xs = true)
    (pair : (published xs).Perm (published iffThenNat)) (U : Nat) :
    SpineConditions large xs U :=
  .of_shape_laws good (paired_laws large good pair U (exportedNames xs))

theorem paired_submitted (M : Places N) (assigned : Labels D f xs)
    (pair : (published xs).Perm (published iffThenNat)) (large : Bool) (U : Nat)
    (x y A : Expr) (F : Host N) :
    Checks F .open [] (article f large xs) ∧ Question M D f large xs U x y A F ↔
      Accepted .empty large xs ∧ Revision.Derives (finalTheory large xs) U .safe [] x y A :=
  submitted M D assigned large (fun good => paired_conditions large good pair U) x y A F

theorem paired_literals (M : Places N) (assigned : Labels D f xs)
    (good : ordered [] xs = true) (pair : (published xs).Perm (published iffThenNat))
    (U i j : Nat) (F : Host N) :
    Question M D f true xs U (litE i) (litE j) natE F ↔ i = j :=
  literal_question good (pair.mem_iff.mpr (.tail _ List.mem_cons_self))
    (paired_laws true good pair U (exportedNames xs)) M assigned i j F

theorem paired_selector {U : Nat} {Γ : List LocalDecl} {R yes no op c : Expr} {a b d : Bool}
    (good : ordered [] xs = true) (pair : (published xs).Perm (published iffThenNat))
    (ctx : ReadbackTerms.Entered .introduced U (exportedNames xs) (finalTheory true xs) .safe Γ)
    (table : ConditionalRounds.Table (finalTheory true xs) U .safe Γ R yes no op c a b d) :
    ¬ TypeGeneration.Proposition (finalTheory true xs) U .safe Γ R :=
  selector_data good (pair.mem_iff.mpr (.tail _ List.mem_cons_self))
    (paired_laws true good pair U (exportedNames xs)) ctx table

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
