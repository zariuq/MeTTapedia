module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveOfferCodes
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecovery
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedProviderCodes

/-!
# Uniform checker for a particular complete record
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Codes

open Mettapedia.Computability CodeComputable
open Mettapedia.OSLF.MeTTaIL
open EngineCoded.Schematic (TuplesComputable)
open EngineCoded.Schematic.Uniform
open Paths (Mode)
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Paths
open scoped Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Numeric

variable {ι β γ : Type} [Coded ι] [Coded β] [Coded γ]

private theorem product (choice : ι → β → List γ)
    (pick : CodeComputable₂ choice) :
    CodeComputable fun z : ι × List β => z.2.mapM (choice z.1) := by
  let step := fun (z : ι × List β) (x : β) (ys : List (List γ)) =>
    (choice z.1 x).flatMap fun y => ys.map (y :: ·)
  have move : CodeComputable fun z : (ι × List β) × β × List (List γ) =>
      step z.1 z.2.1 z.2.2 :=
    list_flatMap (image := fun (z : (ι × List β) × β × List (List γ)) y => z.2.2.map (y :: ·))
      (pick.comp (pair (fst.comp fst) (fst.comp snd)))
      (list_map (image := fun z r => z.2 :: r) (snd.comp (snd.comp fst))
        (list_cons (snd.comp fst) snd))
  refine (list_foldr (step := step) snd (const [[]]) move).of_eq ?_
  rintro ⟨i,xs⟩
  let fn := fun x (ys : List (List γ)) => (choice i x).flatMap fun y => ys.map (y :: ·)
  change xs.foldr fn [[]] = xs.mapM (choice i)
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldr_cons,ih,List.mapM_cons]
    simp only [fn,bind,pure,List.map_eq_flatMap]

variable {m : Mode} {family : ι → Steps} (env : TuplesComputable fun i => (family i).env)
    (object : CodeComputable fun i => Conversion.dataOf (family i).language)
    {offers : ι → m.Offers} (supply : CodeComputable offers)
    (rules : CodeComputable fun i => Numeric.table ((family i).atBound 0))

include env object supply rules

theorem traces_computable :
    CodeComputable fun z : ι × Receipt => show List (List (Item m)) from
      (configured m (family z.1) (offers z.1)).traces z.2 := by
  have reqs := requests_computable.comp (pair (rules.comp fst) snd)
  let choose := fun (i : ι) r => show List (Item m) from
    (configured m (family i) (offers i)).menu r
  have products := product choose (menu_computable env object supply)
  refine (option_casesOn (onSome := fun z rs => rs.mapM (choose z.1))
    reqs list_nil (products.comp (pair (fst.comp fst) snd))).of_eq ?_
  intro z
  change _ = (Primitive.requests (Numeric.table ((family z.1).atBound 0)) z.2).toList.flatMap
    (List.mapM (choose z.1))
  cases Primitive.requests (Numeric.table ((family z.1).atBound 0)) z.2 with
  | none => rfl
  | some rs => exact (List.flatMap_singleton _ _).symm

theorem annotate_computable :
    CodeComputable fun z : ι × Receipt => show List (Record m) from
      (configured m (family z.1) (offers z.1)).annotate z.2 :=
  list_map (image := fun (z : ι × Receipt) xs => Record.mk (m := m) z.2 xs) (traces_computable env object supply rules)
    (make.comp (pair (snd.comp fst) snd))

local instance : DecidableEq Numeric.Test := inferInstance

theorem audit_computable :
    CodeComputable fun z : ι × Record m =>
      (configured m (family z.1) (offers z.1)).audit z.2.receipt z.2.trace := by
  have parts : CodeComputable fun z : ι × Record m => (z.2.receipt,z.2.trace) := fields_of.comp snd
  have rows := (traces_computable env object supply rules).comp
    (pair fst (fst.comp parts))
  refine (list_any (test := fun z ys => decide (ys = z.2.trace)) rows
    (Conversion.decide_eq_computable (trace m) snd ((snd.comp parts).comp fst))).of_eq ?_
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [← Catalog.traces_iff]
  simp only [List.any_eq_true,decide_eq_true_eq,exists_eq_right]

omit rules in
theorem guards : Numeric.GateComputable fun i =>
    (configured m (family i) (offers i)).family.gate :=
  (Numeric.supplied env object m).comp (pair (pair fst (supply.comp fst)) snd)

theorem replay_computable {q : ∀ i, (configured m (family i) (offers i)).family.Question}
    (targets : CodeComputable fun i => Numeric.goal
      (configured m (family i) (offers i)).family (q i)) :
    CodeComputable fun z : ι × Record m =>
      ((configured m (family z.1) (offers z.1)).replay (q z.1) z.2).isSome := by
  let f := fun i => (configured m (family i) (offers i)).family
  have ask : CodeComputable fun z : ι × Record m => (z.2.receipt,z.2.trace) := fields_of.comp snd
  have read := (Numeric.verify_computable (guards env object supply)).comp
    (pair fst (pair (rules.comp fst) (pair (targets.comp fst) (fst.comp ask))))
  refine (CodeComputable.and (audit_computable env object supply rules) read).of_eq ?_
  intro z
  unfold Catalog.replay
  split
  · rename_i ok
    rw [ok,Bool.true_and]
    exact Bool.eq_iff_iff.mpr (Numeric.verify_iff (f z.1) (q z.1) z.2.receipt)
  · rename_i fail
    rw [Bool.eq_false_iff.mpr fail,Bool.false_and]
    rfl

variable (names : CodeComputable fun i => Numeric.labels ((family i).atBound 0))
include names

theorem issue_computable :
    CodeComputable fun z : ι × Record m => (configured m (family z.1) (offers z.1)).issue z.2 :=
  CodeComputable.ite (audit_computable env object supply rules)
    ((Numeric.check_computable (f := fun i => (configured m (family i) (offers i)).family)
      (guards env object supply) rules names).comp (pair fst (fst.comp (fields_of.comp snd)))) option_none

theorem expand_computable :
    CodeComputable fun z : ι × Receipt => show List (Record m) from
      (configured m (family z.1) (offers z.1)).expand z.2 :=
  CodeComputable.ite (option_isSome
    (Numeric.check_computable (f := fun i => (configured m (family i) (offers i)).family)
      (guards env object supply) rules names))
    (annotate_computable env object supply rules) list_nil

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Codes
