module

public import Mettapedia.GSLT.Compilation.Correctness.DeclarationFamilies
public import Mettapedia.GSLT.Dynamics.CorrelatedRead

/-!
# When the endpoints of a collection declaration can be read separately

The consumer asks whether a pair of carrier heads occurs at a source
ordinal and depth. The alternatives are the actual checked visits at that
ordinal. The depth grows without a fixed upper bound. Two competing
visits eventually occur together, even if they first became available
at different depths.

These results concern membership of pairs of heads. They do not identify
the full instructions, their multiplicities or their binding plans.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CollectionReadApplicability

open Mettapedia.OSLF.MeTTaIL Syntax
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.Dynamics.CorrelatedRead
open Mettapedia.GSLT.Dynamics.ObservationQualified.Applicability (available)
open ResolvedCollections (carrierHead)

variable {V H : Type}

/-- Retaining the level prevents a later, more informative enumeration
from silently supplying a pair to an earlier one. -/
def independent (levels : Nat → List V) (read : V → H × H) : Prop :=
  Plan.separate ∈ available run (run .together) (membership H H Nat)
    (Set.range fun n => ((levels n).map read,n))

private theorem levels_iff (levels : Nat → List V) (read : V → H × H)
    (here : V → Prop)
    (origin : ∀ n v, v ∈ levels n → here v)
    (complete : ∀ v, here v → ∃ k, ∀ n ≥ k, v ∈ levels n)
    (paired : ∀ v, here v → (read v).1 = (read v).2) :
    independent levels read ↔ ∀ v, here v → ∀ w, here w → (read v).1 = (read w).1 := by
  have aligned (n : Nat) : ∀ row ∈ (levels n).map read, row.1 = row.2 := by
    intro row mem
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp mem
    exact paired v (origin n v hv)
  unfold independent
  rw [membership_plans]
  constructor
  · intro admits v hv w hw
    obtain ⟨i,left⟩ := complete v hv
    obtain ⟨j,right⟩ := complete w hw
    have closed : Rectangular ((levels (max i j)).map read) := admits _ ⟨max i j,rfl⟩
    exact (diagonal (aligned _)).mp closed _ (List.mem_map_of_mem (left _ (le_max_left i j)))
      _ (List.mem_map_of_mem (right _ (le_max_right i j)))
  · rintro agree _ ⟨n,rfl⟩
    apply (diagonal (aligned n)).mpr
    intro a ha b hb
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp ha
    obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hb
    exact agree v (origin n v hv) w (origin n w hw)

variable {base l : LanguageDef.Source} {R : TypedOccurrenceReader.Reading l}

def rewriteHeads (v : ResolvedCollections.Visit base R) :=
  (carrierHead v.result.source.left,carrierHead v.result.source.right)

def lawHeads (v : ResolvedEquations.Visit base R) :=
  (carrierHead v.law.left,carrierHead v.law.right)

theorem law_paired (v : ResolvedEquations.Visit base R) {k xs ys a b}
    (left : v.source.left = .collection k xs a)
    (right : v.source.right = .collection k ys b) :
    (lawHeads v).1 = (lawHeads v).2 := by
  have selected : ResolvedCollections.paired base (R.lawScope v.offer.position)
      (R.scopes.map (·.marked) |>.getD []) v.source.left v.source.right v.law.left v.law.right := by
    obtain ⟨o,result,ok⟩ := v
    simp only [ResolvedEquations.check,bind,Except.bind] at ok
    repeat' first | contradiction | split at ok
    cases ok
    assumption
  rw [left,right] at selected
  simp [ResolvedCollections.paired] at selected
  exact selected.1

theorem rewrite_iff (base : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.rewrites.length) {k xs ys a b}
    (left : (l.rewrites.get i).left = .collection k xs a)
    (right : (l.rewrites.get i).right = .collection k ys b) :
    independent (ResolvedCollections.atLevel base R i) rewriteHeads ↔
      ∀ v : ResolvedCollections.Visit base R, v.offer.position = i →
        ∀ w : ResolvedCollections.Visit base R, w.offer.position = i →
          carrierHead v.result.source.left = carrierHead w.result.source.left := by
  refine levels_iff (ResolvedCollections.atLevel base R i) rewriteHeads (fun v => v.offer.position = i) ?_ ?_ ?_
  · exact fun _ _ mem => ResolvedCollections.at_origin base R mem
  · rintro v rfl
    exact ResolvedCollections.eventually base R v
  · rintro v rfl
    exact (v.literal_update left right).2

theorem equation_iff (base : LanguageDef.Source) (R : TypedOccurrenceReader.Reading l)
    (i : Fin l.equations.length) {k xs ys a b}
    (left : (l.equations.get i).left = .collection k xs a)
    (right : (l.equations.get i).right = .collection k ys b) :
    independent (ResolvedEquations.atLevel base R i) lawHeads ↔
      ∀ v : ResolvedEquations.Visit base R, v.offer.position = i →
        ∀ w : ResolvedEquations.Visit base R, w.offer.position = i →
          carrierHead v.law.left = carrierHead w.law.left := by
  refine levels_iff (ResolvedEquations.atLevel base R i) lawHeads (fun v => v.offer.position = i) ?_ ?_ ?_
  · exact fun _ _ mem => ResolvedEquations.at_origin base R mem
  · rintro v rfl
    exact ResolvedEquations.eventually base R v
  · rintro v rfl
    exact law_paired v left right

end Mettapedia.GSLT.Compilation.Correctness.CollectionReadApplicability

