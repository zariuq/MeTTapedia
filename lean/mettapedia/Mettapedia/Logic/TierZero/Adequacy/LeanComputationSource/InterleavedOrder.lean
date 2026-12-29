module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.InterleavedDirectory
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.OrdinaryContinuation

/-!
# A scheduled command at an arbitrary cut

The dependencies for the next command are those already
published, in the order used by the static test. The actual
declaration has the same reference meaning at this prefix as
it does during traversal of the whole scheduled projection.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec

namespace BranchSchedule

noncomputable section

open LeanDeclarations.Revised (Admits)
open MixedArticleAgreement (publications publications_append)
open Revision.Core (Event result)

namespace Interleaving

variable {large : Bool} {all xs ys : List Command} {e : Entry} {c : Command}

def past (xs : List Command) := ((published xs).map key).reverse

theorem earlier (cut : List.IsPrefix (xs ++ ys) all) : List.IsPrefix xs all := by
  obtain ⟨rest,rfl⟩ := cut
  exact ⟨ys ++ rest,(List.append_assoc _ _ _).symm⟩

theorem included (cut : List.IsPrefix xs all) : published xs ⊆ published all := by
  obtain ⟨rest,rfl⟩ := cut
  rw [published_append]
  exact fun _ h => List.mem_append_left _ h

theorem included_keys (cut : List.IsPrefix xs all) : keys xs ⊆ keys all := by
  obtain ⟨rest,rfl⟩ := cut
  rw [keys,keys,published_append,List.map_append,List.append_assoc]
  intro k hit
  rw [List.mem_append] at hit ⊢
  exact hit.imp_right (List.mem_append_right _)

theorem present {k : Key} : k ∈ past xs ↔ owner k ∈ (published xs).flatMap exports := by
  rw [past,List.mem_reverse,List.mem_map,List.mem_flatMap]
  constructor
  · rintro ⟨e,mem,rfl⟩
    exact ⟨e,mem,BranchSchedule.included e⟩
  · rintro ⟨e,mem,given⟩
    exact ⟨e,mem,(exclusive given).symm⟩

theorem order (seen : List Key) (xs ys : List Command) :
    ordered seen (xs ++ ys) = true ↔ ordered seen xs = true ∧ ordered (past xs ++ seen) ys = true := by
  induction xs generalizing seen with
  | nil => simp [past,published,ordered]
  | cons c xs ih =>
    cases c with
    | ask i _ =>
      change (available seen (.standard i) && ordered seen (xs ++ ys)) = true ↔
        (available seen (.standard i) && ordered seen xs) = true ∧ ordered (past xs ++ seen) ys = true
      simp only [Bool.and_eq_true,ih,and_assoc]
    | publish e =>
      let ready := !seen.contains (key e) && available seen e
      have step : past (.publish e :: xs) ++ seen = past xs ++ key e :: seen := by
        rw [past,published,List.map_cons,List.reverse_cons,List.append_assoc]; rfl
      change (ready && ordered (key e :: seen) (xs ++ ys)) = true ↔
        (ready && ordered (key e :: seen) xs) = true ∧
          ordered (past (.publish e :: xs) ++ seen) ys = true
      rw [step]
      simp only [Bool.and_eq_true,ih,and_assoc]

theorem next_order (good : ordered [] xs = true) (c : Command) :
    ordered [] (xs ++ [c]) = true ↔ ordered (past xs) [c] = true := by
  rw [order,List.append_nil,and_iff_right good]

theorem actions_append (large : Bool) (xs ys : List Command) :
    actions large (xs ++ ys) = actions large xs ++ actions large ys := by
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    cases c with
    | ask i _ => exact congrArg (List.cons (.ask (CanonicalSchedule.event large i))) ih
    | publish e => exact congrArg (List.cons (.publish (event large e))) ih

theorem accepted (large : Bool) (good : ordered [] (xs ++ [c]) = true) :
    Verified (finalTheory large xs) (actions large [c]) := by
  have full : Verified .empty (actions large (xs ++ [c])) := (reference large).mpr good
  rw [actions_append,Verified.append] at full
  exact full.2

theorem declares (large : Bool) (good : ordered [] (xs ++ [.publish e]) = true) :
    Admits .standard (finalTheory large xs) (event large e) := by
  have here := (accepted large good).1
  cases here with
  | next step _ => exact step

theorem next_theory (large : Bool) (xs : List Command) (c : Command) :
    finalTheory large (xs ++ [c]) = result (finalTheory large xs) (publications (actions large [c])) := by
  rw [finalTheory,actions_append,publications_append,IndependentArticles.concat]
  rfl

theorem appended (large : Bool) (xs : List Command) (e : Entry) :
    finalTheory large (xs ++ [.publish e]) = (event large e).commit (finalTheory large xs) := by
  rw [next_theory,actions,actions,publications,publications,result,List.foldl_cons,Event.next_eq]
  rfl

end Interleaving
end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
