module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleExtraction
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleSupport
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ScheduleInversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.NaturalExtensionConversion

/-!
# Enlarging the natural recursor in any scheduled library

Remove the natural entry and keep every other publication and
question. The common theory contains no occurrence of the recursor
in its signatures or equations. In either publication order both
policies give disjoint joins with this same theory.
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

open NatWeakHead
open InversionTransfer
open NaturalExtension (Extension unchanged)
open IndependentSignatures (Join)

variable {xs : List Command}

theorem same_without_naturals (away : Entry.standard .natural ∉ published xs) :
    finalTheory false xs = finalTheory true xs := by
  rw [finalTheory,finalTheory,issued,issued]
  apply congrArg (Revision.Core.result .empty)
  apply List.map_congr_left
  intro entry member
  cases entry with
  | family => rfl
  | standard i =>
    cases i <;> first | rfl | exact (away member).elim

variable (good : ordered [] xs = true) (used : Entry.standard .natural ∈ published xs)
include good used

theorem natural_parts :
    ∃ ys, ordered [] ys = true ∧
      List.Disjoint [natRecName] ((published ys).flatMap exports) ∧
      Join (finalTheory false ys) natSmallTheory (finalTheory false xs) ∧
      Join (finalTheory false ys) natTheory (finalTheory true xs) := by
  let ys := omitKey (.inl .natural) xs
  have other : ordered [] ys = true := natural_independent.remove good
  have order : (published xs).Perm (published ys ++ published natural) := extracted good used
  have disjoint := separate_parts good order
  have absent : Entry.standard .natural ∉ published ys :=
    fun m => (retained.mp m).2 rfl
  have join (large) := signature_join (ys := natural) other rfl good order large
  have first := join false
  have second := join true
  rw [natural_theory] at first second
  rw [← same_without_naturals absent] at second
  refine ⟨ys,other,?_,first,second⟩
  intro n member hit
  obtain rfl := List.mem_singleton.mp member
  exact disjoint hit (.tail _ (.tail _ (.tail _ List.mem_cons_self)))

theorem expansion : Extension (finalTheory false xs) (finalTheory true xs) := by
  obtain ⟨ys,other,away,small,large⟩ := natural_parts good used
  refine ⟨small.right,large.right,(library true good).2.1.valid.hidden,?_,?_,?_,?_,?_⟩
  · intro n ci hit different
    rcases small.cover hit with old | number
    · exact ⟨large.left.visible.lookup old,unchanged (outside_type false other away old)⟩
    rcases natSmallTheory_visible_lookup number with
      ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,_⟩
    · exact ⟨large.right.visible.lookup natTheory_lookup_nat,rfl⟩
    · exact ⟨large.right.visible.lookup natTheory_lookup_zero,unchanged (by decide +kernel)⟩
    · exact ⟨large.right.visible.lookup natTheory_lookup_succ,unchanged (by decide +kernel)⟩
    · exact (different rfl).elim
  · intro n ci v hit body
    rw [no_value false good hit] at body
    cases body
  · intro df law
    have old := (small.equations law).resolve_right (natSmallTheory_no_equations _)
    obtain ⟨l,r,ty⟩ := outside_law false other away old
    exact ⟨large.left.laws old,unchanged l,unchanged r,unchanged ty⟩
  · intro n grant
    obtain ⟨item,rfl⟩ := fields false good (.inl grant)
    exact (grants true good item).1
  · intro n grant
    obtain ⟨item,rfl⟩ := fields false good (.inr grant)
    exact (grants true good item).2

theorem enlarge {U : Nat} {Γ : List LocalDecl} {x y T : Expr}
    (typed : Revision.Derives (finalTheory false xs) U .safe Γ x y T) :
    Revision.Derives (finalTheory true xs) U .safe (mapCtx natSmallTranslate Γ)
      (natSmallTranslate x) (natSmallTranslate y) (natSmallTranslate T) :=
  ((expansion good used).interprets.morphism U).map_derives typed

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
