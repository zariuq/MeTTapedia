module

public import Mettapedia.GSLT.Compilation.Correctness.DisplayCongruence
public import Mettapedia.GSLT.Compilation.Correctness.Interpretations.LawPreservation

/-!
# A term displays what the laws make of it

The laws of the operators on collections are applied to a term from the
inside outwards. Nested collections are spliced, units are dropped, and a
splicing collection whose members are all one becomes that member. Each of
these changes is a display. So the result stands for the term wherever
terms are compared up to displays.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Mettapedia.OSLF.MeTTaIL.Syntax (CollType)
open ConstructorNames (collLit)

variable {T : Theory} {o : CollectionLaw} {n : Nat}

theorem law_applies (mem : o ∈ laws T) : o.Applies T := by
  obtain ⟨_,source,read⟩ := List.mem_filterMap.mp mem
  exact applies source read

/-- A splicing collection whose members are all one displays that member. -/
theorem displays_one (law : o.Applies T) (yes : o.flatten) {x : Term n} {ys : List (Term n)}
    (one : alone o.kind (x :: ys)) : Related T (o.collection (x :: ys)) x := by
  refine .trans ?_ (CollectionLaw.one_member law yes x)
  by_cases set : o.kind = .hashSet
  · rw [set] at one
    refine .app (.same _) (.symm ?_)
    rw [set]
    refine (Related.same (liftClosed o.element)).members
      (eq := fun u v => decide (u = v) || same u v) (fun u v h => ?_) ?_
    · rcases Bool.or_eq_true_iff.mp h with same | same
      · obtain rfl := of_decide_eq_true same
        exact .same _
      · exact same_related same
    · simp only [sameMembers,List.all_cons,List.all_nil,List.any_cons,List.any_nil,decide_true,
        Bool.true_or,Bool.or_false,Bool.and_true,Bool.true_and]
      refine List.all_eq_true.mpr fun y mem => ?_
      exact Bool.or_eq_true_iff.mpr (.inr (List.all_eq_true.mp one y mem))
  · cases ys with
    | nil => exact .same _
    | cons y ys =>
      cases kind : o.kind with
      | hashSet => exact absurd kind set
      | _ => rw [kind] at one; cases one

/-- One use of a law is a display. -/
theorem displays_reduct (law : o.Applies T) (xs : List (Term n)) :
    Related T (o.collection xs) (o.reduct xs) := by
  have flat := CollectionLaw.flat_core (o := o) xs
  unfold CollectionLaw.reduct
  split
  · rename_i none
    have go := CollectionLaw.displays_simplest law xs
    rwa [← flat,none] at go
  · rename_i x ys form
    have first : Related T (o.collection xs) (o.collection (x :: ys)) :=
      CollectionLaw.same_members law (form ▸ flat.symm)
    split
    · rename_i both
      obtain ⟨yes,one⟩ := Bool.and_eq_true_iff.mp both
      exact first.trans (displays_one law yes one)
    · exact first

/-- Each term displays the one that the laws make of it. -/
theorem displays_applyLaws (T : Theory) {n : Nat} (t : Term n) :
    Related T t (applyLaws (laws T) t) := by
  induction t with
  | var | const => exact .same _
  | head u => exact .step (.head ((level_iff _ _).mp (level_leveled u).symm))
  | pi _ _ one two => exact .pi one two
  | sigma _ _ one two => exact .sigma one two
  | id _ _ _ one two three => exact .id one two three
  | lam _ one => exact .lam one
  | pair _ _ one two => exact .pair one two
  | fst _ one => exact .fst one
  | snd _ one => exact .snd one
  | refl _ one => exact .refl one
  | app f x one two =>
    refine (Related.app one two).trans ?_
    change Related T _ (useLaw (laws T) (applyLaws (laws T) f) (applyLaws (laws T) x))
    rcases useLaw_cases (L := laws T) (applyLaws (laws T) f) (applyLaws (laws T) x) with
      ⟨same,_⟩ | ⟨o,xs,found,left,right,same⟩
    · rw [same]
      exact .same _
    · rw [same,left,right]
      exact displays_reduct (law_applies (lawAt_some found).1) xs

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion.Display
