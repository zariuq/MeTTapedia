module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Independent
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.RelativeSelection
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.SelectedSpine
public import Mettapedia.GSLT.Dynamics.EffectTraceInterleaving

/-!
# Interleavings of two independently checked source articles

Each piece may bind many names and use its earlier definitions.
Requirements may be repeated. Interleaving their steps in any
order preserving each internal history works exactly when their
publication names are disjoint. The same dependent continuation
can then be checked after any of these interleavings.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

namespace Independent

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Dynamics.EffectTraceInterleaving (Shuffle)
open Articles (Policy)
open CodedDerivations (Places)
open DeclarationOrder (Library after)
open Execution (Checks)
open SelectedSpine (Host)
open RelativeSelection (split splice)

variable {N : Type} {p : Policy} {old now : Library N} {xs ys zs ws tail : Part N p} {n : N}
    {S : Files.Says N}

theorem writes_perm (order : xs.Perm ys) : (writes xs).Perm (writes ys) := by
  induction order with
  | nil => exact .nil
  | cons a _ ih => cases a <;> first | exact ih | exact .cons _ ih
  | swap a b => cases a <;> cases b <;> first | exact .refl _ | exact .swap _ _ _
  | trans _ _ left right => exact left.trans right

theorem after_perm (old : Library N) (order : xs.Perm ys) :
    (after old xs).Perm (after old ys) := by
  have grow {left right : Library N} (prior : left.Perm right) (more : Part N p) :
      (after left more).Perm (after right more) := by
    induction more generalizing left right with
    | nil => exact prior
    | cons a _ ih =>
      cases a with
      | require | «lemma» => exact ih prior
      | publish n s => exact ih (prior.cons (n,s))
  induction order generalizing old with
  | nil => exact .refl _
  | cons a _ ih =>
    cases a with
    | require | «lemma» => exact ih old
    | publish n s => exact ih ((n,s)::old)
  | swap a b =>
    cases a <;> cases b <;> first | exact .refl _ | exact grow (.swap _ _ _) _
  | trans _ _ left right => exact (left old).trans (right old)

variable [DecidableEq N] {F : Host N}

private theorem lift_other (other : Checks F p old ys)
    (apart : (writes (.publish n S :: xs)).Disjoint (writes ys)) (actual : Files.Says N) :
    Checks F p ((n,actual)::old) ys ∧ (writes xs).Disjoint (writes ys) := by
  refine ⟨(rebase other (fun _ m => List.mem_cons_of_mem _ m)).mpr ?_,
    fun _ m => apart (.tail _ m)⟩
  intro i used present
  rcases List.mem_cons.mp present with rfl | earlier
  · exact apart List.mem_cons_self used
  exact fresh other used earlier

theorem shuffle (left : Checks F p old xs) (right : Checks F p old ys)
    (apart : (writes xs).Disjoint (writes ys)) (order : Shuffle xs ys zs) :
    Checks F p old zs := by
  induction order generalizing old with
  | nil => exact .empty
  | left _ ih =>
    cases left with
    | require ready ran rest => exact .require ready ran (ih rest right apart)
    | @publish _ _ _ small _ unused ready ran alike rest =>
      obtain ⟨other,later⟩ := lift_other right apart small
      exact .publish unused ready ran alike (ih rest other later)
  | right _ ih =>
    cases right with
    | require ready ran rest => exact .require ready ran (ih left rest apart)
    | @publish _ _ _ small _ unused ready ran alike rest =>
      obtain ⟨other,later⟩ := lift_other left apart.symm small
      exact .publish unused ready ran alike (ih other rest later.symm)

theorem shuffle_iff (left : Checks F p old xs) (right : Checks F p old ys)
    (order : Shuffle xs ys zs) :
    Checks F p old zs ↔ (writes xs).Disjoint (writes ys) := by
  refine ⟨?_,fun apart => shuffle left right apart order⟩
  intro accepted
  have distinct := (writes_perm order.perm_append).nodup_iff.mp (unique accepted)
  rw [writes_append,List.nodup_append] at distinct
  exact fun n here there => distinct.2.2 n here n there rfl

theorem all_shuffles (M : Places N) (ordered : (old.map Prod.fst).Nodup) :
    (∀ zs, Shuffle xs ys zs → Checks F p old zs) ↔
      Checks F p old xs ∧ Checks F p old ys ∧ (writes xs).Disjoint (writes ys) := by
  constructor
  · intro every
    have serial := every _ (.append xs ys)
    have left := (split M ordered serial).1
    have right := (split M ordered (every _ (.append_commuted xs ys))).1
    exact ⟨left,right,(shuffle_iff left right (.append _ _)).mp serial⟩
  · rintro ⟨left,right,apart⟩ _
    exact shuffle left right apart

theorem carry (order : old.Perm now) (ready : Checks F p old tail) : Checks F p now tail :=
  (rebase ready order.subset).mpr fun _ written seen =>
    fresh ready written ((order.map Prod.fst).mem_iff.mpr seen)

theorem later (M : Places N) (ordered : (old.map Prod.fst).Nodup)
    (left : Checks F p old xs) (right : Checks F p old ys)
    (one : Shuffle xs ys zs) (two : Shuffle xs ys ws) (tail : Part N p) :
    Checks F p old (zs ++ tail) ↔ Checks F p old (ws ++ tail) := by
  have before := (shuffle_iff left right one).trans (shuffle_iff left right two).symm
  have prior := after_perm old (one.perm_append.trans two.perm_append.symm)
  constructor
  · intro full
    obtain ⟨first,rest⟩ := split M ordered full
    exact splice M ordered (before.mp first) (carry prior rest)
  · intro full
    obtain ⟨first,rest⟩ := split M ordered full
    exact splice M ordered (before.mpr first) (carry prior.symm rest)

end Independent
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
