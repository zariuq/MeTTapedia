module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.FamilySchedules

/-!
# Merging ordered pieces of a proof library

Declarations inside one piece can depend on one another. Only independence between the pieces is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource


namespace IndependentArticles

open Mettapedia.Languages.Lean.Spec
open Revision
open Core (Event result)
open LeanDeclarations.Revised
open IndependentFamilies (Sequence names)
open FamilySchedules (Holds Fact)
open _root_.Lean (Name)

variable {p : AxiomPolicy} {t u : Theory} {X Y : List (List Event)}
    {xs ys : List Event} {lib : Library}

theorem concat (t : Theory) (xs ys : List Event) :
    result t (xs ++ ys) = result (result t xs) ys := by
  rw [result,List.foldl_append]
  rfl

theorem emissions (t : Theory) (xs ys : List Event) :
    names t (xs ++ ys) = names t xs ++ names t ys := by
  simp only [names,List.flatMap_append,List.map_append]

theorem together (base : t.Valid) (valid : u.Valid) (more : Grows t u)
    (initial : Sequence p t xs) (later : Sequence p u xs) (a : Fact) :
    Holds (result u xs) a ↔ Holds u a ∨ Holds (result t xs) a := by
  induction initial generalizing u with
  | empty => exact or_iff_left_of_imp (FamilySchedules.keep more a) |>.symm
  | @next t e es first rest ih =>
    cases later with
    | next now next =>
      have old := first.step.preserves base
      have new := now.step.preserves valid
      have done := rest.grows old.2
      have after := ih old.2 new.2 (PublicationOrder.commit more first) next
      unfold result
      rw [List.foldl_cons,List.foldl_cons,Event.next_eq,Event.next_eq]
      refine after.trans ?_
      rw [FamilySchedules.join more first now valid,or_assoc]
      exact or_congr_right (or_iff_right_of_imp (FamilySchedules.keep done.1 a))

theorem left_out (ok : t.Valid) (first : Sequence p t xs)
    (apart : List.Disjoint (names t xs) (names t ys)) {e : Event}
    (used : e ∈ ys) (fresh : PublicationOrder.Vacant t e) :
    PublicationOrder.Vacant (result t xs) e := by
  induction first with
  | empty => exact fresh
  | @next t f fs head rest ih =>
    obtain ⟨more,next⟩ := head.step.preserves ok
    have old : List.Disjoint ((records t f).map ConstInfo.name) ((records t e).map ConstInfo.name) := by
      intro key owned taken
      obtain ⟨c,m,rfl⟩ := List.mem_map.mp taken
      have mem : c ∈ ys.flatMap (records t) := List.mem_flatMap.mpr ⟨e,used,m⟩
      exact apart (by rw [IndependentFamilies.cons]; exact List.mem_append_left _ owned)
        (List.mem_map_of_mem mem)
    rw [result,List.foldl_cons,Event.next_eq]
    refine ih next ?_ (IndependentFamilies.unoccupied old fresh)
    rw [IndependentFamilies.kept more,IndependentFamilies.kept more]
    intro n here
    exact apart (by rw [IndependentFamilies.cons]; exact List.mem_append_right _ here)

theorem join (ok : t.Valid) (a : Sequence p t xs) (b : Sequence p t ys)
    (apart : List.Disjoint (names t xs) (names t ys)) :
    Sequence p t (xs ++ ys) := by
  obtain ⟨more,next⟩ := a.grows ok
  refine Sequence.split.mpr ⟨a,(b.rebase ok more next).mpr ?_⟩
  exact fun e m => left_out ok a apart m ((b.distinct ok).2 e m)

/-- The interior of each list is ordered. Different lists see the
same starting theory, but may read different parts of it. -/
def Independent (p : AxiomPolicy) (t : Theory) (X : List (List Event)) :=
  (names t X.flatten).Nodup ∧ ∀ xs ∈ X, Sequence p t xs

theorem run (ok : t.Valid) (ready : Independent p t X) :
    Sequence p t X.flatten := by
  induction X with
  | nil => exact .empty
  | cons xs X ih =>
    obtain ⟨distinct,each⟩ := ready
    rw [List.flatten_cons,emissions,List.nodup_append] at distinct
    rw [List.flatten_cons]
    refine join ok (each xs List.mem_cons_self)
      (ih ⟨distinct.2.1,fun ys m => each _ (List.mem_cons_of_mem _ m)⟩) ?_
    intro name left right
    exact distinct.2.2 _ left _ right rfl

theorem Independent.permute (ready : Independent p t X) (perm : X.Perm Y) :
    Independent p t Y := by
  have order := (perm.flatten.flatMap_right (records t)).map ConstInfo.name
  exact ⟨order.nodup_iff.mp ready.1,fun _ m => ready.2 _ (perm.mem_iff.mpr m)⟩

theorem all_orders (ok : t.Valid) :
    (∀ Y, X.Perm Y → Sequence p t Y.flatten) ↔ Independent p t X := by
  constructor
  · intro all
    refine ⟨((all _ (.refl _)).distinct ok).1,?_⟩
    intro xs present
    obtain ⟨before,after,rfl⟩ := List.append_of_mem present
    have start := all _ List.perm_middle
    rw [List.flatten_cons] at start
    exact (Sequence.split.mp start).1
  · exact fun ready _ perm => run ok (ready.permute perm)

theorem includes (ok : t.Valid) (ready : Independent p t X) (a : Fact) :
    Holds (result t X.flatten) a ↔ Holds t a ∨ ∃ xs ∈ X, Holds (result t xs) a := by
  induction X with
  | nil => simp [result]
  | cons xs X ih =>
    obtain ⟨distinct,each⟩ := ready
    have first := each xs List.mem_cons_self
    have both := run ok ⟨distinct,each⟩
    obtain ⟨more,valid⟩ := first.grows ok
    rw [List.flatten_cons,emissions,List.nodup_append] at distinct
    have rest : Independent p t X := ⟨distinct.2.1,fun ys m => each _ (List.mem_cons_of_mem _ m)⟩
    rw [List.flatten_cons] at both ⊢
    rw [concat,together ok valid more (run ok rest) (Sequence.split.mp both).2,ih rest,
      List.exists_mem_cons_iff,or_left_comm (a := Holds (result t xs) a) (b := Holds t a)]

theorem order_invariant (ok : t.Valid) (ready : Independent p t X) (perm : X.Perm Y) :
    result t X.flatten = result t Y.flatten := by
  have other := ready.permute perm
  have left := ((run ok ready).grows ok).1
  have right := ((run ok other).grows ok).1
  refine FamilySchedules.determined ?_ (left.revision.symm.trans right.revision)
    (left.projection.symm.trans right.projection)
  intro a
  rw [includes ok ready,includes ok other]
  simp only [perm.mem_iff]

end IndependentArticles
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
