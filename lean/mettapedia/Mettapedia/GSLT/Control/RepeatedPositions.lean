module

public import Mettapedia.GSLT.Control.RepeatedPaths

/-!
# Replaying a computation at all uses of an argument

A path available at one occurrence can be replayed in different
target positions. No assumption of disjoint syntax or injective
arguments is needed. The selected index, rather than comparison of
the argument values, determines which positions change.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.OperatorTemplates.Repetition

open Mettapedia.OSLF.MeTTaIL Syntax
open ContextSubstitution (Assignment)
open Relation (TransGen ReflTransGen)

variable {G : FrameSet} {R : Pattern → Pattern → Prop} {n i : Nat} {x y : Pattern}

theorem list_step (c : String) (left right : List Pattern)
    (a : Clear n left) (b : Clear n right) (h : TransGen (AtArgument G R n) x y) :
    TransGen (Move G R n) (.apply c (left ++ x :: right)) (.apply c (left ++ y :: right)) := by
  refine TransGen.lift (p := Move G R n) (fun t => Pattern.apply c (left ++ t :: right)) ?_ _ _ h
  rintro p q ⟨hp,hq,move⟩
  refine ⟨?_,?_,move c left right⟩
  · rw [Vacant.apply_iff,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨a,hp,b⟩
  · rw [Vacant.apply_iff,List.forall_mem_append,List.forall_mem_cons]
    exact ⟨a,hq,b⟩

theorem clear_append {xs ys} (left : Clear n xs) (right : Clear n ys) : Clear n (xs ++ ys) :=
  fun x m => (List.mem_append.mp m).elim (left x) (right x)

theorem clear_map {α : Type} {js : List α} {σ : α → Pattern}
    (given : ∀ j ∈ js, Vacant 0 n (σ j)) : Clear n (js.map σ) := by
  intro x mem
  obtain ⟨j,h,rfl⟩ := List.mem_map.mp mem
  exact given j h

variable (op : String) {σ τ : Assignment}
    (others : ∀ j, j ≠ i → σ j = τ j)
    (run : TransGen (AtArgument G R n) (σ i) (τ i))

include others run in
theorem sweep (js : List Nat) (left right : List Pattern) (a : Clear n left) (b : Clear n right)
    (initial : ∀ j ∈ js, Vacant 0 n (σ j)) (final : ∀ j ∈ js, Vacant 0 n (τ j)) :
    ReflTransGen (Move G R n) (.apply op (left ++ js.map σ ++ right))
      (.apply op (left ++ js.map τ ++ right)) := by
  induction js generalizing left with
  | nil => exact .refl
  | cons j js ih =>
    have finish := final j List.mem_cons_self
    have init : ∀ k ∈ js, Vacant 0 n (σ k) := fun k m => initial k (List.mem_cons_of_mem _ m)
    have after : ∀ k ∈ js, Vacant 0 n (τ k) := fun k m => final k (List.mem_cons_of_mem _ m)
    have first : ReflTransGen (Move G R n)
        (.apply op (left ++ σ j :: (js.map σ ++ right)))
        (.apply op (left ++ τ j :: (js.map σ ++ right))) := by
      by_cases same : j = i
      · subst j
        exact (list_step op _ _ a (clear_append (clear_map init) b) run).to_reflTransGen
      · rw [others j same]
    have rest := ih (left ++ [τ j]) (clear_append a (by simpa [Clear] using finish)) init after
    simp only [List.append_assoc,List.map_cons,List.cons_append] at rest ⊢
    exact first.trans rest

include others run in
theorem selected (js : List Nat) (active : i ∈ js)
    (initial : ∀ j ∈ js, Vacant 0 n (σ j)) (final : ∀ j ∈ js, Vacant 0 n (τ j)) :
    TransGen (Move G R n) (.apply op (js.map σ)) (.apply op (js.map τ)) := by
  obtain ⟨left,right,rfl⟩ := List.append_of_mem active
  have before (j) (m : j ∈ left) := initial j (List.mem_append_left _ m)
  have past (j) (m : j ∈ left) := final j (List.mem_append_left _ m)
  have rest (j) (m : j ∈ right) := initial j (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  have later (j) (m : j ∈ right) := final j (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  have lo : Clear n (σ i :: right.map σ) := by
    unfold Clear
    rw [List.forall_mem_cons]
    exact ⟨initial i (by simp),clear_map rest⟩
  have hi : Clear n (left.map τ ++ [τ i]) :=
    clear_append (clear_map past) (by simpa [Clear] using final i (by simp))
  have first := sweep op others run left [] _ (by simp [Clear]) lo before past
  have center := list_step op _ _ (clear_map past) (clear_map rest) run
  have last := sweep op others run right _ [] hi (by simp [Clear]) rest later
  simp only [List.map_append,List.map_cons,List.nil_append,List.append_nil,List.append_assoc,
    List.singleton_append] at first last ⊢
  exact TransGen.trans_right first (center.trans_left last)

theorem operation {f : Action} (h : Admitted f) {xs : List Pattern} (index : xs[i]? = some x)
    (clean : Clear n xs) (step : TransGen (AtArgument G R n) x y) :
    TransGen (Move G R n) (build f op xs) (build f op (xs.set i y)) := by
  obtain ⟨c,js,uses,act⟩ := reindex h op xs.length
  have lt := lt_of_getElem? index
  rw [act xs rfl,act _ (by simp)]
  have old : slots xs i = x := by simp [slots,index]
  have new : slots (xs.set i y) i = y := by simp [slots,List.getElem?_set_self lt]
  have unchanged : ∀ j, j ≠ i → slots xs j = slots (xs.set i y) j := by
    intro j ne
    rw [slots,slots,List.getElem?_set_ne (Ne.symm ne)]
  have before (j) (mem : j ∈ js) : Vacant 0 n (slots xs j) := by
    have hj := (uses j).mp mem
    simpa [slots,List.getElem?_eq_getElem hj] using clean _ (List.getElem_mem hj)
  have after (j) (mem : j ∈ js) : Vacant 0 n (slots (xs.set i y) j) := by
    by_cases same : j = i
    · subst j;rw [new]
      obtain ⟨_,_,endStep⟩ := TransGen.tail'_iff.mp step
      exact endStep.2.1
    · exact (unchanged j same) ▸ before j mem
  exact selected c unchanged (by rw [old,new];exact step) js ((uses i).mpr lt) before after

#print axioms operation

end Mettapedia.GSLT.Control.OperatorTemplates.Repetition
