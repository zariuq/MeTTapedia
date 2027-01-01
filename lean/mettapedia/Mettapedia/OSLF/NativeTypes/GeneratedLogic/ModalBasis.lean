module

public import Mettapedia.OSLF.NativeTypes.GeneratedLogic.Semantics
public import Mathlib.Data.Finset.Card

/-!
# Sharp size of a row for a single forward counting question

The row consists of occurrences. A qualifying occurrence contributes
its destination, counted up to the equality of the native structure.
The predicate on the destination and the label test stay fixed.

Retain a subset of the original occurrences. We require every live row
to remain live and one specified question to retain its truth value.
A positive threshold needs as many occurrences as the threshold. A
failed threshold survives every deletion. The same results apply to
the dual question by counting counterexamples.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.NativeTypes.GeneratedLogic.ModalBasis

variable {E X : Type*}
variable (S : NativeStructure X) (dest : E → X) (accept : E → Prop)

def hit (row : Finset E) (x : X) := ∃ e ∈ row, accept e ∧ dest e = x

def answers (row : Finset E) (n : ℕ) := S.AtLeast n (hit dest accept row)

structure Preserves (row kept : Finset E) (n : ℕ) : Prop where
  subset : kept ⊆ row
  live : row.Nonempty → kept.Nonempty
  test : answers S dest accept kept n ↔ answers S dest accept row n

theorem monotone {row kept : Finset E} {n : ℕ} (sub : kept ⊆ row)
    (witness : answers S dest accept kept n) : answers S dest accept row n := by
  apply NativeStructure.AtLeast.mono witness
  rintro x ⟨e,inside,ok,eq⟩
  exact ⟨e,sub inside,ok,eq⟩

theorem count_le (refl : ∀ x, S.same x x) {row : Finset E} {n : ℕ}
    (witness : answers S dest accept row n) : n ≤ row.card := by
  classical
  obtain ⟨xs,len,apart,all⟩ := witness
  have nodup : xs.Nodup := apart.imp (by intro a b diff eq; subst b; exact diff (refl a))
  have incl : xs.toFinset ⊆ row.image dest := by
    intro x h
    obtain ⟨e,mem,_,hit⟩ := all x (List.mem_toFinset.mp h)
    exact Finset.mem_image.mpr ⟨e,mem,hit⟩
  rw [← len,← List.toFinset_card_of_nodup nodup]
  exact (Finset.card_le_card incl).trans Finset.card_image_le

private theorem gather (row : Finset E) (xs : List X)
    (all : ∀ x ∈ xs, hit dest accept row x) :
    ∃ kept ⊆ row, kept.card ≤ xs.length ∧ ∀ x ∈ xs, hit dest accept kept x := by
  classical
  induction xs with
  | nil => exact ⟨∅,Finset.empty_subset _,le_rfl,by simp⟩
  | cons x xs ih =>
    obtain ⟨e,inside,ok,eq⟩ := all x (List.mem_cons_self ..)
    obtain ⟨kept,sub,small,covers⟩ := ih fun y mem => all y (List.mem_cons_of_mem _ mem)
    refine ⟨insert e kept,Finset.insert_subset_iff.mpr ⟨inside,sub⟩,
      (Finset.card_insert_le ..).trans (Nat.succ_le_succ small),?_⟩
    intro y mem
    rcases List.mem_cons.mp mem with rfl | rest
    · exact ⟨_,Finset.mem_insert_self ..,ok,eq⟩
    obtain ⟨t,mt,yes,ht⟩ := covers y rest
    exact ⟨_,Finset.mem_insert_of_mem mt,yes,ht⟩

open scoped Classical in
noncomputable def cost (row : Finset E) (n : ℕ) :=
  if 0 < n ∧ answers S dest accept row n then n else if row.Nonempty then 1 else 0

theorem lower_bound (refl : ∀ x, S.same x x) {row kept : Finset E} {n : ℕ}
    (ok : Preserves S dest accept row kept n) : cost S dest accept row n ≤ kept.card := by
  classical
  unfold cost
  split
  · rename_i h
    exact count_le S dest accept refl (ok.test.mpr h.2)
  · split
    · rename_i live
      exact Finset.card_pos.mpr (ok.live live)
    · exact Nat.zero_le _

theorem optimum (refl : ∀ x, S.same x x) (row : Finset E) (n : ℕ) :
    ∃ kept, Preserves S dest accept row kept n ∧ kept.card = cost S dest accept row n := by
  classical
  unfold cost
  split
  · rename_i h
    obtain ⟨xs,len,apart,all⟩ := h.2
    obtain ⟨kept,sub,small,chosen⟩ := gather dest accept row xs all
    have answer : answers S dest accept kept n := ⟨xs,len,apart,chosen⟩
    have need := count_le S dest accept refl answer
    exact ⟨kept,⟨sub,fun _ => Finset.card_pos.mp (h.1.trans_le need),
      ⟨monotone S dest accept sub,fun _ => answer⟩⟩,le_antisymm (len ▸ small) need⟩
  · rename_i h
    have stable {kept : Finset E} (sub : kept ⊆ row) (live : row.Nonempty → kept.Nonempty) :
        Preserves S dest accept row kept n := by
      refine ⟨sub,live,monotone S dest accept sub,?_⟩
      intro yes
      have zero : n = 0 := Nat.eq_zero_of_not_pos fun pos => h ⟨pos,yes⟩
      subst n
      exact S.atLeast_zero _
    split
    · rename_i live
      obtain ⟨e,mem⟩ := live
      exact ⟨{e},stable (Finset.singleton_subset_iff.mpr mem) (fun _ => Finset.singleton_nonempty _),
        Finset.card_singleton _⟩
    · rename_i empty
      exact ⟨∅,stable (Finset.empty_subset _) (fun h => (empty h).elim),rfl⟩

section Native
variable {n : ℕ} (env : Env X n) (state : X) (label : StepLabel) (test : Formula n)
    (row : Finset E) (listed : ∀ x, S.step state label x ↔ hit dest accept row x)

include listed in
theorem atLeast (count : ℕ) :
    S.sat env (.atLeast count .forward label test) state ↔
      answers S dest (fun e => accept e ∧ S.sat env test (dest e)) row count := by
  rw [NativeStructure.sat]
  apply NativeStructure.AtLeast.congr
  intro x
  change (S.step state label x ∧ _) ↔ _
  rw [listed]
  constructor
  · rintro ⟨⟨e,mem,ok,rfl⟩,yes⟩
    exact ⟨e,mem,⟨ok,yes⟩,rfl⟩
  · rintro ⟨e,mem,⟨ok,yes⟩,rfl⟩
    exact ⟨⟨e,mem,ok,rfl⟩,yes⟩

include listed in
theorem allButFewer (count : ℕ) :
    S.sat env (.allButFewer count .forward label test) state ↔
      ¬answers S dest (fun e => accept e ∧ ¬S.sat env test (dest e)) row count := by
  rw [NativeStructure.sat]
  apply not_congr
  apply NativeStructure.AtLeast.congr
  intro x
  change (S.step state label x ∧ _) ↔ _
  rw [listed]
  constructor
  · rintro ⟨⟨e,mem,ok,rfl⟩,no⟩
    exact ⟨e,mem,⟨ok,no⟩,rfl⟩
  · rintro ⟨e,mem,⟨ok,no⟩,rfl⟩
    exact ⟨⟨e,mem,ok,rfl⟩,no⟩

end Native
end Mettapedia.OSLF.NativeTypes.GeneratedLogic.ModalBasis
