module

public import Mettapedia.GSLT.Dynamics.PositiveWitnesses
public import Mettapedia.SetTheory.Hyperuniverse.PositiveStocks

/-!
# Classes of worlds as an exact observation of revisable proofs

Inclusion asks whether a client can lose its final proof on replacing
one family of positive derivations by another. Equality is precisely
equality of minimal supports, not equality of proof counts.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.WorldModel.StockInterpretation

open Mettapedia.Data
open Mettapedia.GSLT.Dynamics PositiveWitnesses CoherentRecords SupportProfiles
open Mettapedia.SetTheory.Hyperuniverse PositiveTests

variable {P A : Type} [DecidableEq P]
  {mark : P → Expression} (faithful : Function.Injective (value ∘ mark))
  (v : A → P)

include faithful in
theorem replacement (p q : PositiveTest A) :
    PositivePlans.subset (PositiveStocks.classOf (mark ∘ v) p)
      (PositiveStocks.classOf (mark ∘ v) q) = true ↔
    ∀ r, 0 < (retain List.toFinset r (paths v p)).length →
      0 < (retain List.toFinset r (paths v q)).length := by
  rw [PositiveStocks.included_iff faithful,← finite_edits]
  simp only [← counts, live]

include faithful in
theorem preserves (p q : PositiveTest A) :
    PositivePlans.same (PositiveStocks.classOf (mark ∘ v) p)
      (PositiveStocks.classOf (mark ∘ v) q) = true ↔
    basis List.toFinset (paths v p) = basis List.toFinset (paths v q) := by
  have two := and_congr (replacement faithful v p q) (replacement faithful v q p)
  simp only [PositivePlans.subset_iff,← counts,live] at two
  rw [PositivePlans.same_iff,← all_live]
  constructor
  · intro e r
    obtain ⟨l,u⟩ := two.mp (by rw [e]; exact ⟨fun _ h => h,fun _ h => h⟩)
    exact ⟨l r,u r⟩
  · intro h
    obtain ⟨l,u⟩ := two.mpr ⟨fun r => (h r).mp,fun r => (h r).mpr⟩
    exact member_ext _ _ fun x => ⟨l x,u x⟩

namespace Controls

abbrev test := PositiveTest ℕ

def first : test := .either (.both (.atom 0) (.atom 1)) (.both (.atom 2) (.atom 3))
def second : test := .either (.both (.atom 0) (.atom 2)) (.both (.atom 1) (.atom 3))

open PositiveStocks (stock classOf code)

theorem complementary :
    PositivePlans.mem (stock code [2,3]) (classOf code first) = true ∧
    PositivePlans.mem (stock code [2,3]) (classOf code second) = false ∧
    PositivePlans.subset (classOf code first) (classOf code second) = false ∧
    PositivePlans.subset (classOf code second) (classOf code first) = false := by
  decide

theorem repeated :
    PositivePlans.same (classOf code first) (classOf code (.either first first)) = true ∧
      weigh (present ∅) first = 2 ∧ weigh (present ∅) (.either first first) = 4 := by
  refine ⟨?_,by decide,by decide⟩
  rw [PositivePlans.same_iff]
  apply member_ext
  intro x
  rw [PositiveStocks.mem_class,PositiveStocks.mem_class,PositiveTest.Holds,or_self]

end Controls

/-- A withdrawal is tested by returning one source. Positive
survival can only increase when that source is returned. -/
def absent (v : A → P) (q : PositiveTest A) (r : Finset P) : Bool :=
  !(q.eval fun a => decide (v a ∉ r))

theorem absent_iff (q : PositiveTest A) (r : Finset P) :
    absent v q r = true ↔ ¬ q.Holds (fun a => v a ∉ r) := by
  rw [absent,Bool.not_eq_true',← Bool.not_eq_true]
  exact not_congr (PositiveTest.eval_iff (fun a => by simp) q)

def reduce (q : PositiveTest A) (r : Finset P) : List P → Finset P
  | [] => r
  | x :: xs =>
    reduce q (if absent v q (r.erase x) then r.erase x else r) xs

def Survives (q : PositiveTest A) (r : Finset P) : Prop :=
  q.Holds (fun a => v a ∉ r)

theorem restore {q : PositiveTest A} {r s : Finset P}
    (sub : s ⊆ r) (hit : Survives v q r) : Survives v q s :=
  q.mono (fun _ h e => h (sub e)) hit

theorem reducing (q : PositiveTest A) (xs : List P) (r : Finset P)
    (miss : ¬ Survives v q r) :
    let s := reduce v q r xs
    s ⊆ r ∧ ¬ Survives v q s ∧ ∀ x ∈ xs, x ∈ s → Survives v q (s.erase x) := by
  induction xs generalizing r with
  | nil => exact ⟨Finset.Subset.refl _,miss,by simp⟩
  | cons x xs ih =>
    rw [reduce]
    split
    · rename_i remove
      obtain ⟨u,h,single⟩ := ih _ ((absent_iff ..).mp remove)
      refine ⟨u.trans (Finset.erase_subset ..),h,?_⟩
      intro y hy present
      rcases List.mem_cons.mp hy with rfl | old
      · exact ((Finset.mem_erase.mp (u present)).1 rfl).elim
      · exact single y old present
    · rename_i hold
      obtain ⟨u,h,single⟩ := ih r miss
      refine ⟨u,h,?_⟩
      intro y hy present
      rcases List.mem_cons.mp hy with rfl | old
      · apply restore v (Finset.erase_subset_erase _ u)
        exact not_not.mp (mt (absent_iff ..).mpr hold)
      · exact single y old present

/-- The order may change which explanation is returned. The edit
always remains a separation and no strictly smaller edit inside it
can still separate in the same direction. -/
theorem minimal_withdrawal (p q : PositiveTest A) (xs : List P) (r : Finset P)
    (covers : ∀ a ∈ r, a ∈ xs) (hit : Survives v p r) (miss : ¬ Survives v q r) :
    let s := reduce v q r xs
    s ⊆ r ∧ Survives v p s ∧ ¬ Survives v q s ∧ ∀ t ⊂ s, Survives v q t := by
  obtain ⟨le,away,single⟩ := reducing v q xs r miss
  refine ⟨le,restore v le hit,away,?_⟩
  intro t smaller
  obtain ⟨a,hs,ht⟩ := Finset.exists_of_ssubset smaller
  have sub : t ⊆ (reduce v q r xs).erase a := by
    intro b hb
    exact Finset.mem_erase.mpr ⟨fun e => ht (e ▸ hb),smaller.1 hb⟩
  exact restore v sub (single _ (covers _ (le hs)) hs)

theorem not_minimum :
    let q : PositiveTest ℕ := .both (.atom 0) (.either (.atom 1) (.atom 2))
    reduce id q {0,1,2} [0,1,2] = {1,2} ∧ reduce id q {0,1,2} [1,2,0] = {0} := by
  decide

end Mettapedia.Logic.WorldModel.StockInterpretation
