module

public import Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveMerge

/-!
# Restoring review authority after compressing a named menu

An import profile need not distinguish all contributions one at a
time. The only possible obstruction to regaining the two tallies
from the answer counts is a particular three-name ambiguity within
one import class.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveRestoration

open Mettapedia.GSLT.Dynamics.NamedMergeObservation
open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open LiveMotiveHandoff (Mode)
open LiveMotiveMerge (countWork width work)
open scoped Classical

variable {ι A : Type} (choose : ι → Mode) (batch : A → Finset ι)

def collision :=
  ∃ x y z, x ≠ y ∧ choose x = .share ∧ choose y = .share ∧ choose z = .fresh ∧
    signature batch x = signature batch z ∧ signature batch y = signature batch z

noncomputable def tally (S : Finset ι) (m : Mode) :=
  (S.filter fun x => choose x = m).card

theorem totals (S : Finset ι) :
    score (width choose) S = 2 * tally choose S .share + 4 * tally choose S .fresh ∧
    score (countWork choose) S =
      (score (width choose) S, 2 * tally choose S .share + 6 * tally choose S .fresh) := by
  induction S using Finset.induction_on with
  | empty => simp [score,tally]; rfl
  | @insert x S out ih =>
    unfold tally score at *
    rw [Finset.sum_insert out,Finset.sum_insert out,ih.2,ih.1]
    cases h : choose x <;>
      simp [Finset.filter_insert,h,width,countWork,work,LiveMotiveHandoff.calls,
        ProgrammedDemand.fresh,LiveMotiveHandoff.choices,PolarizedNeedMachine.Settlement.FunctionChoice.priceAt,
        Finset.card_insert_of_notMem,out] <;> omega

private theorem triple (p : Set A) (U V : Finset ι)
    (lu : ∀ i ∈ U, signature batch i = p) (lv : ∀ i ∈ V, signature batch i = p)
    (left : 2 ≤ tally choose U .share) (right : 1 ≤ tally choose V .fresh) :
    collision choose batch := by
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp left
  obtain ⟨z,hz⟩ := Finset.card_pos.mp right
  obtain ⟨mx,cx⟩ := Finset.mem_filter.mp hx
  obtain ⟨my,cy⟩ := Finset.mem_filter.mp hy
  obtain ⟨mz,cz⟩ := Finset.mem_filter.mp hz
  exact ⟨x,y,z,ne,cx,cy,cz,(lu x mx).trans (lv z mz).symm,(lu y my).trans (lv z mz).symm⟩

theorem restore (ok : ¬collision choose batch) {S T : Finset ι}
    (eq : memory (width choose) batch S = memory (width choose) batch T) :
    memory (countWork choose) batch S = memory (countWork choose) batch T := by
  funext p
  let U := S.filter fun x => signature batch x = p
  let V := T.filter fun x => signature batch x = p
  have lu : ∀ i ∈ U, signature batch i = p := fun _ h => (Finset.mem_filter.mp h).2
  have lv : ∀ i ∈ V, signature batch i = p := fun _ h => (Finset.mem_filter.mp h).2
  have a : ¬(2 ≤ tally choose U .share ∧ 1 ≤ tally choose V .fresh) :=
    fun h => ok (triple choose batch p U V lu lv h.1 h.2)
  have b : ¬(2 ≤ tally choose V .share ∧ 1 ≤ tally choose U .fresh) :=
    fun h => ok (triple choose batch p V U lv lu h.1 h.2)
  have same : score (width choose) U = score (width choose) V := congrFun eq p
  change score (countWork choose) U = score (countWork choose) V
  rw [(totals choose U).2,(totals choose V).2,same]
  rw [(totals choose U).1,(totals choose V).1] at same
  congr 1
  omega

theorem obstruction (bad : collision choose batch) :
    ∃ S T, memory (width choose) batch S = memory (width choose) batch T ∧
      memory (countWork choose) batch S ≠ memory (countWork choose) batch T := by
  obtain ⟨x,y,z,ne,cx,cy,cz,xz,yz⟩ := bad
  refine ⟨{x,y},{z},?_,?_⟩
  · funext p
    by_cases h : signature batch z = p
    · simp [memory,Finset.filter_insert,Finset.filter_singleton,xz,yz,h,score,Finset.sum_pair ne]
      simp [width,cx,cy,cz,LiveMotiveHandoff.choices]
    simp [memory,Finset.filter_insert,Finset.filter_singleton,xz,yz,h,score]
  · intro eq
    have e := congrFun eq (signature batch z)
    simp [memory,Finset.filter_insert,Finset.filter_singleton,xz,yz,score,Finset.sum_pair ne] at e
    have wrong := congrArg Prod.snd e
    simp [countWork,work,LiveMotiveHandoff.calls,ProgrammedDemand.fresh,
      PolarizedNeedMachine.Settlement.FunctionChoice.priceAt,cx,cy,cz] at wrong

/-- The mask is static: whether an import class contains a possible
Fresh name, not whether that name is in the current ledger. -/
def restoreCell (canRenew : Bool) (a : ℕ) :=
  (a,if canRenew then a + 2*(a/4) else a)

def canRenew (p : Set A) :=
  ∃ x, signature batch x = p ∧ choose x = .fresh

theorem decoded (safe : ¬collision choose batch) (S : Finset ι) (p : Set A) :
    restoreCell (decide (canRenew choose batch p)) (memory (width choose) batch S p) =
      memory (countWork choose) batch S p := by
  let U := S.filter fun x => signature batch x = p
  have lu : ∀ i ∈ U, signature batch i = p := fun _ h => (Finset.mem_filter.mp h).2
  change restoreCell _ (score (width choose) U) = score (countWork choose) U
  rw [(totals choose U).2,(totals choose U).1,restoreCell,Prod.mk.injEq]
  refine ⟨rfl,?_⟩
  split
  · rename_i possible
    obtain ⟨z,here,mode⟩ := of_decide_eq_true possible
    have low : ¬ 2 ≤ tally choose U .share := by
      intro two
      apply safe
      apply triple choose batch p U {z} lu _ two
      · exact Finset.card_pos.mpr ⟨z,Finset.mem_filter.mpr ⟨Finset.mem_singleton_self _,mode⟩⟩
      simpa using here
    omega
  rename_i absent
  have none : tally choose U .fresh = 0 := by
    unfold tally
    rw [Finset.card_eq_zero,Finset.filter_eq_empty_iff]
    exact fun x hx chose => absent (decide_eq_true ⟨x,lu x hx,chose⟩)
  omega

theorem transfer_iff :
    (∃ change : (Set A → ℕ) → Set A → ℕ × ℕ,
      ∀ S, change (memory (width choose) batch S) = memory (countWork choose) batch S) ↔
      ¬ collision choose batch := by
  constructor
  · rintro ⟨f,law⟩ bad
    obtain ⟨S,T,eq,ne⟩ := obstruction choose batch bad
    exact ne (by rw [← law,← law,eq])
  exact fun safe => ⟨fun m p => restoreCell (decide (canRenew choose batch p)) (m p),
    fun S => funext (decoded choose batch safe S)⟩

open Mettapedia.TypeTheory.Calculi
open CumulativePiSigmaId
open ScopedMotiveReview (good bad revised)
open ReviewImplementation (World authority)
open LiveMotiveMerge (compareAt)

universe u

/-- Applied to the two actual experiments, after every allowed
sequence of imports. A later distinction in material evidence
cannot in general be recomputed from previously indistinguishable
answers, even given every possible import test. -/
theorem restoration_iff [DecidableEq ι] (h : MaterialMotiveReview.Host.{u})
    (e : ZFSetTypeExpressionInterpretation.Environment.{u} 6)
    (ok : ZFSetOpenMotiveReplay.valid h.heads h.constants e)
    (different : h.Separates) (old : World) :
    (∀ S T, (∀ l, compareAt choose h e good bad old revised (after batch l S) (after batch l T)) →
      ∀ l, compareAt choose h e good bad old authority (after batch l S) (after batch l T)) ↔
    ¬ collision choose batch := by
  simp only [LiveMotiveMerge.after_revocation choose batch h e ok good bad old,
    LiveMotiveMerge.before_revocation choose batch h e ok old different]
  constructor
  · intro reuse bad
    obtain ⟨S,T,eq,ne⟩ := obstruction choose batch bad
    exact ne (reuse S T eq)
  exact fun safe _ _ => restore choose batch safe

open LiveMotiveMerge.Controls in
theorem hidden_import : collision mode whole :=
  ⟨0,1,2,by decide,rfl,rfl,rfl,by ext; simp [signature,whole],by ext; simp [signature,whole]⟩

open LiveMotiveMerge.Controls in
theorem single_name :
    ¬collision mode (fun _ : Unit => ({0} : Finset (Fin 3))) := by
  rintro ⟨x,y,z,ne,cx,cy,cz,xz,yz⟩
  have x0 := Set.ext_iff.mp xz ()
  have y0 := Set.ext_iff.mp yz ()
  simp [signature] at x0 y0
  unfold mode at cx cy cz
  split at cx <;> try contradiction
  split at cy <;> try contradiction
  split at cz <;> try contradiction
  omega

/-- Bounds for the number of Fresh rows, given the inventory and
the aggregate count a. They are defined for malformed counts too;
the image test below also checks parity. -/
def lower (shares a : ℕ) := (a + 3 - 2*shares) / 4
def upper (fresh a : ℕ) := min fresh (a / 4)

theorem attainable (U : Finset ι) (s r : ℕ) :
    (∃ S ⊆ U, tally choose S .share = s ∧ tally choose S .fresh = r) ↔
      s ≤ tally choose U .share ∧ r ≤ tally choose U .fresh := by
  constructor
  · rintro ⟨S,sub,rfl,rfl⟩
    exact ⟨Finset.card_le_card (by intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨sub hj.1,hj.2⟩),
      Finset.card_le_card (by intro j hj; simp only [Finset.mem_filter] at hj ⊢; exact ⟨sub hj.1,hj.2⟩)⟩
  rintro ⟨a,b⟩
  obtain ⟨X,hx,sx⟩ := Finset.exists_subset_card_eq a
  obtain ⟨Y,hy,ry⟩ := Finset.exists_subset_card_eq b
  have x (i) (hi : i ∈ X) := Finset.mem_filter.mp (hx hi)
  have y (i) (hi : i ∈ Y) := Finset.mem_filter.mp (hy hi)
  refine ⟨X ∪ Y,Finset.union_subset (fun j hj => (x j hj).1) (fun j hj => (y j hj).1),?_,?_⟩
  · have eq : (X ∪ Y).filter (fun j => choose j = .share) = X := by
      ext j
      simp only [Finset.mem_filter,Finset.mem_union]
      grind
    rwa [tally,eq]
  have eq : (X ∪ Y).filter (fun j => choose j = .fresh) = Y := by
    ext j
    simp only [Finset.mem_filter,Finset.mem_union]
    grind
  rwa [tally,eq]

/-- Every integer between these bounds is achieved by an actual
subledger. The second component is the physical review count. -/
theorem interval (U : Finset ι) (a r : ℕ) :
    (∃ S ⊆ U, score (countWork choose) S = (a,a+2*r)) ↔
      a % 2 = 0 ∧ lower (tally choose U .share) a ≤ r ∧
        r ≤ upper (tally choose U .fresh) a := by
  unfold lower upper
  constructor
  · rintro ⟨S,sub,eq⟩
    have cap := (attainable choose U _ _).mp ⟨S,sub,rfl,rfl⟩
    rw [(totals choose S).2,(totals choose S).1,Prod.mk.injEq] at eq
    omega
  intro valid
  have cap : (a-4*r)/2 ≤ tally choose U .share ∧ r ≤ tally choose U .fresh := by omega
  obtain ⟨S,sub,left,right⟩ := (attainable choose U _ _).mpr cap
  refine ⟨S,sub,?_⟩
  rw [(totals choose S).2,(totals choose S).1,left,right,Prod.mk.injEq]
  omega

def recoverCell (shares fresh a : ℕ) : Option (ℕ × ℕ) :=
  if a % 2 = 0 ∧ lower shares a = upper fresh a then
    some (a,a+2*lower shares a)
  else none

theorem recovered_iff (U : Finset ι) (a : ℕ) (z : ℕ × ℕ) :
    recoverCell (tally choose U .share) (tally choose U .fresh) a = some z ↔
      (∃ S ⊆ U, score (width choose) S = a) ∧
        ∀ T ⊆ U, score (width choose) T = a → score (countWork choose) T = z := by
  let l := lower (tally choose U .share) a
  let u := upper (tally choose U .fresh) a
  have candidate (S : Finset ι) (sub : S ⊆ U) (same : score (width choose) S = a) :
      ∃ r, score (countWork choose) S = (a,a+2*r) ∧ a%2 = 0 ∧ l ≤ r ∧ r ≤ u := by
    have eq : score (countWork choose) S = (a,a+2*tally choose S .fresh) := by
      have t := (totals choose S).1
      rw [(totals choose S).2,Prod.mk.injEq]
      omega
    exact ⟨_,eq,(interval choose U a _).mp ⟨S,sub,eq⟩⟩
  unfold recoverCell
  constructor
  · intro found
    split at found
    · rename_i ok
      obtain rfl := Option.some.inj found
      have eq : l = u := ok.2
      obtain ⟨S,sub,pair⟩ := (interval choose U a l).mpr ⟨ok.1,le_rfl,eq.le⟩
      rw [(totals choose S).2,Prod.mk.injEq] at pair
      refine ⟨⟨S,sub,pair.1⟩,fun T st total => ?_⟩
      obtain ⟨r,h,_,lo,hi⟩ := candidate T st total
      rw [h,show r = l by omega]
    contradiction
  rintro ⟨⟨S,sub,eq⟩,all⟩
  obtain ⟨r,_,even,lo,hi⟩ := candidate S sub eq
  have forced (k) (low : l ≤ k) (high : k ≤ u) : (a,a+2*k) = z := by
    obtain ⟨T,st,pair⟩ := (interval choose U a k).mpr ⟨even,low,high⟩
    have count := (Prod.mk.inj ((totals choose T).2.symm.trans pair)).1
    exact pair.symm.trans (all T st count)
  have left := forced l le_rfl (lo.trans hi)
  have right := forced u (lo.trans hi) le_rfl
  have eq := (Prod.mk.inj (left.trans right.symm)).2
  rw [ite_eq_left (show a%2 = 0 ∧ l = u from ⟨even,by omega⟩)]
  exact congrArg some left

theorem ambiguity : recoverCell 2 1 4 = none := by decide
theorem saturated : recoverCell 2 1 8 = some (8,10) := by decide
theorem malformed : recoverCell 2 1 7 = none := by decide

/-- A missing exact answer can mean either an inconsistent count
or more than one possible history. Separate the two cases. -/
inductive Diagnosis where
  | impossible
  | unique (renewals : ℕ)
  | ambiguous (least greatest : ℕ)
  deriving Repr, DecidableEq

def diagnose (shares fresh a : ℕ) :=
  let lo := lower shares a
  let hi := upper fresh a
  if a % 2 ≠ 0 ∨ hi < lo then Diagnosis.impossible
  else if lo = hi then .unique lo
  else .ambiguous lo hi

def Diagnosis.admits (r : ℕ) : Diagnosis → Prop
  | .impossible => False
  | .unique x => r = x
  | .ambiguous lo hi => lo ≤ r ∧ r ≤ hi

theorem diagnoses (U : Finset ι) (a r : ℕ) :
    (diagnose (tally choose U .share) (tally choose U .fresh) a).admits r ↔
      ∃ S ⊆ U, score (countWork choose) S = (a,a+2*r) := by
  rw [interval]
  dsimp only [diagnose]
  split
  · rename_i err
    rw [Diagnosis.admits,false_iff]
    rintro ⟨even,h,k⟩
    exact err.elim (fun odd => odd even) (fun lt => (not_lt_of_ge (h.trans k)) lt)
  split <;> rw [Diagnosis.admits] <;> omega

theorem impossible_iff (U : Finset ι) (a : ℕ) :
    diagnose (tally choose U .share) (tally choose U .fresh) a = .impossible ↔
      ¬∃ S ⊆ U, score (width choose) S = a := by
  let s := tally choose U .share
  let r := tally choose U .fresh
  change diagnose s r a = _ ↔ _
  dsimp only [diagnose]
  constructor
  · rintro bad ⟨S,sub,eq⟩
    have cap := (attainable choose U _ _).mp ⟨S,sub,rfl,rfl⟩
    rw [(totals choose S).1] at eq
    unfold lower upper s r at bad
    split at bad
    · omega
    split at bad <;> contradiction
  intro no
  split
  · rfl
  rename_i h
  obtain ⟨S,sub,eq⟩ := (interval choose U a (lower s a)).mpr
    ⟨by omega,le_rfl,show lower s a ≤ upper r a by omega⟩
  rw [(totals choose S).2,Prod.mk.injEq] at eq
  exact (no ⟨S,sub,eq.1⟩).elim

theorem different_failures :
    diagnose 2 1 4 = .ambiguous 0 1 ∧ diagnose 2 1 7 = .impossible ∧
    diagnose 2 1 8 = .unique 1 := by decide

end Mettapedia.Languages.MeTTa.PrimeComparisons.LiveMotiveRestoration
