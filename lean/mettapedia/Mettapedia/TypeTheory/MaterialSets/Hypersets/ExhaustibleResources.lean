module

public import Mettapedia.Coalgebra.ExhaustibleStream
public import Mettapedia.TypeTheory.MaterialSets.Hypersets.Streams

/-!
# Two decorations of a resource

The success graph stops at the first failure; the answer graph keeps
asking. For persistent failure they present exactly the same observations,
but only the first representation detects termination by well-foundedness.
Without persistence the equality question depends on which other resources
are admitted for comparison.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.MaterialSets.Hypersets.ExhaustibleResources

open HSet Mettapedia.Coalgebra.StreamFinality Mettapedia.Coalgebra.ExhaustibleStream

universe u

def tower : ℕ → HSet.{u}
  | 0 => ∅
  | i + 1 => {tower i}

noncomputable def chain (n : ℕ∞) : HSet.{u} :=
  if n = ⊤ then quineAtom else tower n.toNat

@[simp] theorem chain_nat (i : ℕ) : chain.{u} i = tower i := by
  simp [chain]

@[simp] theorem chain_top : chain.{u} ⊤ = quineAtom := by simp [chain]

theorem member {y : HSet.{u}} (n : ℕ∞) :
    y ∈ chain n ↔ test n 0 = true ∧ chain (n-1) = y := by
  induction n using ENat.recTopCoe with
  | top => rw [ENat.top_sub_one,chain_top,mem_quineAtom,test_top,eq_comm]; simp
  | coe i =>
    change _ ↔ _ ∧ chain ((i : ℕ∞) - (↑(1:ℕ) : ℕ∞)) = y
    rw [← ENat.natCast_sub,chain_nat,chain_nat,test_nat]
    cases i with
    | zero => simp [tower,HSet.notMem_empty]
    | succ i => simp [tower,HSet.mem_singleton,eq_comm]

theorem well_founded (n : ℕ∞) : (chain.{u} n).WF ↔ n ≠ ⊤ := by
  induction n using ENat.recTopCoe with
  | top => simp [not_wf_quineAtom]
  | coe i =>
    rw [chain_nat]
    refine iff_of_true ?_ (ENat.natCast_ne_top _)
    induction i with
    | zero => exact wf_empty
    | succ i ih => exact ih.singleton

theorem tower_injective : Function.Injective tower.{u} := by
  intro i j
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => exact fun _ => rfl
    | succ j =>
      intro e
      exact False.elim (notMem_empty (tower.{u} j) ((show tower j ∈ tower 0 by rw [e]; exact mem_singleton_self _)))
  | succ i ih =>
    cases j with
    | zero =>
      intro e
      exact False.elim (notMem_empty (tower.{u} i) ((show tower i ∈ tower 0 by rw [← e]; exact mem_singleton_self _)))
    | succ j => exact fun e => congrArg Nat.succ (ih (HSet.singleton_inj.mp e))

theorem chain_injective : Function.Injective chain.{u} := by
  intro i j e
  have h : i ≠ ⊤ ↔ j ≠ ⊤ := by rw [← well_founded.{u},e,well_founded]
  induction i using ENat.recTopCoe <;> induction j using ENat.recTopCoe
  · rfl
  · simp at h
  · simp at h
  · exact congrArg Nat.cast (tower_injective (by simpa only [chain_nat] using e))

variable (M : Coalgebra.{0,u} Bool)

def success (s t : M.Carrier) : Prop := M.observe s = true ∧ M.next s = t

noncomputable def stopped : M.Carrier → HSet.{u} := decorate (success M)

theorem mem_stopped (s : M.Carrier) {y : HSet.{u}} :
    y ∈ stopped M s ↔ M.observe s = true ∧ stopped M (M.next s) = y := by
  simp [stopped,mem_decorate,success]

theorem unfold_chain (law : persistent M) (s : M.Carrier) :
    stopped M s = chain (count M law s) := by
  suffices d : IsDecoration (success M) (fun s => chain (count M law s)) from
    congrFun d.eq_decorate.symm s
  intro t y
  have step : count M law t - 1 = count M law (M.next t) :=
    (interpret M law).next_preserved t
  rw [member,step,exposes]
  change M.observe t = true ∧ _ ↔ _
  simp [success]

def bit : Bool → HSet.{0}
  | false => ∅
  | true => {∅}

theorem bit_injective : Function.Injective bit := by
  intro i j
  cases i <;> cases j <;> simp [bit,HSet.empty_ne_singleton_empty,HSet.empty_ne_singleton_empty.symm]

noncomputable def answers (s : M.Carrier) : HSet.{0} := streamOf bit (unfold M s)

theorem answers_eq {N : Coalgebra.{0,u} Bool} (s : M.Carrier) (t : N.Carrier) :
    answers M s = answers N t ↔ unfold M s = unfold N t :=
  (streamOf_injective bit_injective).eq_iff

theorem not_wf_answers (s : M.Carrier) : ¬ (answers M s).WF := by
  apply not_wf_decorateLabelled_of_serial
  exact fun n => ⟨unfold M s n.down, ⟨n.down + 1⟩, rfl, rfl⟩

theorem same_tests {N : Coalgebra.{0,u} Bool} (m : persistent M) (n : persistent N)
    (s : M.Carrier) (t : N.Carrier) :
    stopped M s = stopped N t ↔ answers M s = answers N t := by
  rw [unfold_chain M m,unfold_chain N n,chain_injective.eq_iff,answers_eq]
  constructor
  · intro e
    ext k
    rw [← exposes M m,e,exposes]
  · intro e
    exact test_ext fun k => by rw [exposes,e,exposes]

theorem stopped_empty (s : M.Carrier) : stopped M s = ∅ ↔ M.observe s = false := by
  rw [HSet.eq_empty_iff]
  constructor
  · intro h
    exact Bool.eq_false_iff.mpr fun ok => h _ ((mem_stopped M s).mpr ⟨ok,rfl⟩)
  · intro h y hy
    exact Bool.false_ne_true (h.symm.trans ((mem_stopped M s).mp hy).1)

/-- In a closed comparison class we need only one common failure behaviour.
It can include later success. -/
theorem faithful_iff :
    (∀ s t, stopped M s = stopped M t → answers M s = answers M t) ↔
    (∀ s t, M.observe s = false → M.observe t = false → unfold M s = unfold M t) := by
  constructor
  · intro h s t hs ht
    exact (answers_eq M s t).mp
      (h s t (((stopped_empty M s).mpr hs).trans ((stopped_empty M t).mpr ht).symm))
  intro share s t e
  apply (answers_eq M s t).mpr
  funext k
  induction k generalizing s t with
  | zero =>
    have h := (stopped_empty M s).symm.trans (by rw [e,stopped_empty])
    change M.observe s = M.observe t
    cases hs : M.observe s <;> cases ht : M.observe t <;> simp [hs,ht] at h ⊢
  | succ k ih =>
    cases hs : M.observe s with
    | false =>
      have ht := (stopped_empty M t).mp (e.symm.trans ((stopped_empty M s).mpr hs))
      exact congrFun (share s t hs ht) (k+1)
    | true =>
      have mem : stopped M (M.next s) ∈ stopped M t :=
        e ▸ (mem_stopped M s).mpr ⟨hs,rfl⟩
      exact ih _ _ ((mem_stopped M t).mp mem).2.symm

private theorem empty_stock : stock.observe 0 = false := by
  change test (↑(0:ℕ)) 0 = false
  simp

/-- Admitting a permanently empty resource for comparison strengthens the
requirement to persistence. -/
theorem persistent_iff :
    persistent M ↔ ∀ s, stopped M s = ∅ → answers M s = answers stock 0 := by
  constructor
  · intro law s h
    have e : unfold M s = unfold stock 0 :=
      funext fun n => (after_empty M law ((stopped_empty M s).mp h) n).trans
        (after_empty stock stock_persistent (s := 0) empty_stock n).symm
    exact congrArg (streamOf bit) e
  intro h s e
  have v := streamOf_injective bit_injective (h s ((stopped_empty M s).mpr e))
  exact (congrFun v 1).trans
    (after_empty stock stock_persistent (s := 0) empty_stock 1)

namespace Examples

open Mettapedia.Coalgebra.ExhaustibleStream.Controls

theorem internal :
    (∀ s t, stopped switch s = stopped switch t → answers switch s = answers switch t) ∧
      ¬persistent switch := by
  refine ⟨(faithful_iff switch).mpr ?_, fun h => refills ((final_iff switch).mpr h)⟩
  intro s t hs ht
  exact congrArg (unfold switch) (hs.trans ht.symm)

theorem external :
    stopped switch false = stopped stock 0 ∧ answers switch false ≠ answers stock 0 := by
  refine ⟨((stopped_empty switch _).mpr rfl).trans ((stopped_empty stock _).mpr empty_stock).symm, ?_⟩
  intro eq
  exact (Ne.symm Bool.false_ne_true) ((congrFun ((answers_eq switch _ _).mp eq) 1).trans
    (after_empty stock stock_persistent empty_stock 1))

theorem distinct_finite (n : ℕ) : stopped stock n ≠ answers stock n := by
  have d : count stock stock_persistent n = n :=
    test_ext fun k => (exposes _ _ _ k).trans (stock_unfold _ _)
  rw [unfold_chain stock stock_persistent,d]
  intro eq
  exact not_wf_answers stock n (eq ▸ (well_founded.{0} n).mpr (ENat.natCast_ne_top _))

end Examples

end Mettapedia.TypeTheory.MaterialSets.Hypersets.ExhaustibleResources
