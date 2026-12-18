module

public import Mettapedia.GSLT.Memo.Recursion
public import Mettapedia.GSLT.Dynamics.SupportProfiles

/-!
# Extracting positive explanations from adaptive programs

The input is a read-only program, not a supplied collection of proofs.
Each branch reads the same fixed stock. Keep both signs until repeated
questions have been checked for consistency. Forgetting the negative
tests afterwards computes the least monotone extension of acceptance.
It need not preserve which branch was taken, its trace or its return value.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Memo.PositiveReads

open Mettapedia.GSLT.Dynamics.SupportProfiles

variable {P A : Type*} (accept : A → Bool)

open Classical in
noncomputable def answers (w : Set P) (p : P) := decide (p ∈ w)

@[simp] theorem yes {w : Set P} {p : P} : answers w p = true ↔ p ∈ w := by simp [answers]
@[simp] theorem no {w : Set P} {p : P} : answers w p = false ↔ p ∉ w := by simp [answers]

def passes (c : Calls P Bool A) (w : Set P) := accept (c.run (answers w)) = true

variable [DecidableEq P]

/-- The state holds the yes and no replies seen so far. A conflicting
path contributes nothing, even when its leaf would accept. -/
def branches : Calls P Bool A → Finset P → Finset P → List (Finset P)
  | .pure a, pos, neg => if accept a && decide (Disjoint pos neg) then [pos] else []
  | .call k next, pos, neg =>
      branches (next false) pos (insert k neg) ++ branches (next true) (insert k pos) neg

def candidates (c : Calls P Bool A) := branches accept c ∅ ∅

theorem branches_iff (c : Calls P Bool A) (pos neg : Finset P) (w : Set P) :
    possible id (branches accept c pos neg) w ↔
      ∃ v ⊆ w, ↑pos ⊆ v ∧ (∀ k ∈ neg, k ∉ v) ∧ passes accept c v := by
  induction c generalizing pos neg with
  | pure a =>
    simp only [branches, Bool.and_eq_true, decide_eq_true_eq, passes, Calls.run]
    constructor
    · rintro ⟨s,m,le⟩
      split at m
      · rename_i h
        obtain rfl := List.mem_singleton.mp m
        exact ⟨_,le,Set.Subset.rfl,fun _ n p => Finset.disjoint_left.mp h.2 p n,h.1⟩
      · contradiction
    · rintro ⟨v,le,sub,avoid,ok⟩
      have dis : Disjoint pos neg := Finset.disjoint_left.mpr fun k hp hn => avoid k hn (sub hp)
      rw [ite_eq_left ⟨ok,dis⟩]
      exact ⟨pos,List.mem_singleton_self _,sub.trans le⟩
  | call k next ih =>
    have split : ∀ l r : List (Finset P),
        possible id (l ++ r) w ↔ possible id l w ∨ possible id r w := by
      intro l r
      simp only [possible, List.mem_append, or_and_right, exists_or]
    rw [branches,split,ih,ih]
    simp only [passes, Calls.run]
    constructor
    · rintro (⟨v,h,s,avoid,x⟩ | ⟨v,h,s,avoid,x⟩)
      · refine ⟨v,h,s,fun p n => avoid p (Finset.mem_insert_of_mem n),?_⟩
        rwa [no.mpr (avoid k (Finset.mem_insert_self ..))]
      · refine ⟨v,h,fun _ m => s (Finset.mem_insert_of_mem m),avoid,?_⟩
        rwa [yes.mpr (s (Finset.mem_insert_self ..))]
    · rintro ⟨v,h,s,avoid,x⟩
      cases e : answers v k
      · rw [e] at x
        refine .inl ⟨v,h,s,?_,x⟩
        intro p m
        rcases Finset.mem_insert.mp m with rfl | m
        · exact no.mp e
        · exact avoid p m
      · rw [e] at x
        refine .inr ⟨v,h,?_,avoid,x⟩
        intro p m
        rcases Finset.mem_insert.mp m with rfl | m
        · exact yes.mp e
        · exact s m

theorem closure (c : Calls P Bool A) (w : Set P) :
    possible id (candidates accept c) w ↔ ∃ v ⊆ w, passes accept c v := by
  simp [candidates, branches_iff]

/-- Equality of *answers*, not a replay of the reads. -/
theorem compile_iff (c : Calls P Bool A) :
    (∀ w, (∃ s ∈ basis id (candidates accept c), (s : Set P) ⊆ w) ↔ passes accept c w) ↔
      Monotone (passes accept c) := by
  simp_rw [← possible_iff, closure]
  constructor
  · exact fun h x y sub ok => (h y).mp ⟨x,sub,ok⟩
  · exact fun mono w => ⟨fun ⟨_,le,ok⟩ => mono le ok, fun ok => ⟨w,Set.Subset.rfl,ok⟩⟩

theorem replay (c : Calls P Bool A) {pos neg s : Finset P}
    (mem : s ∈ branches accept c pos neg) :
    pos ⊆ s ∧ Disjoint s neg ∧ passes accept c s := by
  induction c generalizing pos neg with
  | pure a =>
    simp only [branches, Bool.and_eq_true, decide_eq_true_eq] at mem
    split at mem
    · rename_i h
      obtain rfl := List.mem_singleton.mp mem
      exact ⟨Finset.Subset.rfl,h.2,h.1⟩
    · contradiction
  | call k next ih =>
    rw [branches,List.mem_append] at mem
    rw [passes, Calls.run]
    rcases mem with m | m
    · obtain ⟨sub,dis,h⟩ := ih false m
      have n : k ∉ s := fun hs => Finset.disjoint_left.mp dis hs (Finset.mem_insert_self ..)
      rw [no.mpr n]
      exact ⟨sub,dis.mono_right (Finset.subset_insert ..),h⟩
    · obtain ⟨sub,dis,h⟩ := ih true m
      rw [yes.mpr (sub (Finset.mem_insert_self ..))]
      exact ⟨(Finset.subset_insert ..).trans sub,dis,h⟩

/-- Ask for missing tokens instead of present ones. -/
def dual : Calls P Bool A → Calls P Bool A
  | .pure a => .pure a
  | .call k next => .call k fun b => dual (next (!b))

omit [DecidableEq P] in
theorem run_dual (c : Calls P Bool A) (w : Set P) :
    (dual c).run (answers w) = c.run (answers wᶜ) := by
  induction c with
  | pure => rfl
  | call k next ih =>
    have e : (!answers w k) = answers wᶜ k := by
      by_cases h : k ∈ w <;> simp [answers, h]
    rw [dual, Calls.run, e, ih, Calls.run]

omit [DecidableEq P] in
theorem rejected (c : Calls P Bool A) (w : Set P) :
    passes (fun a => !accept a) (dual c) w ↔ ¬ passes accept c wᶜ := by
  simp [passes, run_dual]

/-- Every entry is a constructive counterexample: the stock on the left
passes but its extension, the complement of the right, fails. -/
def conflicts (c : Calls P Bool A) :=
  ((candidates accept c).product (candidates (fun a => !accept a) (dual c))).filter
    fun pair => decide (Disjoint pair.1 pair.2)

theorem refutes (c : Calls P Bool A) {s t : Finset P} (h : (s,t) ∈ conflicts accept c) :
    (↑s : Set P) ⊆ (↑t : Set P)ᶜ ∧ passes accept c s ∧ ¬ passes accept c (↑t : Set P)ᶜ := by
  simp only [conflicts,List.mem_filter,decide_eq_true_eq] at h
  have inBoth := List.mem_product.mp h.1
  exact ⟨fun _ m => Finset.disjoint_left.mp h.2 m,
    (replay accept c inBoth.1).2.2,(rejected ..).mp (replay _ _ inBoth.2).2.2⟩

theorem check_exact (c : Calls P Bool A) :
    conflicts accept c = [] ↔ Monotone (passes accept c) := by
  constructor
  · intro empty x y sub ok
    by_contra bad
    obtain ⟨s,m,k⟩ := (closure accept c x).mpr ⟨x,Set.Subset.rfl,ok⟩
    have denied : passes (fun a => !accept a) (dual c) yᶜ :=
      (rejected ..).mpr (by simpa using bad)
    obtain ⟨t,n,l⟩ := (closure _ _ yᶜ).mpr ⟨yᶜ,Set.Subset.rfl,denied⟩
    have clash : (s,t) ∈ conflicts accept c := List.mem_filter.mpr
      ⟨List.mem_product.mpr ⟨m,n⟩,decide_eq_true (Finset.disjoint_left.mpr
        fun _ hs ht => l ht (sub (k hs)))⟩
    rw [empty] at clash
    contradiction
  · intro mono
    apply List.eq_nil_iff_forall_not_mem.mpr
    rintro ⟨s,t⟩ m
    obtain ⟨sub,ok,bad⟩ := refutes accept c m
    exact bad (mono sub ok)

/-- Only the yes replies of this run need to survive to guarantee
acceptance, on exactly the programs accepted by the checker. A changed
trace or changed witness may still make reusing the old result wrong. -/
theorem positive_recheck_iff (c : Calls P Bool A) :
    conflicts accept c = [] ↔
      ∀ before after : Set P, passes accept c before →
        (∀ k ∈ c.trace (answers before), k ∈ before → k ∈ after) →
        passes accept c after := by
  rw [check_exact]
  constructor
  · intro mono before after ok kept
    have same : c.run (answers (before ∩ after)) = c.run (answers before) := by
      apply c.run_congr
      intro k read
      by_cases was : k ∈ before
      · exact ((yes (w := before ∩ after) (p := k)).mpr ⟨was,kept k read was⟩).trans (yes.mpr was).symm
      · exact ((no (w := before ∩ after) (p := k)).mpr (fun h => was h.1)).trans (no.mpr was).symm
    apply mono (Set.inter_subset_right (s := before))
    rwa [passes,same]
  · exact fun safe x y sub ok => safe x y ok fun _ _ h => sub h

/-- A nonempty policy with alternative routes can be replaced by one
conjunction precisely when every two accepting stocks have an accepting
intersection. No finite global alphabet is required. -/
theorem one_footprint (c : Calls P Bool A) :
    (∃! s : Finset P, ∀ w : Set P, passes accept c w ↔ ↑s ⊆ w) ↔
      conflicts accept c = [] ∧ passes accept c Set.univ ∧
        ∀ x y, passes accept c x → passes accept c y → passes accept c (x ∩ y) := by
  constructor
  · rintro ⟨s,h,_⟩
    rw [check_exact]
    exact ⟨fun x y sub ok => (h y).mpr (((h x).mp ok).trans sub),
      (h _).mpr (Set.subset_univ _),fun x y a b =>
        (h _).mpr (Set.subset_inter ((h x).mp a) ((h y).mp b))⟩
  rintro ⟨clean,total,both⟩
  have mono := (check_exact accept c).mp clean
  have eq := (compile_iff accept c).mpr mono
  obtain ⟨s,hs,_⟩ := (eq _).mpr total
  have good := (eq s).mp ⟨s,hs,Set.Subset.rfl⟩
  have fits (w : Set P) : passes accept c w ↔ ↑s ⊆ w := by
    refine ⟨fun hw => ?_,fun le => mono le good⟩
    obtain ⟨t,ht,sub⟩ := (eq _).mpr (both s w good hw)
    have ts : t ⊆ s := fun _ h => (sub h).1
    have ok := (possible_iff id (candidates accept c) t).mpr ⟨t,ht,Set.Subset.rfl⟩
    have st := ((mem_basis_iff _ _ _).mp hs).2 t ts ok
    exact fun _ h => (sub (st h)).2
  exact ⟨s,fits,fun t ht => Finset.Subset.antisymm
    ((ht s).mp good) ((fits t).mp ((ht t).mpr Set.Subset.rfl))⟩

theorem compare_iff (c d : Calls P Bool A)
    (hc : conflicts accept c = []) (hd : conflicts accept d = []) :
    (∀ w, passes accept c w ↔ passes accept d w) ↔
      basis id (candidates accept c) = basis id (candidates accept d) := by
  have law (p : Calls P Bool A) (ok : conflicts accept p = []) (w : Set P) :
      possible id (candidates accept p) w ↔ passes accept p w :=
    (possible_iff ..).trans ((compile_iff accept p).mpr ((check_exact accept p).mp ok) w)
  constructor
  · intro test
    apply (boolean_exact id _ _).mp
    intro r
    rw [survives_iff,survives_iff,law c hc,law d hd,test]
  · intro eq w
    rw [← law c hc, ← law d hd, possible_iff, possible_iff, eq]

namespace Controls

/-- Prefer reader 0; reader 1 can do the same job. -/
def choose : Calls ℕ Bool (Option ℕ) :=
  .call 0 fun a => if a then .pure (some 0)
    else .call 1 fun b => .pure (if b then some 1 else none)

def usedBackup (r : Option ℕ) := r == some 1

theorem two_answers :
    conflicts Option.isSome choose = [] ∧
    basis id (candidates Option.isSome choose) = {{0},{1}} ∧
    conflicts usedBackup choose = [({1},∅)] := by decide

/-- Evaluating the same test twice cannot take opposite branches. -/
def incompatible : Calls ℕ Bool Bool :=
  .call 2 fun a => .call 2 fun b => .pure (a && !b)

theorem impossible : candidates id incompatible = [] ∧ conflicts id incompatible = [] := by
  decide

theorem refusal :
    passes usedBackup choose {1} ∧ ¬ passes usedBackup choose Set.univ := by
  simpa using (refutes usedBackup choose (s := {1}) (t := ∅)
    (by decide)).2

end Controls

end Mettapedia.GSLT.Memo.PositiveReads
