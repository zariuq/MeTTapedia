module

public import Mettapedia.GSLT.Dynamics.DeletionReadouts

/-!
# When do single withdrawals predict every later aggregate?

A label may carry any number of contributions. A withdrawal removes all
rows of that label. Both the label domain and the set of permitted
withdrawals may be infinite; the input and each actual edit list are
finite. The result specializes to counts and extends to bag-valued
observations with repeated occurrences.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.WithdrawalAggregates

open Mettapedia.GSLT.Core (PolicyFamily)

variable {R I M : Type*} [DecidableEq I] [AddCommMonoid M]
  (tag : R → I) (pay : R → M) (allowed : Set I)

def total (rows : List R) : M := (rows.map pay).sum

def erase (i : I) (rows : List R) : List R := rows.filter fun x => tag x != i

def part (i : I) (rows : List R) : M := total pay (rows.filter fun x => tag x == i)

theorem split (i : I) (rows : List R) :
    total pay (erase tag i rows) + part tag pay i rows = total pay rows := by
  induction rows with
  | nil => simp [erase,part,total]
  | cons x xs ih =>
    by_cases e : tag x = i
    · simp [part,total,erase,e] at ih ⊢
      rw [add_left_comm, ih]
    simp [part,total,erase,e] at ih ⊢
    rw [add_assoc,ih]

theorem part_erase (j i : I) (rows : List R) :
    part tag pay j (erase tag i rows) =
      if j = i then 0 else part tag pay j rows := by
  unfold part erase
  by_cases e : j = i
  · subst j
    rw [ite_eq_left rfl, List.filter_filter, List.filter_eq_nil_iff.mpr]
    · rfl
    intro x _
    by_cases h : tag x = i <;> simp [h]
  rw [ite_eq_right e, List.filter_filter]
  congr 1
  apply List.filter_congr
  intro x _
  by_cases h : tag x = j <;> simp [h,e]

def run : DeletionReadouts.Delete allowed → List R → List R
  | [], rows => rows
  | i :: rest, rows => run rest (erase tag i.val rows)

/-- A consumer can observe the aggregate after any finite authorized sequence,
    including no change. -/
def clients : PolicyFamily (List R) where
  Policy := DeletionReadouts.Delete allowed
  Result _ := M
  decide edits rows := total pay (run tag allowed edits rows)

def snapshot (rows : List R) : M × (allowed → M) :=
  (total pay rows,fun i => total pay (erase tag i.val rows))

def account (rows : List R) : M × (allowed → M) :=
  (total pay rows,fun i => part tag pay i.val rows)

section Cancel

variable [IsCancelAdd M] {x y : List R}

theorem snapshot_iff :
    snapshot tag pay allowed x = snapshot tag pay allowed y ↔
      account tag pay allowed x = account tag pay allowed y := by
  simp only [snapshot, account, Prod.mk.injEq, funext_iff]
  constructor
  · rintro ⟨eq,edits⟩
    refine ⟨eq,fun i => add_left_cancel (a := total pay (erase tag i.val x)) ?_⟩
    rw [split,eq,edits,split]
  rintro ⟨eq,parts⟩
  refine ⟨eq,fun i => add_right_cancel (b := part tag pay i.val x) ?_⟩
  rw [split,eq,parts,split]

theorem account_erase (i : allowed) (same : account tag pay allowed x = account tag pay allowed y) :
    account tag pay allowed (erase tag i.val x) = account tag pay allowed (erase tag i.val y) := by
  refine Prod.ext (congrFun (congrArg Prod.snd ((snapshot_iff tag pay allowed).mpr same)) i) ?_
  have eq := congrArg Prod.snd same
  change (fun j : allowed => part tag pay j.val x) = (fun j => part tag pay j.val y) at eq
  funext j
  simp only [account, part_erase,congrFun eq j]

/-- Executions of arbitrary length give *exactly* the information
    provided by all the permitted single edits and the current value. -/
theorem equivalent_iff :
    (clients tag pay allowed).PolicyEquivalent x y ↔
      snapshot tag pay allowed x = snapshot tag pay allowed y := by
  constructor
  · intro same
    exact Prod.ext (same []) (funext fun i => same [i])
  rw [snapshot_iff]
  intro eq edits
  change total pay (run tag allowed edits x) = total pay (run tag allowed edits y)
  change DeletionReadouts.Delete allowed at edits
  induction edits generalizing x y with
  | nil => exact congrArg Prod.fst eq
  | cons i rest ih => exact ih (account_erase tag pay allowed i eq)

end Cancel

theorem run_filter (edits : DeletionReadouts.Delete allowed) (rows : List R) :
    run tag allowed edits rows =
      rows.filter fun x => decide (tag x ∉ edits.map Subtype.val) := by
  induction edits generalizing rows with
  | nil => simp [run]
  | cons i rest ih =>
    rw [run, ih, erase, List.filter_filter]
    apply List.filter_congr
    intro x _
    rw [List.map_cons]
    apply Bool.eq_iff_iff.mpr
    simp [and_comm]

namespace Depth

abbrev Edits := DeletionReadouts.Delete (Set.univ : Set ℕ)

def batch (n : ℕ) (a c : M) : List (ℕ × M) :=
  (n,a) :: (List.range n).map (fun i => (i,c))

def answer (es : Edits) (rows : List (ℕ × M)) :=
  total Prod.snd (run Prod.fst Set.univ es rows)

def remaining (n : ℕ) (es : Edits) :=
  (List.range n).filter (fun i => decide (i ∉ es.map Subtype.val))

theorem formula (n : ℕ) (a c : M) (es : Edits) :
    answer es (batch n a c) =
      (if n ∈ es.map Subtype.val then 0 else a) + ((remaining n es).map fun _ => c).sum := by
  unfold answer batch
  rw [run_filter]
  unfold remaining
  generalize es.map Subtype.val = indices
  rw [List.filter_cons,List.filter_map]
  by_cases m : n ∈ indices <;> simp [m,total,Function.comp_def]

theorem still_one {n : ℕ} (es : Edits) (short : es.length < n) :
    remaining n es ≠ [] := by
  intro empty
  have sub : List.range n ⊆ es.map Subtype.val := by
    intro i hi
    have := List.filter_eq_nil_iff.mp empty i hi
    simpa using this
  have len := (List.nodup_range.subperm sub).length_le
  simp at len
  omega

theorem hidden {n : ℕ} {a b c : M} (masked : a + c = b + c)
    (es : Edits) (short : es.length < n) :
    answer es (batch n a c) = answer es (batch n b c) := by
  rw [formula,formula]
  by_cases gone : n ∈ es.map Subtype.val
  · rw [ite_eq_left gone,ite_eq_left gone]
  rw [ite_eq_right gone,ite_eq_right gone]
  obtain ⟨j,rest,eq⟩ := List.exists_cons_of_ne_nil (still_one es short)
  rw [eq,List.map_cons,List.sum_cons,← add_assoc,masked,add_assoc]

def sweep (n : ℕ) : Edits := (List.range n).map fun i => ⟨i,Set.mem_univ _⟩

theorem reveal (n : ℕ) (a c : M) : answer (sweep n) (batch n a c) = a := by
  have eq : (sweep n).map Subtype.val = List.range n := by
    simp [sweep,Function.comp_def]
  rw [formula,remaining,eq,List.filter_eq_nil_iff.mpr]
  · simp
  intro i hi
  simp [hi]

/-- Every failure of cancellation generates pairs that no bounded
    observation horizon can distinguish uniformly over all inputs. -/
theorem delay (n : ℕ) {a b c : M} (different : a ≠ b) (masked : a + c = b + c) :
    (∀ es : Edits, es.length < n → answer es (batch n a c) = answer es (batch n b c)) ∧
    ∃ es : Edits, es.length = n ∧ answer es (batch n a c) ≠ answer es (batch n b c) :=
  ⟨hidden masked, sweep n, by simp [sweep], by rwa [reveal,reveal]⟩

def sufficientDepth (M : Type*) [AddCommMonoid M] (n : ℕ) :=
  ∀ x y : List (ℕ × M), (∀ es : Edits, es.length ≤ n → answer es x = answer es y) →
    ∀ es : Edits, answer es x = answer es y

theorem one [IsCancelAdd M] : sufficientDepth M 1 := by
  intro x y same
  have eq : snapshot Prod.fst Prod.snd Set.univ x = snapshot Prod.fst Prod.snd Set.univ y :=
    Prod.ext (same [] (by decide)) (funext fun i => same [i] (by simp))
  exact (equivalent_iff Prod.fst Prod.snd Set.univ).mpr eq

/-- On arbitrarily large finite batches of arbitrary weights over ℕ
    labels, either one withdrawal suffices or there is no uniform
    finite horizon. A bounded store may of course have a finite horizon. -/
theorem finite_iff (M : Type*) [AddCommMonoid M] :
    (∃ n, sufficientDepth M n) ↔ IsCancelAdd M := by
  constructor
  · rintro ⟨n,ok⟩
    have right (a b c : M) (h : a + c = b + c) : a = b := by
      have all := ok (batch (n+1) a c) (batch (n+1) b c)
        (fun es le => hidden h es (Nat.lt_succ_of_le le)) (sweep (n+1))
      rwa [reveal,reveal] at all
    have : IsRightCancelAdd M := ⟨fun c _ _ h => right _ _ c h⟩
    have : IsLeftCancelAdd M := ⟨fun c a b h => right a b c (by rwa [add_comm a,add_comm b])⟩
    exact IsCancelAdd.mk
  intro cancel
  exact ⟨1,one⟩

theorem exact (M : Type*) [AddCommMonoid M] (n : ℕ) :
    sufficientDepth M n ↔ Subsingleton M ∨ (0 < n ∧ IsCancelAdd M) := by
  constructor
  · intro enough
    by_cases zero : n = 0
    · subst n
      have unique (a : M) : (0 : M) = a := by
        have eq := enough [(0,a)] [(1,a)] (fun es short => by
          have nil : es = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero short)
          subst es
          rfl) [⟨0,Set.mem_univ _⟩]
        change (0 : M) = a + 0 at eq
        rwa [add_zero] at eq
      exact .inl ⟨fun a b => (unique a).symm.trans (unique b)⟩
    exact .inr ⟨Nat.pos_of_ne_zero zero,(finite_iff M).mp ⟨n,enough⟩⟩
  rintro (small|⟨pos,cancel⟩) x y same
  · exact fun _ => Subsingleton.elim _ _
  exact one _ _ (fun es h => same es (h.trans pos))

end Depth

namespace Controls

theorem counts : Depth.sufficientDepth ℕ 1 := Depth.one

theorem bags (A : Type*) : Depth.sufficientDepth (Multiset A) 1 := Depth.one

/-- On the two weights 0 and ∞, addition records whether at least
    one contribution is present. For every proposed depth one more
    removal can matter. -/
theorem presence (n : ℕ) :
    ¬ Depth.sufficientDepth (WithTop ℕ) n := by
  intro enough
  obtain ⟨eq,es,_,diff⟩ := Depth.delay (n+1)
    (show (0 : WithTop ℕ) ≠ ⊤ by simp) (c := ⊤) (by simp)
  exact diff (enough _ _ (fun t h => eq t (Nat.lt_succ_of_le h)) es)

end Controls

end Mettapedia.GSLT.Dynamics.WithdrawalAggregates
