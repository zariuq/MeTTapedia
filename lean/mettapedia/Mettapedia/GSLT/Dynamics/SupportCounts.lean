module

public import Mettapedia.GSLT.Dynamics.SupportProfiles
public import Mettapedia.Order.FiniteIncidence

/-!
# Counting alternative proofs under withdrawal

Invert the incidence transform on a finite *menu of footprints*, not
on the powerset of the token universe. The menu may include unused
footprints and omit every subset which does not occur. No finiteness
of the source alphabet is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.SupportProfiles

open Mettapedia.Order.FiniteIncidence

variable {P D : Type} [DecidableEq P] (uses : D → Finset P)

def multiplicity (ds : List D) (s : Finset P) := (ds.map uses).count s

theorem supports_cons (d : D) (ds : List D) :
    supports uses (d :: ds) = insert (uses d) (supports uses ds) := by
  simp [supports]

theorem recount (menu : Finset (Finset P)) (live : Finset P → Bool)
    (ds : List D) (includes : supports uses ds ⊆ menu) :
    ((ds.filter (fun d => live (uses d))).length : ℤ) =
      ∑ t : menu, if live t.val then (multiplicity uses ds t.val : ℤ) else 0 := by
  induction ds with
  | nil => simp [multiplicity]
  | cons d ds ih =>
    rw [supports_cons, Finset.insert_subset_iff] at includes
    let a : menu := ⟨uses d,includes.1⟩
    have split (t : menu) :
        (if live t.val then (multiplicity uses (d :: ds) t.val : ℤ) else 0) =
        (if live t.val then (multiplicity uses ds t.val : ℤ) else 0) +
        (if t = a then (if live (uses d) then 1 else 0) else 0) := by
      by_cases h : t = a
      · subst t
        cases e : live (uses d) <;> simp [multiplicity, a]
      · have diff : uses d ≠ t.val := fun e => h (Subtype.ext e.symm)
        simp [multiplicity, h, List.count_cons_of_ne diff]
    simp_rw [split]
    rw [Finset.sum_add_distrib, ← ih includes.2]
    cases e : live (uses d) <;> simp [e]

def probe (all : Finset P) (ds : List D) (menu : Finset (Finset P)) (s : menu) : ℤ :=
  (retain uses (all \ s.val) ds).length

theorem cumulative (all : Finset P) (ds : List D) (menu : Finset (Finset P))
    (covers : ∀ t ∈ menu, t ⊆ all) (includes : supports uses ds ⊆ menu) :
    probe uses all ds menu = lowerSum (fun s : menu => (multiplicity uses ds s.val : ℤ)) := by
  funext s
  rw [probe, retain, recount uses menu (fun t => decide (Disjoint t (all \ s.val))) ds includes,
    lowerSum, lowerSet, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro t _
  have ok : Disjoint t.val (all \ s.val) ↔ t ≤ s := by
    constructor
    · intro h p hp
      by_contra miss
      exact Finset.disjoint_left.mp h hp (Finset.mem_sdiff.mpr ⟨covers _ t.property hp, miss⟩)
    · intro h
      exact Finset.disjoint_left.mpr fun _ hp e => (Finset.mem_sdiff.mp e).2 (h hp)
  simp only [decide_eq_true_eq, ok]

theorem reconstruct (all : Finset P) (ds : List D) (menu : Finset (Finset P))
    (covers : ∀ t ∈ menu, t ⊆ all) (includes : supports uses ds ⊆ menu) (s : menu) :
    inverse (probe uses all ds menu) s = (multiplicity uses ds s.val : ℤ) := by
  rw [cumulative uses all ds menu covers includes, inverse_lowerSum]

theorem counts_exact (ds es : List D) :
    (∀ r, (retain uses r ds).length = (retain uses r es).length) ↔
      multiplicity uses ds = multiplicity uses es := by
  let menu := supports uses ds ∪ supports uses es
  have left : supports uses ds ⊆ menu := Finset.subset_union_left
  have right : supports uses es ⊆ menu := Finset.subset_union_right
  constructor
  · intro test
    funext s
    let larger := insert s menu
    let all := larger.biUnion id
    have covers : ∀ t ∈ larger, t ⊆ all :=
      fun t h _ hp => Finset.mem_biUnion.mpr ⟨t,h,hp⟩
    have eq : probe uses all ds larger = probe uses all es larger :=
      funext fun _ => congrArg Int.ofNat (test _)
    have h := congrFun (congrArg inverse eq) (⟨s, Finset.mem_insert_self _ _⟩ : ↥larger)
    rw [reconstruct uses all ds larger covers (left.trans (Finset.subset_insert _ _)),
        reconstruct uses all es larger covers (right.trans (Finset.subset_insert _ _))] at h
    exact Int.ofNat_injective h
  · intro hist r
    have eq := recount uses menu (fun s => decide (Disjoint s r)) ds left
    rw [hist, ← recount uses menu (fun s => decide (Disjoint s r)) es right] at eq
    exact Int.ofNat_injective eq

/-- Each observation in the diagnostic basis is a real deletion test. -/
theorem finite_test (menu : Finset (Finset P)) (ds es : List D)
    (left : supports uses ds ⊆ menu) (right : supports uses es ⊆ menu) :
    (∀ r, (retain uses r ds).length = (retain uses r es).length) ↔
      probe uses (menu.biUnion id) ds menu = probe uses (menu.biUnion id) es menu := by
  constructor
  · intro test
    exact funext fun _ => congrArg Int.ofNat (test _)
  · intro h r
    have covers : ∀ t ∈ menu, t ⊆ menu.biUnion id :=
      fun t h _ hp => Finset.mem_biUnion.mpr ⟨t,h,hp⟩
    rw [cumulative uses _ ds menu covers left, cumulative uses _ es menu covers right] at h
    have eq := lowerSum_injective h
    have test := recount uses menu (fun s => decide (Disjoint s r)) ds left
    have each (s : menu) : (multiplicity uses ds s.val : ℤ) =
        (multiplicity uses es s.val : ℤ) := congrFun eq s
    simp_rw [each] at test
    rw [← recount uses menu (fun s => decide (Disjoint s r)) es right] at test
    exact Int.ofNat_injective test

namespace Controls

theorem survives_not_how_many :
    (∀ r, 0 < (retain id r [({1} : Finset ℕ)]).length ↔
      0 < (retain id r [{1}, {1,2}]).length) ∧
    multiplicity id [({1} : Finset ℕ)] ≠ multiplicity id [{1},{1,2}] := by
  refine ⟨(boolean_exact ..).mpr (by decide), fun h => ?_⟩
  have wrong := congrFun h {1,2}
  exact Nat.zero_ne_one wrong

theorem counts_not_witnesses :
    (∀ r, (retain List.toFinset r [([1,2] : List ℕ)]).length =
      (retain List.toFinset r [[2,1,1]]).length) ∧
    retain List.toFinset ∅ [([1,2] : List ℕ)] ≠ retain List.toFinset ∅ [[2,1,1]] := by
  constructor
  · apply (counts_exact ..).mpr
    funext s
    have e : ([1,2] : List ℕ).toFinset = [2,1,1].toFinset := by decide
    simp only [multiplicity, List.map_cons, List.map_nil, e]
  · rw [unchanged, unchanged]
    decide

end Controls
end Mettapedia.GSLT.Dynamics.SupportProfiles
