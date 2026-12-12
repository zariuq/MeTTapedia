module

public import Mettapedia.GSLT.Core.PrefixVerdicts
public import Mettapedia.Logic.StreamPrefix
public import Mathlib.Topology.MetricSpace.PiNat

/-! # Which infinite-word properties can a finite observation settle?

The basic open sets of streams over discrete letters are the cylinders
of finite observations. A good prefix certifies membership for all its
continuations. A bad prefix certifies nonmembership. Certainty on every
stream in both directions is clopenness. A finite alphabet makes the
space compact, giving one lookahead valid on every stream.

Alpern and Schneider, *Defining Liveness* (1985), characterize safety by
closed sets and liveness by dense sets in this topology. Bauer, Leucker
and Schallhart, *Runtime Verification for LTL and TLTL* (2011), develop
good and bad prefixes. Their monitorability criterion asks for some
decisive extension of each prefix. Requiring a decisive prefix on every
actual stream is stronger.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.PrefixTopology
open Set
variable {A : Type*}

export Mettapedia.Logic.StreamPrefix (Completes)
abbrev word (x : Nat → A) (n : Nat) := Mettapedia.Logic.StreamPrefix.wordAt x n

theorem completes_word (x y : Nat → A) (n : Nat) : Completes (word x n) y ↔ y ∈ PiNat.cylinder x n := by
  simp [Completes,word,Mettapedia.Logic.StreamPrefix.wordAt]

/-- Exact semantic verdict at the actual prefix, including the empty
prefix before reading the stream. These prefixes are always realizable. -/
noncomputable def answer (P : Set (Nat → A)) (x : Nat → A) (n : Nat) :=
  PrefixVerdicts.verdict Completes (fun y => y ∈ P) (word x n)

theorem yes_iff (P : Set (Nat → A)) (x : Nat → A) (n : Nat) :
    answer P x n = some .yes ↔ PiNat.cylinder x n ⊆ P := by
  have real : ∃ y, Completes (word x n) y := ⟨x,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _)⟩
  exact (PrefixVerdicts.verdict_yes_iff real).trans (forall_congr' fun y => imp_congr_left (completes_word x y n))

theorem no_iff (P : Set (Nat → A)) (x : Nat → A) (n : Nat) :
    answer P x n = some .no ↔ PiNat.cylinder x n ⊆ Pᶜ := by
  have real : ∃ y, Completes (word x n) y := ⟨x,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _)⟩
  exact (PrefixVerdicts.verdict_no_iff real).trans (forall_congr' fun y => imp_congr_left (completes_word x y n))

def Settled (P : Set (Nat → A)) (x : Nat → A) (n : Nat) :=
  answer P x n = some .yes ∨ answer P x n = some .no

theorem settled_iff (P : Set (Nat → A)) (x : Nat → A) (n : Nat) :
    Settled P x n ↔ ∀ y ∈ PiNat.cylinder x n, (y ∈ P ↔ x ∈ P) := by
  rw [Settled,yes_iff,no_iff]
  constructor
  · rintro (yes | no) y same
    · exact iff_of_true (yes same) (yes (PiNat.self_mem_cylinder _ _))
    · exact iff_of_false (no same) (no (PiNat.self_mem_cylinder _ _))
  · intro all
    by_cases hx : x ∈ P
    · exact .inl (fun y same => (all y same).mpr hx)
    · exact .inr (fun y same hy => hx ((all y same).mp hy))

variable [TopologicalSpace A] [DiscreteTopology A]

theorem open_iff_positive (P : Set (Nat → A)) :
    IsOpen P ↔ ∀ x ∈ P, ∃ n, answer P x n = some .yes := by
  rw [(PiNat.isTopologicalBasis_cylinders (fun _ => A)).isOpen_iff]
  constructor
  · intro opened x hx
    obtain ⟨_,⟨z,n,rfl⟩,inside,sub⟩ := opened x hx
    exact ⟨n,(yes_iff ..).mpr ((PiNat.mem_cylinder_iff_eq.mp inside).symm ▸ sub)⟩
  · intro witnesses x member
    obtain ⟨n,h⟩ := witnesses x member
    exact ⟨_,⟨x,n,rfl⟩,PiNat.self_mem_cylinder _ _,(yes_iff ..).mp h⟩

theorem closed_iff_negative (P : Set (Nat → A)) :
    IsClosed P ↔ ∀ x ∉ P, ∃ n, answer P x n = some .no := by
  rw [←isOpen_compl_iff,open_iff_positive]
  simp only [yes_iff,no_iff,mem_compl_iff]

theorem clopen_iff_settles (P : Set (Nat → A)) :
    IsClopen P ↔ ∀ x, ∃ n, Settled P x n := by
  constructor
  · rintro ⟨closed,opened⟩ x
    by_cases hx : x ∈ P
    · obtain ⟨n,h⟩ := (open_iff_positive P).mp opened x hx
      exact ⟨n,.inl h⟩
    · obtain ⟨n,h⟩ := (closed_iff_negative P).mp closed x hx
      exact ⟨n,.inr h⟩
  · intro total
    constructor
    · apply (closed_iff_negative P).mpr
      intro x hx
      obtain ⟨n,yes | no⟩ := total x
      · exact (hx ((yes_iff ..).mp yes (PiNat.self_mem_cylinder _ _))).elim
      · exact ⟨n,no⟩
    · apply (open_iff_positive P).mpr
      intro x hx
      obtain ⟨n,yes | no⟩ := total x
      · exact ⟨n,yes⟩
      · exact (((no_iff ..).mp no (PiNat.self_mem_cylinder _ _)) hx).elim

/-- Compactness yields a single lookahead for the full finite-alphabet
stream space, without a finitary presentation of the property. -/
theorem clopen_iff_uniform [Finite A] (P : Set (Nat → A)) :
    IsClopen P ↔ ∃ n, ∀ x, Settled P x n := by
  classical
  constructor
  · intro clopen
    choose length localLaw using (clopen_iff_settles P).mp clopen
    let U (x : Nat → A) := PiNat.cylinder x (length x)
    have cover : (univ : Set (Nat → A)) ⊆ ⋃ x, U x :=
      fun x _ => mem_iUnion.mpr ⟨x,PiNat.self_mem_cylinder _ _⟩
    obtain ⟨centres,covers⟩ := isCompact_univ.elim_finite_subcover U (fun x => PiNat.isOpen_cylinder _ x _) cover
    refine ⟨centres.sup length,fun x => (settled_iff ..).mpr ?_⟩
    obtain ⟨c,inc,hx⟩ := mem_iUnion₂.mp (covers (mem_univ x))
    intro y agrees
    have same := PiNat.cylinder_anti x (Finset.le_sup inc) agrees
    have hy : y ∈ U c := fun i hi => (same i hi).trans (hx i hi)
    have localTest := (settled_iff ..).mp (localLaw c)
    exact (localTest y hy).trans (localTest x hx).symm
  · rintro ⟨n,bound⟩
    exact (clopen_iff_settles P).mpr fun x => ⟨n,bound x⟩

namespace Controls

def EventuallyTrue : Set (Nat → Bool) := {x | ∃ i, x i = true}

theorem eventual_open : IsOpen EventuallyTrue := by
  apply (open_iff_positive _).mpr
  rintro x ⟨t,yes⟩
  exact ⟨t+1,(yes_iff ..).mpr (fun y agrees => ⟨t,(agrees t (by omega)).trans yes⟩)⟩

/-- Every additional finite wait still admits two opposite completions. -/
theorem all_false_pending (n : Nat) : answer EventuallyTrue (fun _ => false) n = some .pending := by
  apply (PrefixVerdicts.verdict_pending_iff ..).mpr
  refine ⟨⟨fun i => decide (i = n),(completes_word ..).mpr ?_,n,by simp⟩,
    ⟨fun _ => false,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _),by simp [EventuallyTrue]⟩⟩
  intro i lt
  simp [Nat.ne_of_lt lt]

theorem eventual_not_closed : ¬ IsClosed EventuallyTrue := by
  intro closed
  obtain ⟨n,bad⟩ := (closed_iff_negative _).mp closed (fun _ => false) (by simp [EventuallyTrue])
  rw [all_false_pending] at bad
  contradiction

/-- A true stream can make its first good witness arbitrarily late. -/
theorem delayed_positive (n : Nat) : ∃ x ∈ EventuallyTrue,
    answer EventuallyTrue x n = some .pending ∧ answer EventuallyTrue x (n+1) = some .yes := by
  let x (t : Nat) := decide (t = n)
  have ok : x n = true := by simp [x]
  refine ⟨x,⟨n,ok⟩,?_,(yes_iff ..).mpr (fun y agree => ⟨n,(agree n (by omega)).trans ok⟩)⟩
  apply (PrefixVerdicts.verdict_pending_iff ..).mpr
  refine ⟨⟨x,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _),n,ok⟩,
    ⟨fun _ => false,(completes_word ..).mpr ?_,by simp [EventuallyTrue]⟩⟩
  intro i lt
  simp [x,Nat.ne_of_lt lt]

theorem always_false_closed_only : IsClosed EventuallyTrueᶜ ∧ ¬ IsOpen EventuallyTrueᶜ :=
  ⟨eventual_open.isClosed_compl,fun h => eventual_not_closed (isOpen_compl_iff.mp h)⟩

/-- Every Boolean prefix has a good extension for eventual truth, even
though the all-false continuation stays pending at every length. -/
theorem eventual_has_good_extension (u : List Bool) :
    ∃ x, Completes u x ∧ answer EventuallyTrue x (u.length+1) = some .yes := by
  let x (i : Nat) := u[i]?.getD true
  refine ⟨x,fun i h => by simp [x,List.getElem?_eq_getElem h],(yes_iff ..).mpr ?_⟩
  intro y agree
  exact ⟨u.length,(agree u.length (by omega)).trans (by simp [x])⟩

/-- The initial natural-number letter names a later position to read.
Each stream settles the test, but no length suffices for all streams. -/
def addressed : Set (Nat → Nat) := {x | x (x 0+1) = 1}

theorem addressed_clopen : IsClopen addressed := by
  apply (clopen_iff_settles _).mpr
  intro x
  refine ⟨x 0+2,(settled_iff ..).mpr ?_⟩
  intro y agree
  change (y (y 0+1) = 1 ↔ x (x 0+1) = 1)
  rw [agree 0 (by omega),agree (x 0+1) (by omega)]

theorem addressed_unbounded : ¬∃ n, ∀ x, Settled addressed x n := by
  rintro ⟨n,bound⟩
  let x (t : Nat) := if t = 0 then n else 0
  let y (t : Nat) := if t = n+1 then 1 else x t
  have same : y ∈ PiNat.cylinder x n := by
    intro t earlier
    simp [y,show t ≠ n+1 by omega]
  have yes : y ∈ addressed := by simp [addressed,y,x]
  have no : x ∉ addressed := by simp [addressed,x]
  exact no (((settled_iff ..).mp (bound x) y same).mp yes)

end Controls
end Mettapedia.GSLT.PrefixTopology
