module

public import Mettapedia.GSLT.Core.PrefixTopology
public import Mettapedia.GSLT.Compilation.TemporalOpenWords

/-! # Finite evidence relative to a model's admissible streams

A completion belongs to the model as well as extending the concrete
observation. Good and bad prefixes describe the open and closed sets
of this subspace. Compactness of the admissible streams is sufficient
for a uniform lookahead on a relatively clopen property.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Compilation.ModelPrefixTopology
open Set
open PrefixTopology (word Completes completes_word)
variable {A : Type*}

def compatible (D : Set (Nat → A)) (u : List A) (y : Nat → A) := y ∈ D ∧ Completes u y

noncomputable def verdict (D P : Set (Nat → A)) := PrefixVerdicts.verdict (compatible D) (fun y => y ∈ P)

theorem impossible_iff (D P : Set (Nat → A)) (u : List A) :
    verdict D P u = none ↔ ¬∃ y ∈ D, Completes u y := PrefixVerdicts.impossible_iff .. 

private theorem real {D : Set (Nat → A)} {x : Nat → A} (hx : x ∈ D) (n : Nat) :
    ∃ y, compatible D (word x n) y := ⟨x,hx,(completes_word ..).mpr (PiNat.self_mem_cylinder _ _)⟩

theorem yes_iff {D : Set (Nat → A)} (P : Set (Nat → A)) (x : D) (n : Nat) :
    verdict D P (word x.val n) = some .yes ↔ ∀ y : D, y.val ∈ PiNat.cylinder x.val n → y.val ∈ P := by
  rw [verdict,PrefixVerdicts.verdict_yes_iff (real x.property n)]
  constructor
  · intro all y seen
    exact all y.val ⟨y.property,(completes_word ..).mpr seen⟩
  · rintro all y ⟨adm,seen⟩
    exact all ⟨y,adm⟩ ((completes_word ..).mp seen)

theorem no_iff {D : Set (Nat → A)} (P : Set (Nat → A)) (x : D) (n : Nat) :
    verdict D P (word x.val n) = some .no ↔ ∀ y : D, y.val ∈ PiNat.cylinder x.val n → y.val ∉ P := by
  rw [verdict,PrefixVerdicts.verdict_no_iff (real x.property n)]
  constructor
  · intro all y seen
    exact all y.val ⟨y.property,(completes_word ..).mpr seen⟩
  · rintro all y ⟨adm,seen⟩
    exact all ⟨y,adm⟩ ((completes_word ..).mp seen)

def Settled (D P : Set (Nat → A)) (x : D) (n : Nat) :=
  verdict D P (word x.val n) = some .yes ∨ verdict D P (word x.val n) = some .no

theorem settled_iff (D P : Set (Nat → A)) (x : D) (n : Nat) :
    Settled D P x n ↔ ∀ y : D, y.val ∈ PiNat.cylinder x.val n → (y.val ∈ P ↔ x.val ∈ P) := by
  rw [Settled,yes_iff,no_iff]
  constructor
  · rintro (yes | no) y agree
    · exact iff_of_true (yes y agree) (yes x (PiNat.self_mem_cylinder _ _))
    · exact iff_of_false (no y agree) (no x (PiNat.self_mem_cylinder _ _))
  · intro all
    by_cases pos : x.val ∈ P
    · exact .inl (fun y seen => (all y seen).mpr pos)
    · exact .inr (fun y seen h => pos ((all y seen).mp h))

section Classification
variable [TopologicalSpace A] [DiscreteTopology A] (D P : Set (Nat → A))

theorem relative_open_iff :
    IsOpen ((Subtype.val : D → (Nat → A)) ⁻¹' P) ↔
      ∀ x : D, x.val ∈ P → ∃ n, verdict D P (word x.val n) = some .yes := by
  have basis := (PiNat.isTopologicalBasis_cylinders (fun _ => A)).induced (Subtype.val : D → (Nat → A))
  rw [basis.isOpen_iff]
  constructor
  · intro opened x hx
    obtain ⟨_,⟨_,⟨c,n,rfl⟩,rfl⟩,inBasis,covered⟩ := opened x hx
    refine ⟨n,(yes_iff ..).mpr ?_⟩
    intro y agrees
    exact covered (show y.val ∈ PiNat.cylinder c n from fun i hi => (agrees i hi).trans (inBasis i hi))
  · intro positive x member
    obtain ⟨n,yes⟩ := positive x member
    exact ⟨_,⟨PiNat.cylinder x.val n,⟨x.val,n,rfl⟩,rfl⟩,PiNat.self_mem_cylinder x.val n,
      fun y agrees => (yes_iff ..).mp yes y agrees⟩

theorem relative_closed_iff :
    IsClosed ((Subtype.val : D → (Nat → A)) ⁻¹' P) ↔
      ∀ x : D, x.val ∉ P → ∃ n, verdict D P (word x.val n) = some .no := by
  rw [←isOpen_compl_iff,← preimage_compl,relative_open_iff]
  simp only [mem_compl_iff,yes_iff,no_iff]

theorem relative_clopen_iff :
    IsClopen ((Subtype.val : D → (Nat → A)) ⁻¹' P) ↔ ∀ x : D, ∃ n, Settled D P x n := by
  constructor
  · rintro ⟨closed,opened⟩ x
    by_cases yes : x.val ∈ P
    · obtain ⟨n,h⟩ := (relative_open_iff ..).mp opened x yes
      exact ⟨n,.inl h⟩
    · obtain ⟨n,h⟩ := (relative_closed_iff ..).mp closed x yes
      exact ⟨n,.inr h⟩
  · intro all
    constructor
    · apply (relative_closed_iff ..).mpr
      intro x miss
      obtain ⟨n,yes | no⟩ := all x
      · exact (miss ((yes_iff ..).mp yes x (PiNat.self_mem_cylinder _ _))).elim
      · exact ⟨n,no⟩
    · apply (relative_open_iff ..).mpr
      intro x hit
      obtain ⟨n,yes | no⟩ := all x
      · exact ⟨n,yes⟩
      · exact (((no_iff ..).mp no x (PiNat.self_mem_cylinder _ _)) hit).elim

theorem uniform_iff (compact : IsCompact D) :
    IsClopen ((Subtype.val : D → (Nat → A)) ⁻¹' P) ↔ ∃ n, ∀ x : D, Settled D P x n := by
  classical
  constructor
  · intro clopen
    choose length localLaw using (relative_clopen_iff ..).mp clopen
    let U (x : D) := PiNat.cylinder x.val (length x)
    have cover : D ⊆ ⋃ x : D, U x := fun y adm => mem_iUnion.mpr ⟨⟨y,adm⟩,PiNat.self_mem_cylinder _ _⟩
    obtain ⟨centres,covers⟩ := compact.elim_finite_subcover U (fun x => PiNat.isOpen_cylinder _ x.val _) cover
    refine ⟨centres.sup length,fun x => (settled_iff ..).mpr ?_⟩
    obtain ⟨c,member,seen⟩ := mem_iUnion₂.mp (covers x.property)
    intro y same
    have less := PiNat.cylinder_anti x.val (Finset.le_sup member) same
    have also : y.val ∈ U c := fun i hi => (less i hi).trans (seen i hi)
    have law := (settled_iff ..).mp (localLaw c)
    exact (law y also).trans (law x seen).symm
  · rintro ⟨n,all⟩
    exact (relative_clopen_iff ..).mpr (fun x => ⟨n,all x⟩)

end Classification

/-- Infinite paths of a discrete transition relation, observing the
initial state and then one destination per tick. -/
def paths (initial : Set A) (edge : A → A → Prop) : Set (Nat → A) :=
  {x | x 0 ∈ initial ∧ ∀ t, edge (x t) (x (t+1))}

theorem paths_closed [TopologicalSpace A] [DiscreteTopology A] (initial : Set A) (edge : A → A → Prop) :
    IsClosed (paths initial edge) := by
  have transition (t : Nat) : IsClosed {x : Nat → A | edge (x t) (x (t+1))} := by
    have obs : Continuous (fun x : Nat → A => (x t,x (t+1))) := (continuous_apply t).prodMk (continuous_apply (t+1))
    exact (isClosed_discrete {p : A × A | edge p.1 p.2}).preimage obs
  exact ((isClosed_discrete initial).preimage (continuous_apply 0)).inter
    (show IsClosed {x : Nat → A | ∀ t, edge (x t) (x (t+1))} by
      simp only [Set.ofPred_forall]; exact isClosed_iInter transition)

theorem paths_compact_in_region [TopologicalSpace A] [DiscreteTopology A] (initial : Set A) (edge : A → A → Prop)
    (region : Finset A) (starts : initial ⊆ region) (closed : ∀ x ∈ region, ∀ y, edge x y → y ∈ region) :
    IsCompact (paths initial edge) := by
  apply (isCompact_univ_pi (fun _ : Nat => region.finite_toSet.isCompact)).of_isClosed_subset (paths_closed ..)
  intro x legal
  have inside (t : Nat) : x t ∈ region := by
    induction t with
    | zero => exact starts legal.1
    | succ n ih => exact closed _ ih _ (legal.2 n)
  exact fun t _ => inside t

section Checker
open Mettapedia.Logic.FutureLTL
open Mettapedia.Logic.Relation.GeneralizedBuchi (Fits)
variable {X P : Type} [Fintype X] [DecidableEq X] [DecidableEq P]

open TemporalOpenWords (tests fits_iff)

/-- This is the existing executable temporal checker on the finite graph,
including its impossible-prefix verdict. -/
theorem monitor (next : X → Finset X) (initial : Finset X) (read : X → P → Bool) (u : List X) (f : Formula P) :
    TemporalPrefixVerdicts.verdict next initial read (tests u) f =
      verdict (paths (initial : Set X) (fun x y => y ∈ next x)) {s | Holds read s f 0} u := by
  apply PrefixVerdicts.fromPossibilities_exact
  · rw [TemporalPrefixVerdicts.mayAfter_iff]
    simp only [TemporalPrefixVerdicts.Compatible,compatible,paths,Set.mem_ofPred_eq,fits_iff,and_assoc,Finset.mem_coe]
  · rw [TemporalPrefixVerdicts.mayAfter_iff]
    simp only [TemporalPrefixVerdicts.Compatible,compatible,paths,Set.mem_ofPred_eq,fits_iff,and_assoc,Finset.mem_coe,Holds]

/-- The same relative verdict on the *source* GSLT's infinite paths.
The checker enumerates the finite region, while the property and the
letters of the supplied prefix live on the original term space. -/
theorem source_monitor {S : GSLT} [DecidableEq S.Term] (D : Finset S.Term)
    (rows : S.Term → Finset S.Term) (closed : ∀ x ∈ D, rows x ⊆ D)
    (covers : ∀ x ∈ D, ∀ y, y ∈ rows x ↔ S.Step x y) (s : D)
    (read : S.Term → P → Bool) (u : List S.Term) (f : Formula P) :
    TemporalPrefixVerdicts.verdict (TemporalPrefixVerdicts.regionRows D rows) {s} (fun x p => read x.val p)
      ((tests u).map (fun c x => c x.val)) f = verdict (paths {s.val} S.Step) {w | Holds read w f 0} u := by
  apply PrefixVerdicts.fromPossibilities_exact
  · rw [TemporalPrefixVerdicts.region_may D rows closed covers s read (tests u) f]
    simp only [TemporalPrefixVerdicts.SourceCompatible,compatible,paths,Set.mem_ofPred_eq,Set.mem_singleton_iff,fits_iff,and_assoc]
  · rw [TemporalPrefixVerdicts.region_may D rows closed covers s read (tests u) (.neg f)]
    simp only [TemporalPrefixVerdicts.SourceCompatible,compatible,paths,Set.mem_ofPred_eq,Set.mem_singleton_iff,fits_iff,and_assoc,Holds]

end Checker
namespace Controls
open PrefixTopology.Controls (EventuallyTrue)

def FollowingTrue : Set (Nat → Bool) := {w | ∃ t, w t = true ∧ (∀ i < t, w i = false) ∧ w (t+1) = true}

private theorem first_test (w : Nat → Bool) (t : Nat) (hit : w t = true) (first : ∀ i < t, w i = false) :
    w ∈ FollowingTrue ↔ w (t+1) = true := by
  constructor
  · rintro ⟨k,found,prior,yes⟩
    obtain h | h | h := lt_trichotomy k t
    · simp [first k h] at found
    · exact h ▸ yes
    · simp [prior t h] at hit
  · exact fun yes => ⟨t,hit,first,yes⟩

/-- The first true bit is a delimiter guaranteed by the domain. Its
immediately following bit decides the question on both outcomes. -/
theorem delimiter_relative_clopen :
    IsClopen ((Subtype.val : EventuallyTrue → (Nat → Bool)) ⁻¹' FollowingTrue) := by
  apply (relative_clopen_iff ..).mpr
  intro x
  have existsHit : ∃ t, x.val t = true := x.property
  let t := Nat.find existsHit
  have hit : x.val t = true := Nat.find_spec existsHit
  have first (i : Nat) (earlier : i < t) : x.val i = false := Bool.eq_false_iff.mpr (Nat.find_min existsHit earlier)
  refine ⟨t+2,(settled_iff ..).mpr ?_⟩
  intro y agree
  rw [first_test x.val t hit first,first_test y.val t ((agree t (by omega)).trans hit)
    (fun i earlier => (agree i (by omega)).trans (first i earlier)),agree (t+1) (by omega)]

theorem delimiter_unbounded : ¬∃ n, ∀ x : EventuallyTrue, Settled EventuallyTrue FollowingTrue x n := by
  rintro ⟨n,uniform⟩
  let x (i : Nat) := decide (i = n)
  let y (i : Nat) := decide (i = n ∨ i = n+1)
  have hx : x n = true := by simp [x]
  have hy : y n = true := by simp [y]
  let u : EventuallyTrue := ⟨x,n,hx⟩
  let v : EventuallyTrue := ⟨y,n,hy⟩
  have same : v.val ∈ PiNat.cylinder u.val n := by
    intro i less
    simp [v,u,x,y,Nat.ne_of_lt less,show i ≠ n+1 by omega]
  have fail : x ∉ FollowingTrue := by
    rw [first_test x n hx (fun i less => by simp [x,Nat.ne_of_lt less])]
    simp [x]
  have good : y ∈ FollowingTrue := by
    rw [first_test y n hy (fun i less => by simp [y,Nat.ne_of_lt less,show i ≠ n+1 by omega])]
    simp [y]
  exact fail (((settled_iff ..).mp (uniform u) v same).mp good)

theorem delimiter_nonclosed_noncompact : ¬ IsClosed EventuallyTrue ∧ ¬ IsCompact EventuallyTrue :=
  ⟨PrefixTopology.Controls.eventual_not_closed,fun compact => PrefixTopology.Controls.eventual_not_closed compact.isClosed⟩

end Controls

end Mettapedia.GSLT.Compilation.ModelPrefixTopology
