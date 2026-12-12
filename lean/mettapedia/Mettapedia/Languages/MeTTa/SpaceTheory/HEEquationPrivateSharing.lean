module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEStampedEquationOrigins

/-! # When can opening each candidate share an allocation by stored name?
The observer sees a finite ordered sequence of private-variable uses and
their aliasing, fixing the caller's names. This is not a licence to change
an equation evaluator or to ignore identities in a retained continuation.
Add such uses to the observation when the client can see them. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPrivateSharing
open Mettapedia.Languages.MeTTa.HE.EquationBatchAllocation (Allocation)
open HEStampedEquationOrigins (atCandidate private_identity)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph

abbrev Use := Nat × String
def global {support} (a : Allocation support) (u : Use) := a.name u.2
def local_ {support} (b : Allocation support) (u : Use) := (atCandidate b u.1).name u.2

/-- This condition speaks about original use sites, not the allocator
spellings or the verdict of a subsequently compared trace. -/
def singleOrigin (us : List Use) := ∀ u ∈ us, ∀ v ∈ us, u.2 = v.2 → u.1 = v.1

theorem observable_iff {support : List String} (a b : Allocation support) (us : List Use) :
    (NameAlignment.align support.toFinset (us.map (global a)) (us.map (local_ b))).isSome = true ↔ singleOrigin us := by
  rw [NameAlignment.exact_alignment]
  constructor
  · rintro ⟨perm,matched,_⟩ u um v vm raw
    have facts : ∀ t ∈ us, perm (global a t) = local_ b t := by
      exact List.map_eq_map_iff.mp (by simpa only [List.map_map,Function.comp_def] using matched)
    exact ((private_identity b ..).mp ((facts u um).symm.trans
      ((congrArg (fun x => perm (a.name x)) raw).trans (facts v vm)))).2
  · intro unique
    let reps := us.dedup
    have support_ (x : Use) (hx : x ∈ reps) : x ∈ us := List.mem_dedup.mp hx
    have lhs : (reps.map (global a)).Nodup := List.Nodup.map_on (fun x hx y hy eq =>
      Prod.ext (unique x (support_ x hx) y (support_ y hy) (a.injective eq)) (a.injective eq)) (List.nodup_dedup us)
    have rhs : (reps.map (local_ b)).Nodup := List.Nodup.map_on (fun x _ y _ eq =>
      let h := (private_identity b x.1 y.1 x.2 y.2).mp eq
      Prod.ext h.2 h.1) (List.nodup_dedup us)
    have fresh := NameAlignment.fresh support.toFinset _ _ lhs rhs (by simp)
      (by intro x mem; obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem; simpa [global] using a.avoids u.2)
      (by intro x mem; obtain ⟨u,_,rfl⟩ := List.mem_map.mp mem; simpa [local_] using (atCandidate b u.1).avoids u.2)
    obtain ⟨perm,all_,fixed⟩ := (NameAlignment.exact_alignment ..).mp fresh
    have each : ∀ t ∈ reps, perm (global a t) = local_ b t :=
      List.map_eq_map_iff.mp (by simpa only [List.map_map,Function.comp_def] using all_)
    exact ⟨perm,by rw [List.map_map]; exact List.map_eq_map_iff.mpr (fun x hx => each x (List.mem_dedup.mpr hx)),fixed⟩

theorem repeated_within (i : Nat) (x : String) : singleOrigin [(i,x),(i,x)] := by
  intro u hu v hv
  obtain rfl : u=(i,x) := by simpa using hu
  obtain rfl : v=(i,x) := by simpa using hv
  simp

theorem split_across {i j : Nat} (ne : i≠j) (x : String) : ¬ singleOrigin [(i,x),(j,x)] := by
  intro ok; exact ne (ok (i,x) (by simp) (j,x) (by simp) rfl)

/-- Caller variables and private uses may be interleaved in a returned
atom. Caller identities are fixed; only genuine private uses are tested
for cross-occurrence aliases. -/
abbrev Mixed := Sum String Use
def privates (xs : List Mixed) := xs.filterMap (fun x => match x with | .inl _ => none | .inr u => some u)
def mixed (name : Use → String) : Mixed → String := Sum.elim id name

theorem mixed_iff {support : List String} (a b : Allocation support) (xs : List Mixed)
    (visible : ∀ x, Sum.inl x ∈ xs → x ∈ support) :
    (NameAlignment.align support.toFinset (xs.map (mixed (global a))) (xs.map (mixed (local_ b)))).isSome = true ↔
      singleOrigin (privates xs) := by
  have membership (u : Use) : u ∈ privates xs ↔ Sum.inr u ∈ xs := by
    constructor
    · intro h; obtain ⟨x,mem,at_⟩ := List.mem_filterMap.mp h
      cases x <;> simp_all
    · intro h; exact List.mem_filterMap.mpr ⟨.inr u,h,rfl⟩
  rw [← observable_iff a b,NameAlignment.exact_alignment,NameAlignment.exact_alignment]
  constructor
  · rintro ⟨p,eq,fix⟩
    have same := List.map_eq_map_iff.mp (by simpa only [List.map_map] using eq)
    refine ⟨p,?_,fix⟩
    rw [List.map_map]; exact List.map_eq_map_iff.mpr (fun x hx => same (.inr x) ((membership x).mp hx))
  · rintro ⟨p,eq,fix⟩
    have same := List.map_eq_map_iff.mp (by simpa only [List.map_map] using eq)
    refine ⟨p,?_,fix⟩
    rw [List.map_map]
    apply List.map_eq_map_iff.mpr
    intro x hx
    cases x with
    | inl v => exact fix v (List.mem_toFinset.mpr (visible v hx))
    | inr v => exact same v ((membership v).mpr hx)

/-- A direct check on use sites needs no allocation or permutation search. -/
def canShare (us : List Use) :=
  us.all fun u => us.all fun v => u.2 != v.2 || u.1 == v.1

theorem canShare_exact (us : List Use) : canShare us = true ↔ singleOrigin us := by
  simp only [canShare,List.all_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,singleOrigin]
  constructor
  · intro test u um v vm same; exact (test u um v vm).resolve_left (not_not.mpr same)
  · intro source u um v vm
    by_cases same : u.2=v.2
    · exact .inr (source u um v vm same)
    · exact .inl same

end Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationPrivateSharing
