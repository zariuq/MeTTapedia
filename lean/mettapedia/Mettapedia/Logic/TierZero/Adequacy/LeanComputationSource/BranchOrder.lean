module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.BranchSchedule

/-!
# Discharging the name tests in a mixed schedule

A constructor or recursor of one family cannot supply an address
of a different group or of a standard topic. The order criterion
therefore accounts for the complete public record lists, including
the generated records that have no separate publication step.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource

open Mettapedia.Languages.Lean.Spec
open Revision (Theory)
open Articles (publishing)
open LibraryRenaming (Scoped)
open MixedArticleAgreement (Action publications questions)
open RawPublications (Fits MayAsk)

namespace BranchSchedule

noncomputable section

variable {N : Type} {f : Key → N} {past : List Key} {old : List N}
    {xs : List Command} {t : Theory}

theorem records (t : Theory) (large : Bool) (xs : List Command) :
    IndependentFamilies.names t (publications (actions large xs)) = (published xs).flatMap exports := by
  induction xs with
  | nil => rfl
  | cons c _ ih =>
    cases c with
    | ask => exact ih
    | publish =>
      rw [actions,publications,IndependentFamilies.cons,exported,ih,published,List.flatMap_cons]

theorem fresh (ready : ordered past xs = true) :
    ((published xs).map key).Nodup ∧ ∀ e ∈ published xs, key e ∉ past := by
  induction xs generalizing past with
  | nil => simp [published]
  | cons c _ ih =>
    cases c with
    | ask => exact ih (Bool.and_eq_true_iff.mp ready).2
    | publish e =>
      simp only [ordered,Bool.and_eq_true,Bool.not_eq_true',← Bool.not_eq_true,List.contains_iff_mem] at ready
      obtain ⟨unique,unused⟩ := ih ready.2
      rw [published,List.map_cons,List.nodup_cons,List.forall_mem_cons]
      refine ⟨⟨?_,unique⟩,ready.1.1,fun i m hit => unused i m (.tail _ hit)⟩
      intro clash
      obtain ⟨other,mem,eq⟩ := List.mem_map.mp clash
      exact unused other mem (List.mem_cons.mpr (.inl eq))

theorem distinct_records (ready : ordered past xs = true) :
    ((published xs).flatMap exports).Nodup := by
  have unique := (fresh ready).1
  rw [List.Nodup,List.pairwise_map] at unique
  exact List.nodup_flatMap.mpr ⟨fun i _ => distinct i,unique.imp (fun ne => apart ne)⟩

theorem may_ask (large : Bool) (i : CanonicalSchedule.Item)
    (role : i ∈ ([.propositions,.classes,.choice] : List CanonicalSchedule.Item)) (t : Theory) :
    MayAsk t (CanonicalSchedule.event large i) := by
  simp only [List.mem_cons,List.mem_nil_iff,or_false] at role
  rcases role with rfl | rfl | rfl <;> exact .inl ⟨_,rfl⟩

theorem questions_free (t : Theory) (large : Bool) (xs : List Command) :
    ∀ q ∈ questions t (actions large xs), MayAsk q.1 q.2 := by
  induction xs generalizing t with
  | nil => simp [actions,questions]
  | cons c _ ih =>
    cases c with
    | publish e => exact ih ((event large e).commit t)
    | ask i role => exact List.forall_mem_cons.mpr ⟨may_ask large i role t,ih t⟩

theorem space (large : Bool) (ready : ordered [] xs = true) : Fits .empty (actions large xs) := by
  refine ⟨RawPublications.Space.start.mpr ?_,questions_free _ _ _⟩
  rw [records]; exact distinct_records ready

/-- The address function is required to separate only the finite
set used by this article and the reserved standard topics. -/
def keys (xs : List Command) :=
  (published xs).map key ++ CanonicalSchedule.catalogue.map Sum.inl

def Distinct (f : Key → N) (xs : List Command) :=
  ∀ i ∈ keys xs, ∀ j ∈ keys xs, f i = f j → i = j

theorem standard_key (xs : List Command) (i : CanonicalSchedule.Item) :
    Sum.inl i ∈ keys xs :=
  List.mem_append_right _ (List.mem_map_of_mem (CanonicalSchedule.listed i))

theorem Distinct.tail {e : Entry} (one : Distinct f (.publish e :: xs)) : Distinct f xs :=
  fun i left j right => one i (.tail _ left) j (.tail _ right)

theorem usual_injective (one : Distinct f xs) : Function.Injective (usual f) :=
  fun i j h => Sum.inl.inj (one _ (standard_key xs i) _ (standard_key xs j) h)

def number (xs : List Command) (k : Key) : Fin ((keys xs).length + 1) :=
  ⟨(keys xs).idxOf k,Nat.lt_succ_of_le List.idxOf_le_length⟩

theorem numbered (xs : List Command) : Distinct (number xs) xs := by
  intro i left j right same
  have eq : (keys xs).idxOf i = (keys xs).idxOf j := congrArg Fin.val same
  have position (k) (hit : k ∈ keys xs) :
      (keys xs)[(keys xs).idxOf k]? = some k :=
    List.getElem?_eq_some_iff.mpr ⟨List.idxOf_lt_length_iff.mpr hit,List.getElem_idxOf _⟩
  have first := position i left
  rw [eq,position j right] at first
  exact Option.some.inj first.symm

variable [DecidableEq N]

theorem in_scope (seen : ∀ i ∈ keys xs, f i ∈ old ↔ i ∈ past) (large : Bool) (e : Entry) :
    Scoped .open old (line f large e) ↔ available past e = true := by
  cases e with
  | family g => exact iff_of_true (MutualBranches.in_scope g (alphabet f) old .open) rfl
  | standard i =>
    have standard (j : CanonicalSchedule.Item) : usual f j ∈ old ↔ j ∈ standards past :=
      (seen _ (standard_key xs j)).trans (present _ _).symm
    exact CanonicalSchedule.in_scope standard large i

theorem scope_at (one : Distinct f xs) (seen : ∀ i ∈ keys xs, f i ∈ old ↔ i ∈ past)
    (large : Bool) :
    (publishing N .open).Scoped old (article f large xs) ↔ ordered past xs = true := by
  induction xs generalizing past old with
  | nil => exact iff_of_true trivial rfl
  | cons cmd rest ih =>
    cases cmd with
    | publish e =>
      have added (i : Key) (m : i ∈ keys rest) : f i ∈ f (key e)::old ↔ i ∈ key e::past := by
        rw [List.mem_cons,List.mem_cons,seen i (.tail _ m)]
        exact or_congr ⟨one i (.tail _ m) _ List.mem_cons_self,congrArg f⟩ Iff.rfl
      have current := seen (key e) List.mem_cons_self
      change (f (key e) ∉ old ∧ Scoped .open old (line f large e)) ∧
        (publishing N .open).Scoped (f (key e)::old) (article f large rest) ↔ _
      simp only [current,in_scope seen,ih one.tail added,ordered,Bool.and_eq_true,Bool.not_eq_true',
        ← Bool.not_eq_true,List.contains_iff_mem]
    | ask i role =>
      change Scoped .open old (line f large (.standard i)) ∧
        (publishing N .open).Scoped old (article f large rest) ↔ _
      rw [in_scope seen,ih one seen,ordered,Bool.and_eq_true]

theorem scope_iff (one : Distinct f xs) (large : Bool) :
    (publishing N .open).Scoped [] (article f large xs) ↔ ordered [] xs = true :=
  scope_at one (by simp) large

end
end BranchSchedule
end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource
