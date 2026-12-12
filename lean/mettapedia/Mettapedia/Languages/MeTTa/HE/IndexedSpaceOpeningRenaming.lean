module

public import Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery
public import Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
import all Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit
public import Mettapedia.Languages.MeTTa.HE.EquationFreshening
public import Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates

/-!
# A shared name map across indexed atom openings

Two queries of the same stored atoms may reserve different private
names or start at different counters. On each actual opening, the map
extends to the names allocated by that opening. Cached names are in
the protected interface; a later visit must reuse and preserve them.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery

open Spec.Eval.Entry (Value)
open EquationFreshening (atomOccurs_iff_mem_atomVariables)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.TypeReadSupply (Supply remember_old)
open Mettapedia.GSLT.LanguageDef.Collections.TypedCalls.ScopedSubtypeReadCoordinates (extend_fresh_name)
open Mettapedia.Languages.MeTTa.HE.RawBindingScopeExit (substitute_congr_at_occurrences)

def renameCache (p : Equiv.Perm String) (entries : List (String × String)) : List (String × String) :=
  entries.map fun (written,instanceName) => (written,p instanceName)

structure RelatedOpening (p : Equiv.Perm String) (live : List String) (first second : Opening) : Prop where
  firstProtected : live ⊆ first.supply.used
  secondProtected : live.map p ⊆ second.supply.used
  cached : first.cache.map Prod.snd ⊆ live
  carried : second.cache = renameCache p first.cache

private theorem renamed_cache_lookup (p : Equiv.Perm String) (entries : List (String × String)) (written : String) :
    (renameCache p entries).lookup written = (entries.lookup written).map p := by
  induction entries with
  | nil => rfl
  | cons pair rest ih =>
      rcases pair with ⟨key,instanceName⟩
      simp only [renameCache,List.map_cons,List.lookup_cons] at ih ⊢
      cases written == key with
      | false => exact ih
      | true => rfl

theorem begin_related {p : Equiv.Perm String} {live : List String} {first second : Supply}
    (left : live ⊆ first.used) (right : live.map p ⊆ second.used) (firstTarget secondTarget : Value) :
    RelatedOpening p live (beginQuery first firstTarget) (beginQuery second secondTarget) :=
  ⟨fun _ member => remember_old first [firstTarget.erase] (left member),
    fun _ member => remember_old second [secondTarget.erase] (right member),
    (fun _ member => by cases member),rfl⟩

/-- Once two replies name corresponding coordinates, those coordinates
join the protected domain of the current map before the next opening. -/
theorem reserve_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (exposed : List String) :
    RelatedOpening p (live ++ exposed) (reserve first exposed) (reserve second (exposed.map p)) := by
  refine ⟨?_, ?_, ?_, by simpa only [reserve_cache] using related.carried⟩
  · intro name member
    exact (mem_reserved first exposed name).mpr
      ((List.mem_append.mp member).imp (fun liveName => related.firstProtected liveName) id)
  · intro name member
    rw [List.map_append] at member
    exact (mem_reserved second (exposed.map p) name).mpr
      ((List.mem_append.mp member).imp (fun liveName => related.secondProtected liveName) id)
  · intro name member
    rw [reserve_cache] at member
    exact List.mem_append_left _ (related.cached member)

theorem allocate_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (written : String) :
    ∃ next reached, live ⊆ reached ∧ (∀ name ∈ live, next name = p name) ∧
      RelatedOpening next reached (allocate first written) (allocate second written) := by
  have lookup := renamed_cache_lookup p first.cache written
  rw [← related.carried] at lookup
  cases old : first.cache.lookup written with
  | some kept =>
    have other : second.cache.lookup written = some (p kept) := by simpa only [old,Option.map_some] using lookup
    rw [allocate_reuses old,allocate_reuses other]
    exact ⟨p,live,fun _ member => member,fun _ _ => rfl,related⟩
  | none =>
    have other : second.cache.lookup written = none := by simpa only [old,Option.map_none] using lookup
    let a := instanceName first.supply.used [written] first.supply.next written
    let b := instanceName second.supply.used [written] second.supply.next written
    obtain ⟨next,stable,matchesFresh⟩ := extend_fresh_name p live a b
      (fun member => instanceName_not_mem _ _ _ _ (related.firstProtected member))
      (fun member => instanceName_not_mem _ _ _ _ (related.secondProtected member))
    have priorCache : renameCache next first.cache = renameCache p first.cache := by
      apply List.map_congr_left
      intro entry member
      exact congrArg (entry.1, ·)
        (stable entry.2 (related.cached (List.mem_map.mpr ⟨entry,member,rfl⟩)))
    refine ⟨next,a :: live,fun _ member => List.mem_cons_of_mem _ member,stable,?_,?_,?_,?_⟩
    · intro name member
      rw [allocate,old]
      rcases List.mem_cons.mp member with rfl | earlier
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (related.firstProtected earlier)
    · intro name member
      rw [allocate,other]
      obtain ⟨before,seen,rfl⟩ := List.mem_map.mp member
      rcases List.mem_cons.mp seen with rfl | earlier
      · rw [matchesFresh]
        exact List.mem_cons_self
      · rw [stable before earlier]
        exact List.mem_cons_of_mem _ (related.secondProtected (List.mem_map.mpr ⟨before,earlier,rfl⟩))
    · intro name member
      rw [allocate,old] at member
      change name ∈ a :: first.cache.map Prod.snd at member
      exact List.mem_cons.mpr ((List.mem_cons.mp member).imp id (fun was => related.cached was))
    · rw [allocate,allocate,old,other]
      change (written,b) :: second.cache = (written,next a) :: renameCache next first.cache
      rw [matchesFresh,priorCache,related.carried]

theorem allocations_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (written : List String) :
    ∃ next reached, live ⊆ reached ∧ (∀ name ∈ live, next name = p name) ∧
      RelatedOpening next reached (written.foldl allocate first) (written.foldl allocate second) := by
  induction written generalizing p live first second with
  | nil => exact ⟨p,live,fun _ member => member,fun _ _ => rfl,related⟩
  | cons name rest ih =>
    obtain ⟨middle,seen,kept,agrees,matched⟩ := allocate_related related name
    obtain ⟨next,reached,keptLater,agreesLater,finished⟩ := ih matched
    exact ⟨next,reached,fun _ member => keptLater (kept member),
      fun name member => (agreesLater name (kept member)).trans (agrees name member),finished⟩

private theorem visits_cache (state : Opening) (written : List String) (name : String) (visit : name ∈ written) :
    ∃ instanceName, (written.foldl allocate state).cache.lookup name = some instanceName := by
  induction written generalizing state with
  | nil => cases visit
  | cons head rest ih =>
    rcases List.mem_cons.mp visit with equal | member
    · subst name
      have present : ∃ assigned, (allocate state head).cache.lookup head = some assigned := by
        cases found : state.cache.lookup head with
        | some assigned => exact ⟨assigned,by simpa only [allocate_reuses found] using found⟩
        | none => exact ⟨_,(allocate_avoids found).1⟩
      obtain ⟨assigned,known⟩ := present
      exact ⟨assigned,opening_keeps_earlier rest known⟩
    · exact ih (allocate state head) member

/-- The actual suffix and its cached coordinates use one extended map.
Freshening transports the annotated value, not just its erased syntax. -/
theorem instantiate_related {p : Equiv.Perm String} {live : List String} {first second : Opening}
    (related : RelatedOpening p live first second) (stored : Value) :
    ∃ next reached, live ⊆ reached ∧ (∀ name ∈ live, next name = p name) ∧
      RelatedOpening next reached (instantiate first stored).2 (instantiate second stored).2 ∧
      (instantiate second stored).1 = (instantiate first stored).1.rename next := by
  let written := atomVariables stored.erase
  obtain ⟨next,reached,kept,agrees,caches⟩ := allocations_related related written
  refine ⟨next,reached,kept,agrees,caches,?_⟩
  dsimp only [instantiate]
  rw [Value.rename_comp]
  unfold Value.rename
  apply substitute_congr_at_occurrences
  intro name occurs
  apply congrArg Value.var
  obtain ⟨assigned,known⟩ := visits_cache first written name (atomOccurs_iff_mem_atomVariables.mp occurs)
  have mapped := renamed_cache_lookup next (written.foldl allocate first).cache name
  rw [← caches.carried,known] at mapped
  dsimp only [written] at known mapped
  simp only [Function.comp_apply,known,mapped,Option.map_some,Option.getD_some]

#print axioms begin_related
#print axioms reserve_related
#print axioms allocate_related
#print axioms allocations_related
#print axioms instantiate_related

end Mettapedia.Languages.MeTTa.HE.IndexedSpaceQuery
