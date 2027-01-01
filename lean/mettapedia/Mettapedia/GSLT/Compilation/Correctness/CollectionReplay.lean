module

public import Mettapedia.GSLT.Compilation.Correctness.CollectionFormations
public import Mettapedia.GSLT.Compilation.Correctness.DirectCallSearch
public import Mettapedia.GSLT.Compilation.Correctness.RuleVisits
public import Mettapedia.GSLT.Compilation.Correctness.ModuleReplay

/-!
# Search and replay with local choices of collection constructor

A finite level materializes the checked readings of each declaration
at that level. The ordinary scoped search can then use any of them,
including two different readings in a single proof. Read back the source
ordinal at every visit and check every proposed formation against the
same proof tree. The bound is shared by the search for types and the
search for witnesses. Failure at a particular bound leaves both open.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections

open Mettapedia.OSLF.MeTTaIL Syntax Engine ReferenceStep
open AuthoredStages.RuleObservations (positions)
open TypedFirings (Fires compile Typing visits origin exact_trace)
open PresentedCalls (explore code unchanged explore_from depth unchanged_iff)

variable (notationLanguage : LanguageDef.Source) {l : LanguageDef.Source} (R : TypedOccurrenceReader.Reading l)
  (env : RelationEnv) {T : Typing} (judge : ∀ Δ p u, OpenTypingSearch.Test (T Δ p u))
  (Γ : List TypeExpr) (a b : TypeExpr)
  (s : Pattern) (w : Witness) (t : Pattern)

def verify (data : List (Offer notationLanguage R)) :=
  ModuleReplay.verifyVisits env Γ a b s w t judge (sites notationLanguage R)
    (accept notationLanguage R) data

theorem decoded (data : List (Offer notationLanguage R)) (xs : List (Visit notationLanguage R)) :
    data.mapM (accept notationLanguage R) = some xs ↔ xs.map Visit.offer = data := by
  induction data generalizing xs with
  | nil => cases xs <;> simp
  | cons o tail ih =>
    rw [List.mapM_cons]
    cases xs with
    | nil => simp [Option.bind_eq_some_iff]
    | cons k ks => simp [Option.bind_eq_some_iff,accept_iff,ih]

theorem verify_iff (data : List (Offer notationLanguage R)) :
    (∃ n, (verify notationLanguage R env judge Γ a b s w t data).run n = true) ↔
      ∃ vs : List (Visit notationLanguage R),
        Fires (compile env (sites notationLanguage R)) T Γ a b s w t vs ∧
        vs.map Visit.offer = data := by
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨tr,read⟩ := (verify notationLanguage R env judge Γ a b s w t data).sound n h
    exact ⟨visits tr,exact_trace.mpr ⟨tr,rfl⟩,(decoded _ _ _ _).mp read⟩
  · rintro ⟨vs,ran,rfl⟩
    obtain ⟨tr,rfl⟩ := exact_trace.mp ran
    obtain ⟨n,h⟩ := (verify notationLanguage R env judge Γ a b s w t _).complete
      ⟨tr,(decoded _ _ _ _).mpr rfl⟩
    exact ⟨n,h n le_rfl⟩

/-- Different readings at one ordinal remain distinct table entries. -/
def table (level : Nat) :=
  (List.finRange l.rewrites.length).flatMap fun i => atLevel notationLanguage R i level

open PresentedCalls (depths)

/- Changing a rule number changes neither the height of the search
tree nor the assignments to be discovered at a call. -/
mutual
theorem depth_map (f : Nat → Nat) (w : Witness) : depth (w.mapRules f) = depth w := by
  cases w with
  | base => rfl
  | rule _ _ ws | forAll ws => exact depths_map f ws
  | premiseStep w _ _ _ => rw [Witness.mapRules,depth,depth,depth_map f w]
termination_by structural w

theorem depths_map (f : Nat → Nat) (ws : List Witness) :
    depths (Witness.mapRulesList f ws) = depths ws := by
  cases ws with
  | nil => rfl
  | cons w tail => rw [Witness.mapRulesList,depths,depths,depth_map f w,depths_map f tail]
termination_by structural ws
end

/-- Each child names its actual formation in the finite table. Read
those entries in order before projecting indices to source ordinals. -/
def answers (n : Nat) : List (Witness × Pattern × List (Offer notationLanguage R)) :=
  let rows := table notationLanguage R n
  let S := sites notationLanguage R
  let compiled := code env {l with rewrites := rows.map S.rule}
  (explore compiled unchanged [] n s).filterMap fun (v,t) => do
    let xs ← (positions v).mapM fun i => rows[i]?
    let w := v.mapRules (origin S rows)
    let test := ModuleReplay.replay judge (compile env S) Γ a b s t w xs
    if test.run n then some (w,t,xs.map Visit.offer) else none

theorem sound {n : Nat} {data : List (Offer notationLanguage R)}
    (found : (w,t,data) ∈ answers notationLanguage R env judge Γ a b s n) :
    ∃ tr : TypedOccurrences.WithTyping.Trace env l (sites notationLanguage R) T Γ a b s w t,
      (visits tr).map Visit.offer = data := by
  obtain ⟨⟨v,u⟩,_,test⟩ := List.mem_filterMap.mp found
  obtain ⟨xs,_,checked⟩ := Option.bind_eq_some_iff.mp test
  dsimp only at checked
  split at checked
  · rename_i ok
    cases checked
    obtain ⟨tr,h⟩ := exact_trace.mp ((ModuleReplay.replay judge
      (compile env (sites notationLanguage R)) Γ a b s _ _ xs).sound n ok)
    exact ⟨tr,congrArg (List.map Visit.offer) h⟩
  · contradiction

theorem complete (tr : TypedOccurrences.WithTyping.Trace env l (sites notationLanguage R) T Γ a b s w t) :
    ∃ n, ∀ m ≥ n, (w,t,(visits tr).map Visit.offer) ∈ answers notationLanguage R env judge Γ a b s m := by
  obtain ⟨k,listed⟩ := all_visits notationLanguage R (visits tr)
  have ran := exact_trace.mpr ⟨tr,rfl⟩
  obtain ⟨j,checked⟩ := (ModuleReplay.replay judge
    (compile env (sites notationLanguage R)) Γ a b s t w (visits tr)).complete ran
  refine ⟨max (max k j) (depth w + 1),fun m le => ?_⟩
  have level : k ≤ m := (Nat.le_max_left _ _).trans ((Nat.le_max_left _ _).trans le)
  have verifyAt : j ≤ m := (Nat.le_max_right _ _).trans ((Nat.le_max_left _ _).trans le)
  have fuel : depth w < m := (Nat.le_max_right _ _).trans le
  let rows := table notationLanguage R m
  have inside : ∀ i ∈ visits tr, i ∈ rows :=
    fun i h => List.mem_flatMap.mpr ⟨_,List.mem_finRange _,listed m level i h⟩
  obtain ⟨v,replayed,indices,record⟩ := ran.in_table rows inside
  have valid := (checkStep_eq_some_iff ..).mp replayed
  have short : depth v < m := by rwa [←indices,depth_map] at fuel
  have computed := explore_from unchanged [] env _ (unchanged_iff.mpr valid) short
  refine List.mem_filterMap.mpr ⟨(v,t),computed,Option.bind_eq_some_iff.mpr ⟨_,record,?_⟩⟩
  dsimp only
  rw [indices,ite_eq_left (checked m verifyAt)]

theorem answers_iff (data : List (Offer notationLanguage R)) :
    (∃ n, (w,t,data) ∈ answers notationLanguage R env judge Γ a b s n) ↔
    ∃ tr : TypedOccurrences.WithTyping.Trace env l (sites notationLanguage R) T Γ a b s w t,
      (visits tr).map Visit.offer = data := by
  constructor
  · rintro ⟨n,h⟩
    exact sound notationLanguage R env judge Γ a b s w t h
  · rintro ⟨tr,rfl⟩
    obtain ⟨n,h⟩ := complete notationLanguage R env judge Γ a b s w t tr
    exact ⟨n,h n le_rfl⟩

#print axioms verify_iff
#print axioms answers_iff

end Mettapedia.GSLT.Compilation.Correctness.ResolvedCollections
