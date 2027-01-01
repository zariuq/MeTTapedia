module

public import Mettapedia.GSLT.Compilation.Reachability.NormalForms
public import Mettapedia.GSLT.Compilation.BottomUp.ReferenceLimits

/-!
# Finding a particular result in an infinite graph

A normal form needs a finite path and evidence that its last state
cannot move. The earlier moves only need positive witnesses. Neither
termination of other branches nor decidability of absence at every
other state is needed. The bound on visits can depend on the bound
used to read the rules.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Reachability

open Mettapedia.OSLF.MeTTaIL
open Syntax
open Engine (RelationEnv)
open Mettapedia.OSLF.NativeTypes.GeneratedLogic
open Mettapedia.GSLT.Compilation.Correctness
open BottomUp.ReferenceSearch (Row Search)

open Control.FairOccurrenceEnumeration
open Relation

namespace Catalogue

universe u

variable {K : Type u} {env : RelationEnv} {L : LanguageDef.Source} {q : EquationReading}
  (C : Catalogue env L K q) {s t : Pattern}

/-- Every true move appears at all sufficiently large local budgets.
Only the actual spelling used by a witness needs to be available. -/
theorem enumerates (shown : ∀ s, IsState s → s ∈ (C.showClass (C.key s)).targets) (i : K) :
    Enumerates (fun b => (C.next b .any i).targets) (C.move .any i) := by
  constructor
  · intro b j hit
    exact (C.valid b .any i).sound j hit
  · rintro j ⟨s,t,source,key,state,ht,r,c,w,placed,hr,valid,hc,after,_⟩
    have eq := (placed_iff rfl).mp placed
    have here : C.key r = i := ((C.same state hr).mpr eq).symm.trans source
    have slot := shown r hr
    rw [here] at slot
    obtain ⟨a,later⟩ := (ScopedSearch.eventual_step env L [] (s := r) (w := w) (t := c)).mp valid
    refine ⟨a,fun b hb => mem_collect.mpr ⟨r,slot,?_⟩⟩
    exact List.mem_map.mpr ⟨(w,c),List.mem_filter.mpr ⟨later b hb,
      Bool.and_eq_true_iff.mpr ⟨rfl,isStateBool_of_isState hc⟩⟩,((C.same hc ht).mpr after).trans key⟩

private theorem together {p : Pattern → ℕ → Prop} (xs : List Pattern)
    (each : ∀ x ∈ xs, ∃ n, ∀ b ≥ n, p x b) : ∃ n, ∀ b ≥ n, ∀ x ∈ xs, p x b := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨a,head⟩ := each x List.mem_cons_self
    obtain ⟨c,tail⟩ := ih (fun y h => each y (List.mem_cons_of_mem _ h))
    refine ⟨max a c,fun b hb y mem => ?_⟩
    rcases List.mem_cons.mp mem with rfl | rest
    · exact head b (by omega)
    · exact tail b (by omega) y rest

/-- Only the terminal class needs all of its local checks to settle. -/
theorem ready {i : K} (closed : (C.showClass i).complete = true)
    (localChecks : ∀ p ∈ (C.showClass i).targets,
      ∃ n, ∀ b ≥ n, ScopedSearch.completeAt env L b p [] = true) :
    ∃ n, ∀ b ≥ n, (C.next b .any i).complete = true := by
  obtain ⟨a,later⟩ := together _ localChecks
  exact ⟨a,fun b hb => full_collect.mpr ⟨closed,later b hb⟩⟩

/-- Every reachable key names a real state, even in a catalogue whose
key type has unused inhabitants. -/
theorem reachable_key (source : IsState s) (i : K) :
    ReflTransGen (C.move .any) (C.key s) i ↔
      ∃ t, IsState t ∧ C.key t = i ∧
        (referenceStructure env L {equations := q}).sat Env.closed (reachFormula [t]) s := by
  constructor
  · intro path
    have named : ∃ t, IsState t ∧ C.key t = i := by
      cases path with
      | refl => exact ⟨s,source,rfl⟩
      | tail _ e =>
        obtain ⟨_,t,_,h,step⟩ := e
        exact ⟨t,step.2.1,h⟩
    obtain ⟨t,ht,rfl⟩ := named
    exact ⟨t,ht,rfl,(C.path_iff source ht).mp path⟩
  · rintro ⟨t,ht,rfl,reaches⟩
    exact (C.path_iff source ht).mpr reaches

variable [DecidableEq K]

/-- An exact criterion on the reachable fragment. The visit allowance
must cover every reachable class. The rule allowance must settle every
such class. An infinite loop may need just one visit. -/
theorem completion (source : IsState s) (budget visits : ℕ) (runnable : Bool) :
    status (C.evaluate budget visits s) runnable = .complete ↔
      (∃ keys : List K, keys.length ≤ visits ∧ ∀ t, IsState t →
        (referenceStructure env L {equations := q}).sat Env.closed (reachFormula [t]) s →
        C.key t ∈ keys) ∧
      ∀ t, IsState t →
        (referenceStructure env L {equations := q}).sat Env.closed (reachFormula [t]) s →
        (C.next budget .any (C.key t)).complete = true := by
  rw [complete_iff, evaluate, Search.finish_iff_cover (C.valid budget .any)]
  constructor
  · rintro ⟨⟨xs,le,all⟩,settles⟩
    exact ⟨⟨xs,le,fun t h path => all _ ((C.path_iff source h).mpr path)⟩,
      fun t h path => settles _ ((C.path_iff source h).mpr path)⟩
  · rintro ⟨⟨xs,le,all⟩,settles⟩
    refine ⟨⟨xs,le,?_⟩,?_⟩
    · intro i path
      obtain ⟨t,h,rfl,yes⟩ := (C.reachable_key source i).mp path
      exact all t h yes
    · intro i path
      obtain ⟨t,h,rfl,yes⟩ := (C.reachable_key source i).mp path
      exact settles t h yes

/-- At every sufficiently large local budget there is a number of
visits after which the answer remains present. This is compatible
with a growing number of other states in the queue. -/
theorem eventual (source : IsState s) (target : IsState t)
    (shown : ∀ x, IsState x → x ∈ (C.showClass (C.key x)).targets)
    (closed : (C.showClass (C.key t)).complete = true)
    (localChecks : ∀ p ∈ (C.showClass (C.key t)).targets,
      ∃ n, ∀ b ≥ n, ScopedSearch.completeAt env L b p [] = true) :
    (referenceStructure env L {equations := q}).sat Env.closed (normalForm t) s ↔
      ∃ a, ∀ b ≥ a, ∃ k, ∀ n ≥ k, C.key t ∈ (C.evaluate b n s).forms := by
  constructor
  · intro yes
    obtain ⟨reach,stop⟩ := (C.sat_normalForm source target).mp yes
    have path := (C.path_iff source target).mpr reach
    have quiet := (C.quiet_iff target).mpr stop
    let edges := fun b i => (C.next b .any i).targets
    obtain ⟨m,hit⟩ := (endpoints_enumerate (next := edges) (C.enumerates shown) (C.key s)).complete _ path
    obtain ⟨d,final⟩ := C.ready closed localChecks
    refine ⟨max m d,fun b hb => ?_⟩
    have empty : (C.next b .any (C.key t)).targets = [] :=
      List.eq_nil_iff_forall_not_mem.mpr fun j member =>
        quiet ⟨j,(C.valid b .any _).sound j member⟩
    obtain ⟨depth,_,atLayer⟩ := List.mem_flatMap.mp (hit b (by omega))
    have atDepth := (mem_layer_iff (step := fun i j => j ∈ (edges b i))
      (edges b) (fun _ _ => Iff.rfl) [C.key s] depth (C.key t)).mp atLayer
    obtain ⟨k,seen⟩ := Search.at_depth (C.valid b .any) atDepth
    exact ⟨k,fun n hn => Search.mem_forms.mpr
      ⟨_, Search.retained _ seen hn, final b (by omega),empty⟩⟩
  · rintro ⟨a,found⟩
    obtain ⟨k,seen⟩ := found a le_rfl
    exact C.establishes source target (seen k le_rfl)

end Catalogue
end Mettapedia.GSLT.Compilation.Reachability
