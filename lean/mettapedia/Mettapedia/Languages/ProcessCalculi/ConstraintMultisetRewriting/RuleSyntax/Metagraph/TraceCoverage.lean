module

public import Mathlib.Data.List.Nodup
public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceAdmission

/-! # Exact coverage by prefix representatives
Every admitted word has a representative in the reduced frontier of the
same depth, with the same future observation. Distinct representatives have
different swap classes, even when they happen to end at the same state. The
finite catalogue contains concrete event labels; it need not contain every
possible future occurrence in a different region. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
open TraceProjections JointRound
variable {I S V : Type} [DecidableEq I] [Hashable I] [LawfulHashable I]
variable {d : Independence I} {fire : S → I → Option S} {obs : S → V} {region : S → Prop}

omit [LawfulHashable I] in
theorem from_catalogue {alphabet : List I} {ps : List (I × I)} {s : S} {k} {n : Node I S}
    (mem : n ∈ levels fire alphabet ps s k) : ∀ i ∈ n.history, i ∈ alphabet := by
  induction k generalizing n with
  | zero =>
    obtain rfl := List.mem_singleton.mp mem
    intro i h; cases h
  | succ k ih =>
    obtain ⟨p,hp,child⟩ := List.mem_flatMap.mp ((included Node.signature {} _).subset mem)
    obtain ⟨i,inside,ht⟩ := List.mem_filterMap.mp child
    obtain ⟨_,_,rfl⟩ := Option.map_eq_some_iff.mp ht
    intro v h; rcases List.mem_cons.mp h with rfl|hs; exact inside; exact ih hp v hs

def classKey (d : Independence I) (alphabet w : List I) := key d alphabet w.reverse

omit [Hashable I] [LawfulHashable I] in
theorem classes (alphabet l r : List I) (left : ∀ i ∈ l, i ∈ alphabet) (right : ∀ i ∈ r, i ∈ alphabet) :
    classKey d alphabet l = classKey d alphabet r ↔ Related d l r := by
  rw [classKey,classKey,key_exact_on _ _ _ (by simpa using left) (by simpa using right)]
  exact ⟨fun h => swaps_of_agreement _ _ ((reverse_agrees d l r).mp (agrees_of_swaps h)),
    fun h => swaps_of_agreement _ _ ((reverse_agrees d l r).mpr (agrees_of_swaps h))⟩

omit [LawfulHashable I] in
theorem covers (law : Licence d fire obs region) (alphabet : List I) (s : S) (insideS : region s)
    (w : List I) (offered : ∀ i ∈ w, i ∈ alphabet) {end_ : S} (done_ : run fire s w = some end_) :
    ∃ n ∈ levels fire alphabet (pairs d alphabet) s w.length,
      n.signature = classKey d alphabet w := by
  induction w using List.reverseRecOn generalizing end_ with
  | nil => exact ⟨_,.head _,rfl⟩
  | append_singleton before i ih =>
    rw [run_append] at done_
    obtain ⟨mid,reach,last⟩ := Option.bind_eq_some_iff.mp done_
    have last' : fire mid i = some end_ := by
      cases he : fire mid i with
      | none => simp [run,he] at last
      | some t => simpa [run,he] using last
    have old : ∀ j ∈ before, j ∈ alphabet := fun j h => offered _ (List.mem_append_left _ h)
    have allowed : i ∈ alphabet := offered _ (by simp)
    obtain ⟨p,seen,kp⟩ := ih old reach
    obtain ⟨_,rp,sig⟩ := well_formed fire seen
    have pk : classKey d alphabet p.history.reverse = classKey d alphabet before := by
      simpa [classKey,registers,pairs,key,sig] using kp
    have perm := (classes alphabet _ _ (by simpa using from_catalogue seen) old).mp pk
    have eq := swap_observation law perm s insideS
    rw [rp,reach] at eq
    have agree := law.predicts (inside law.toObservation insideS _ rp) (inside law.toObservation insideS _ reach) (Option.some.inj eq) i
    rw [last'] at agree
    obtain ⟨next,h,_⟩ := Option.map_eq_some_iff.mp agree
    let child : Node I S := ⟨i::p.history,next,push (pairs d alphabet) i p.signature⟩
    have collected : child ∈ ((levels fire alphabet (pairs d alphabet) s before.length).flatMap
        (extensions fire alphabet (pairs d alphabet))) := List.mem_flatMap.mpr ⟨p,seen,
      List.mem_filterMap.mpr ⟨i,allowed,by simp [h,child]⟩⟩
    have eqKey : child.signature = classKey d alphabet (before++[i]) := by
      change push _ i p.signature = _
      rw [kp]
      simpa [classKey,key,pairs,registers] using push_exact (pairs d alphabet) i before.reverse
    have retained := (keys Node.signature ({} : Std.HashSet (List (List I))) _ child.signature).mpr
      ⟨List.mem_map_of_mem collected,by simp⟩
    obtain ⟨n,ok,same⟩ := List.mem_map.mp retained
    exact ⟨n,by simpa [levels] using ok,same.trans eqKey⟩

theorem exactly_one (law : Licence d fire obs region) (alphabet : List I) (s : S) (insideS : region s)
    (w : List I) (offered : ∀ i ∈ w, i ∈ alphabet) {end_ : S} (done_ : run fire s w = some end_) :
    ∃! n, n ∈ levels fire alphabet (pairs d alphabet) s w.length ∧ Related d n.history.reverse w ∧
      obs n.state = obs end_ := by
  obtain ⟨n,hn,kn⟩ := covers law alphabet s insideS w offered done_
  obtain ⟨_,rn,sn⟩ := well_formed fire hn
  have nodeKey {j : Node I S} (mem : j ∈ levels fire alphabet (pairs d alphabet) s w.length) :
      j.signature = classKey d alphabet j.history.reverse := by
    simpa [classKey,key,pairs,registers] using (well_formed fire mem).2.2
  have trace := (classes alphabet _ _ (by simpa using from_catalogue hn) offered).mp ((nodeKey hn).symm.trans kn)
  have equal := swap_observation law trace s insideS
  rw [rn,done_] at equal
  refine ⟨n,⟨hn,trace,Option.some.inj equal⟩,?_⟩
  rintro m ⟨hm,traceM,_⟩
  have mk := (nodeKey hm).trans ((classes alphabet _ _ (by simpa using from_catalogue hm) offered).mpr traceM)
  exact List.inj_on_of_nodup_map (nonredundant fire alphabet _ s w.length) hm hn (mk.trans kn.symm)

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.TraceFrontiers
