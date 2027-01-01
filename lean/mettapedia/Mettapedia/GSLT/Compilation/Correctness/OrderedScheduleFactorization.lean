module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedSchedulePrograms

/-!
# Exact factorization through a particular intermediate program

Local alignment only uses the intermediate proof and the proposed
continuations. It checks every boundary and the coverage of each
premise. Together with the composite certificate it suffices to
recover the second transport. A later selection is pulled back by
rank, even when adjacent obligations have equal terms and witnesses.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

namespace Layout

variable {α β : Type} (k : Nat → Bool) (f : α → β)

theorem origin_aux {j m : Nat} {xs : List α} {y : β}
    (seen : (select k f j xs)[m]? = some y) :
    ∃ (n : Nat), ∃ x, xs[n]? = some x ∧ k (j+n) ∧
      rank k (j+n) = rank k j + m ∧ f x = y := by
  induction xs generalizing j m with
  | nil => contradiction
  | cons x xs ih =>
    rw [select] at seen
    split at seen
    · rename_i h
      cases m with
      | zero => exact ⟨0,x,rfl,h,rfl,Option.some.inj seen⟩
      | succ m =>
        rw [List.getElem?_cons_succ] at seen
        obtain ⟨n,z,atN,yes,idx,eq⟩ := ih seen
        have order : j+(n+1) = j+1+n := by omega
        refine ⟨n+1,z,atN,by rwa [order],?_,eq⟩
        rw [order,idx,rank,ite_eq_left h]
        omega
    · rename_i h
      obtain ⟨n,z,atN,yes,idx,eq⟩ := ih seen
      have order : j+(n+1) = j+1+n := by omega
      refine ⟨n+1,z,atN,by rwa [order],?_,eq⟩
      rw [order,idx,rank,ite_eq_right h,Nat.add_zero]

theorem origin {m : Nat} {xs : List α} {y : β}
    (seen : (select k f 0 xs)[m]? = some y) :
    ∃ (n : Nat), ∃ x, xs[n]? = some x ∧ k n ∧ rank k n = m ∧ f x = y := by
  simpa [rank] using origin_aux k f seen

end Layout

namespace Schedule

inductive Aligned (v : View) (E : RelationEnv) (L : LanguageDef.Source) : Schedule → Call → Prop
  | node {r : Schedule} {c : Call} {i : Nat} {xs : List (List Mark)} :
      panels v E L c = some (i,xs) → r.Fits c →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∃ d ∈ r.phases, d.keep i n) →
      (∀ (n : Nat) ms, xs[n]? = some ms → ∀ a ∈ calls ms,
        Aligned v E L (r.slot i n) a) →
      Aligned v E L r c

variable {v : View} {E F G : RelationEnv} {L K M : LanguageDef.Source} {r s : Schedule}
    {a c : Call} {i n : Nat} {xs : List (List Mark)} {ms : List Mark}
    {k : Layout → List Layout}

theorem Aligned.child (h : Aligned v E L r c) (seen : panels v E L c = some (i,xs))
    (atN : xs[n]? = some ms) (mem : a ∈ calls ms) :
    Aligned v E L (r.slot i n) a := by
  cases h with
  | node hit _ _ more =>
    cases Option.some.inj (hit.symm.trans seen)
    exact more _ _ atN a mem

theorem Sends.aligned (h : Sends v E L F K r c) : Aligned v E L r c := by
  induction h with
  | node seen _ fit total _ ih => exact .node seen fit total ih

theorem Sends.factor_back (first : Sends v E L F K r c)
    (whole : Sends v E L G M (r.extend s k) c)
    (shape : ∀ d ∈ r.phases, Aligned v F K (s.continuation k d) (d.send c)) :
    ∀ d ∈ r.phases, Sends v F K G M (s.continuation k d) (d.send c) := by
  induction first generalizing k with
  | @node r c i xs seen sent _ _ _ ih =>
    intro d part
    cases shape d part with
    | node received fit total _ =>
      cases Option.some.inj (received.symm.trans (sent d part))
      refine .node (sent d part) ?_ fit total ?_
      · intro e he
        have combined := whole.issued seen
          (d := d.comp e) (List.mem_flatMap.mpr ⟨d,part,List.mem_map_of_mem he⟩)
        rw [Layout.send_comp,Layout.deliver_comp] at combined
        exact combined
      · intro m ys got b mem
        obtain ⟨n,ts,atN,keep,rfl,rfl⟩ := Layout.origin _ _ got
        rw [Layout.calls_map] at mem
        obtain ⟨a,hit,rfl⟩ := List.mem_map.mp mem
        have child := whole.child seen atN hit
        rw [extend_slot] at child
        refine ih _ _ atN _ hit child ?_ d (mem_slot.mpr ⟨part,keep⟩)
        intro e he
        obtain ⟨used,yes⟩ := mem_slot.mp he
        have mapped : e.send a ∈ calls (ts.map e.mark) := by
          rw [Layout.calls_map]
          exact List.mem_map_of_mem hit
        exact (shape e used).child (sent e used) (Layout.index _ _ atN yes) mapped

theorem factor (first : Sends v E L F K r c) :
    (∀ a ∈ r.steps c, Sends v F K G M s a) ↔
      Sends v E L G M (r.comp s) c ∧ ∀ a ∈ r.steps c, Aligned v F K s a := by
  constructor
  · intro next
    exact ⟨first.compose next,fun _ hit => (next _ hit).aligned⟩
  · rintro ⟨whole,fit⟩ a mem
    obtain ⟨d,part,rfl⟩ := List.mem_map.mp mem
    exact first.factor_back (k := fun _ => s.phases) whole
      (fun _ hd => fit _ (List.mem_map_of_mem hd)) d part

#print axioms Layout.origin
#print axioms Sends.factor_back
#print axioms factor

end Schedule
end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native
