module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptPrograms

/-!
# Composition from the sites that actually occur

The intermediate ordinal check only concerns selected occurrences.
A declaration dropped entirely by the first phase has no site
obligation in the second. At positive multiplicity one occurrence
suffices to recover the shared child and its ordinal evidence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

variable {I J R : Type} (d e : Phase) (before : I → Nat) (after : J → Nat)
    (site : I → J) (next : J → R)

abbrev Projects (w : Receipt I) :=
  (d.receipt before site w).witness after = d.tree (w.witness before)

abbrev ProjectsList (k : Order.Counts) (j : Nat) (ws : List (Receipt I)) :=
  Receipt.witnesses after (d.records before site k j ws) =
    d.trees k j (Receipt.witnesses before ws)

theorem split_projection {k : Order.Counts} {j : Nat} {w : Receipt I} {ws : List (Receipt I)}
    (ok : d.ProjectsList before after site k j (w::ws)) :
    (0 < k j → d.Projects before after site w) ∧
      d.ProjectsList before after site k (j+1) ws := by
  rw [ProjectsList,records,Receipt.witnesses,trees,repeated_witness] at ok
  cases h : k j with
  | zero =>
    rw [h] at ok
    exact ⟨fun no => by contradiction,ok⟩
  | succ n =>
    rw [h,List.replicate_succ,List.cons_append,List.replicate_succ,List.cons_append,
      List.cons.injEq] at ok
    obtain ⟨head,tail⟩ := ok
    rw [head] at tail
    exact ⟨fun _ => head,List.append_cancel_left tail⟩

mutual
theorem compose_local : ∀ w, d.Projects before after site w →
    (d.comp e).receipt before (next ∘ site) w =
      e.receipt after next (d.receipt before site w)
  | .rule i bs ws,h => by
    rw [Projects,receipt,Receipt.witness,Receipt.witness,tree,Witness.rule.injEq] at h
    obtain ⟨position,_,children⟩ := h
    rw [receipt,receipt,receipt,position]
    simp only [Function.comp_apply,comp,Image.comp,Plan.values_comp]
    exact congrArg (Receipt.rule _ _)
      (compose_list (d.copies (before i)) (e.copies (d.image.plan.site (before i))) 0 ws children)
  | .fresh ..,_ => by simp only [receipt,comp,Image.comp,Plan.values_comp]
  | .query ..,_ => by
    simp only [receipt,show (d.comp e).image = d.image.comp e.image from rfl,Image.query_comp,
      show (d.image.comp e.image).plan = d.image.plan.comp e.image.plan from rfl,Plan.values_comp]
  | .call _ w ..,h => by
    rw [Projects,receipt,Receipt.witness,Receipt.witness,tree,Witness.premiseStep.injEq] at h
    simp only [receipt,compose_local w h.1,show (d.comp e).image = d.image.comp e.image from rfl,
      Image.passage_comp,show (d.image.comp e.image).plan = d.image.plan.comp e.image.plan from rfl,
      Plan.values_comp]
  | .each ws,h => by
    rw [Projects,receipt,Receipt.witness,Receipt.witness,tree,Witness.forAll.injEq] at h
    rw [receipt,receipt,receipt]
    have eq := compose_list Order.once Order.once 0 ws h
    rw [Order.comp_once] at eq
    exact congrArg Receipt.each eq

theorem compose_list : ∀ (k l : Order.Counts) j ws, d.ProjectsList before after site k j ws →
    (d.comp e).records before (next ∘ site) (Order.comp k l) j ws =
      e.records after next l (Order.rank k j) (d.records before site k j ws)
  | _,_,_,[],_ => rfl
  | k,l,j,w :: ws,h => by
    obtain ⟨head,tail⟩ := d.split_projection before after site h
    rw [records,records,compose_list _ _ _ _ tail,record_repeated,Order.rank]
    by_cases active : 0 < k j
    · rw [compose_local _ (head active)];rfl
    · have zero : k j = 0 := by omega
      simp [Order.comp,Order.span,zero]
end

theorem chosen {k : Order.Counts} {j n : Nat} {ws : List (Receipt I)} {w : Receipt I}
    (ok : d.ProjectsList before after site k j ws) (hit : ws[n]? = some w) (used : 0 < k (j+n)) :
    d.Projects before after site w := by
  induction ws generalizing j n with
  | nil => contradiction
  | cons a ws ih =>
    obtain ⟨head,tail⟩ := d.split_projection before after site ok
    cases n with
    | zero => obtain rfl := Option.some.inj hit; exact head used
    | succ n =>
      rw [show j+n.succ = j+1+n by omega] at used
      exact ih tail (n := n) hit used

#print axioms compose_local
#print axioms chosen

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase
