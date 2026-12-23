module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedReceiptComposition

/-!
# Coverage of recursive receipts under composition

A demand lists the rule and premise ordinals along one branch.
Coverage is required at every quantifier member, including each
repetition. A used branch gives a demand at the actual receiving
ordinals. Pulling that demand back through a second use proves
coverage of the original branch by the composite.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting

open Mettapedia.OSLF.MeTTaIL Syntax Match ReferenceStep
open Engine (RelationEnv)

open TypedConversion (Query Passage Columns Conversion)
open TypedConversion renaming Tree → Receipt
open TypedOccurrences (Sites)
open Receipts (index)
open ConversionReads (Ports)

open OpenTypingSearch (Test)
open OpenTypingSearch.Test (exactTest known)

abbrev Branch := List (Nat × Nat)

variable {I J : Type} {before : I → Nat} {after : J → Nat} {site : I → J}
    {d : Phase} {w : Receipt I} {ps : Branch} {r : Interpretation}

inductive Demand (before : I → Nat) : Receipt I → Branch → Prop
  | here {i : I} {bs : Bindings} {ws : List (Receipt I)} {n : Nat} {w : Receipt I} :
      ws[n]? = some w → Demand before (.rule i bs ws) [(before i,n)]
  | nested {i : I} {bs : Bindings} {ws : List (Receipt I)} {n : Nat} {w : Receipt I}
      {ps : Branch} :
      ws[n]? = some w → Demand before w ps →
        Demand before (.rule i bs ws) ((before i,n)::ps)
  | call {p : TypedConversion.Passage} {w : Receipt I} {ms z : Bindings} {ps : Branch} :
      Demand before w ps → Demand before (.call p w ms z) ps
  | member {ws : List (Receipt I)} {n : Nat} {w : Receipt I} {ps : Branch} :
      ws[n]? = some w → Demand before w ps → Demand before (.each ws) ps

def Uses (d : Phase) (ps : Branch) := ∀ p ∈ ps, 0 < d.copies p.1 p.2

def Covers (before : I → Nat) (r : Interpretation) (w : Receipt I) :=
  ∀ ps, Demand before w ps → ∃ d ∈ r.phases, Uses d ps

theorem active_iff (xs : List Phase) : (!xs.isEmpty) = true ↔ xs ≠ [] := by simp

theorem coverage_list (before : I → Nat) (r : Interpretation) (i : Option Nat)
    (j : Nat) (ws : List (Receipt I)) :
    (sequence before r i j ws).covered ↔
      ∀ (n : Nat) w, ws[n]? = some w →
        (part r (j+n) i).phases ≠ [] ∧ (inside before (part r (j+n) i) w).covered := by
  induction ws generalizing j with
  | nil => simp [sequence,Obligations.empty]
  | cons w ws ih =>
    simp only [sequence,Obligations.append,Bool.and_eq_true,ih,active_iff]
    constructor
    · rintro ⟨yes,head,tail⟩ n t hit
      cases n with
      | zero => obtain rfl := Option.some.inj hit; exact ⟨yes,head⟩
      | succ n =>
        rw [show j+n.succ = j+1+n by omega]
        exact tail n t hit
    · intro all
      have head := all 0 w rfl
      refine ⟨head.1,head.2,?_⟩
      intro n t hit
      rw [show j+1+n = j+n.succ by omega]
      exact all n.succ t hit

theorem coverage_forward (covered : (inside before r w).covered) :
    Covers before r w := by
  intro ps required
  induction required generalizing r with
  | @here i bs ws n w hit =>
    rw [inside,coverage_list] at covered
    obtain ⟨d,hd⟩ := List.exists_mem_of_ne_nil _ (covered n w hit).1
    simp only [Nat.zero_add,part,Interpretation.mem_slot] at hd
    exact ⟨d,hd.1,List.forall_mem_singleton.mpr hd.2⟩
  | @nested i bs ws n w ps hit _ ih =>
    rw [inside,coverage_list] at covered
    obtain ⟨d,part,used⟩ := ih (covered n w hit).2
    simp only [Nat.zero_add,Converting.part,Interpretation.mem_slot] at part
    exact ⟨d,part.1,List.forall_mem_cons.mpr ⟨part.2,used⟩⟩
  | call _ ih =>
    simp only [inside,Obligations.append,Bool.and_eq_true] at covered
    exact ih covered.2.2
  | member hit _ ih =>
    rw [inside,coverage_list] at covered
    exact ih (covered _ _ hit).2

theorem coverage_back {r : Interpretation} {w : Receipt I} (active : r.phases ≠ []) (all : Covers before r w) :
    (inside before r w).covered := by
  cases w with
  | fresh | query => rfl
  | call p w ms z =>
    simp only [inside,Obligations.append,Bool.and_eq_true,span,active_iff,true_and]
    exact ⟨active,coverage_back active (fun _ h => all _ (.call h))⟩
  | rule i bs ws =>
    rw [inside,coverage_list]
    intro n body hit
    obtain ⟨d,part,yes⟩ := all _ (.here hit)
    have used := List.forall_mem_singleton.mp yes
    have nonempty : (r.slot (before i) n).phases ≠ [] :=
      List.ne_nil_of_mem (Interpretation.mem_slot.mpr ⟨part,used⟩)
    rw [Nat.zero_add]
    refine ⟨nonempty,coverage_back nonempty ?_⟩
    intro ps demanded
    obtain ⟨e,he,good⟩ := all _ (.nested hit demanded)
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp good
    exact ⟨e,Interpretation.mem_slot.mpr ⟨he,head⟩,tail⟩
  | each ws =>
    rw [inside,coverage_list]
    intro n body hit
    exact ⟨active,coverage_back active (fun _ h => all _ (.member hit h))⟩
termination_by sizeOf w
decreasing_by
  all_goals subst_vars
  all_goals first | decreasing_tactic | (have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hit);simp_wf;omega)

theorem transfer (demanded : Demand before w ps) (active : Uses d ps)
    (projection : d.Projects before after site w) :
    ∃ qs, Demand after (d.receipt before site w) qs ∧
      ∀ e : Phase, Uses e qs → Uses (d.comp e) ps := by
  induction demanded with
  | @here i bs ws n w hit =>
    rw [Phase.Projects,Phase.receipt,Receipt.witness,Receipt.witness,Phase.tree,
      Witness.rule.injEq] at projection
    have yes : 0 < d.copies (before i) n := active _ List.mem_cons_self
    have first := Order.first yes
    refine ⟨_,.here (d.occurrence before site hit first),?_⟩
    intro e used
    have yes := List.forall_mem_singleton.mp used
    dsimp only at yes
    rw [projection.1] at yes
    exact List.forall_mem_singleton.mpr (Order.used_iff.mpr ⟨_,first,yes⟩)
  | @nested i bs ws n w ps hit more ih =>
    rw [Phase.Projects,Phase.receipt,Receipt.witness,Receipt.witness,Phase.tree,
      Witness.rule.injEq] at projection
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp active
    have child := d.chosen before after site projection.2.2 hit (by rw [Nat.zero_add];exact head)
    obtain ⟨qs,need,pull⟩ := ih tail child
    refine ⟨_,.nested (d.occurrence before site hit (Order.first head)) need,?_⟩
    intro e used
    obtain ⟨yes,later⟩ := List.forall_mem_cons.mp used
    dsimp only at yes
    rw [projection.1] at yes
    exact List.forall_mem_cons.mpr ⟨Order.used_iff.mpr ⟨_,Order.first head,yes⟩,pull _ later⟩
  | call _ ih =>
    rw [Phase.Projects,Phase.receipt,Receipt.witness,Receipt.witness,Phase.tree,
      Witness.premiseStep.injEq] at projection
    obtain ⟨qs,h,pull⟩ := ih active projection.1
    exact ⟨qs,.call h,pull⟩
  | @member ws n w ps hit _ ih =>
    rw [Phase.Projects,Phase.receipt,Receipt.witness,Receipt.witness,Phase.tree,
      Witness.forAll.injEq] at projection
    have child := d.chosen before after site projection hit (Nat.zero_lt_succ _)
    obtain ⟨qs,needed,pull⟩ := ih active child
    have atN : (d.records before site Order.once 0 ws)[n]? = some (d.receipt before site w) := by
      rw [Phase.records_expand,Order.expand_once,List.getElem?_map,hit]
      rfl
    exact ⟨_,.member atN needed,pull⟩

#print axioms coverage_back
#print axioms transfer

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Converting
