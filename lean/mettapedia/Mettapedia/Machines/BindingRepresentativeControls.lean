module

public import Mettapedia.Machines.BindingRepresentativeOrder

/-!
# Separating examples for binding representatives

The first two fields each bind two variables. Together with 62
other live slots they force the two outer positions to reappear
as indices 64 and 65. The two bodies obtained by compressing these
children separately coincide. Their placements do not.

The unary example proves the cutoff rule through an arbitrary
number of successive abstractions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Delayed.BindingTrees.Representative
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.Languages.ProcessCalculi.GuardedMultisetRewriting
open Thinnings.ContextualPatterns
open SharedTerms (freeAt fieldsFreeAt)
open Mettapedia.Machines.Places

variable {H : Type}

theorem under_many (xs : List Nat) (h : H) (t : Term H) (n d : Nat) :
    compress xs d (Signature.binders h t n) =
      Signature.binders h (compress xs (d+n) t) n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih =>
    rw [Signature.binders,at_node,at_field,ih,Signature.binders,
      show d+1+n = d+n.succ by omega]
    rfl

theorem many_uses (h : H) (t : Term H) (n i : Nat) :
    freeAt (Signature.binders h t n) i = freeAt t (i+n) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Signature.binders,SharedTerms.freeAt_node,SharedTerms.fieldsFreeAt_cons,
      SharedTerms.fieldsFreeAt_nil,Bool.or_false,ih,show i+1+n = i+n.succ by omega]

namespace Controls

theorem deep (h : H) (i n : Nat) :
    Exact 0 (Signature.binders h (.idx (i+n)) n) [i] ∧
    compress [i] 0 (Signature.binders h (.idx (i+n)) n) = Signature.binders h (.idx n) n := by
  constructor
  · refine ⟨List.pairwise_singleton ..,?_⟩
    intro j
    rw [Nat.add_zero,many_uses,List.mem_singleton,SharedTerms.freeAt_idx,decide_eq_true_eq]
    omega
  · rw [under_many,Nat.zero_add,at_index,ite_eq_right (by omega),Nat.add_sub_cancel]
    simp

theorem stays_local (h : H) (xs : List Nat) {i n : Nat} (bound : i < n) :
    compress xs 0 (Signature.binders h (.idx i) n) = Signature.binders h (.idx i) n := by
  rw [under_many,Nat.zero_add,at_index,ite_eq_left bound]

theorem deep_pair :
    compress [257] 0 (Signature.binders () (.idx 4353) 4096) =
      Signature.binders () (.idx 4096) 4096 ∧
    compress [257] 0 (Signature.binders () (.idx 4095) 4096) =
      Signature.binders () (.idx 4095) 4096 :=
  ⟨(deep () 257 4096).2,stays_local _ _ (by decide)⟩

def lower : Nat → Fields Unit
  | 0 => .nil
  | n+1 => .cons 0 (.idx n) (lower n)

def operands (d n : Nat) (swap : Bool) : Fields Unit :=
  let a := Term.idx (Head := Unit) (d+n)
  let b := Term.idx (Head := Unit) (d+(n+1))
  .cons d (if swap then b else a) (.cons d (if swap then a else b) (lower n))

def parent (d n : Nat) (swap : Bool) : Term Unit := .node () (operands d n swap)

theorem low (n i : Nat) : fieldsFreeAt (lower n) i = true ↔ i < n := by
  induction n with
  | zero => simp [lower]
  | succ n ih =>
    rw [lower,SharedTerms.fieldsFreeAt_cons,Bool.or_eq_true,ih,
      SharedTerms.freeAt_idx,decide_eq_true_eq]
    omega

theorem full (d n : Nat) (swap : Bool) :
    Exact 0 (parent d n swap) (List.range (n+2)) := by
  refine ⟨List.pairwise_lt_range,fun i => ?_⟩
  cases swap <;>
    simp only [parent,operands,ite_true,Bool.false_eq_true,ite_false,List.mem_range,
      SharedTerms.freeAt_node,SharedTerms.fieldsFreeAt_cons,Bool.or_eq_true,
      SharedTerms.freeAt_idx,decide_eq_true_eq,low] <;> omega

theorem signature (d n : Nat) (swap : Bool) :
    Term.conforms (fun _ => d :: d :: List.replicate n 0) (parent d n swap) = true := by
  let sig : Unit → List Nat := fun _ => d :: d :: List.replicate n 0
  have rest (m : Nat) : Term.Fields.conforms sig (List.replicate m 0) (lower m) = true := by
    induction m with
    | zero => rfl
    | succ m ih => simp [lower,List.replicate_succ,Term.Fields.conforms,ih]
  cases swap <;> simpa [parent,operands,sig,Term.conforms,Term.Fields.conforms] using rest n

theorem distinct (d n : Nat) :
    compress (List.range (n+2)) 0 (parent d n false) ≠
      compress (List.range (n+2)) 0 (parent d n true) := by
  rw [dense_fixed (full d n false),dense_fixed (full d n true)]
  simp [parent,operands]

/-- Exactly the two entries exchanged by the edit determine whether
the results agree. The two lifted terms may themselves be open. -/
theorem exchanged (d n : Nat) (σ : Nat → Term Unit) :
    read 0 σ (parent d n false) = read 0 σ (parent d n true) ↔ σ n = σ (n+1) := by
  have raised (i : Nat) : underBinders d σ (d+i) = Term.lift 0 d (σ i) := by
    rw [underBinders_eq,ite_eq_right (by omega),Nat.add_sub_cancel_left]
  simp only [read,parent,operands,ite_true,Bool.false_eq_true,ite_false,underBinders_zero,
    substitute_node,substitute_fields_cons,Term.substituteMany_idx,raised,Term.node.injEq,
    Fields.cons.injEq,true_and,and_true]
  exact ⟨fun h => SharedTerms.lift_injective 0 d _ _ h.1,fun h => by rw [h]; simp⟩

theorem single (i : Nat) : pack 0 (.idx i : Term H) = ⟨[i],.idx 0⟩ := by
  have live : Exact 0 (.idx i : Term H) [i] := by
    refine ⟨List.pairwise_singleton ..,fun j => ?_⟩
    rw [List.mem_singleton,SharedTerms.freeAt_idx,decide_eq_true_eq]
    omega
  rw [pack,← exact_iff.mp live]
  simp [at_index]

/-- A key retaining the field arities and independently dense bodies
but forgetting the edge positions would accept this swap. -/
def detached (fs : Fields Unit) :=
  (Packed.children fs).map (fun (n,p) => (n,p.body))

theorem detached_collision (d n : Nat) :
    detached (operands d n false) = detached (operands d n true) := by
  simp only [detached,Packed.children,operands,Images.fields,List.map_cons,single,
    ite_true,Bool.false_eq_true,ite_false]

theorem high_indices :
    edge (List.range 64) [64] 2 0 = 64 ∧ edge (List.range 64) [65] 2 0 = 65 ∧
    Exact 0 (parent 2 62 false) (List.range 64) ∧ Exact 0 (parent 2 62 true) (List.range 64) ∧
    detached (operands 2 62 false) = detached (operands 2 62 true) ∧
    compress (List.range 64) 0 (parent 2 62 false) ≠
      compress (List.range 64) 0 (parent 2 62 true) :=
  ⟨by decide +kernel,by decide +kernel,full 2 62 false,full 2 62 true,detached_collision 2 62,distinct 2 62⟩

theorem reassembled (swap : Bool) :
    Packed.assemble 0 () (Packed.children (operands 2 62 swap)) =
      ⟨List.range 64,parent 2 62 swap⟩ := by
  rw [Packed.assemble_children]
  change pack 0 (parent 2 62 swap) = _
  rw [pack,← exact_iff.mp (full 2 62 swap),dense_fixed (full 2 62 swap)]

/-- An empty demand on the source argument array does not
make an outer variable disappear. The assignment has width two. -/
theorem gap (σ : Nat → Term Unit) :
    Plans.image 2 (Plans.prepare 0 (.idx 7)) σ ≠
      Plans.image 0 (Plans.prepare 0 (compress [7] 0 (.idx 7))) σ := by
  have live : Exact 0 (.idx 7 : Term Unit) [7] := by
    refine ⟨List.pairwise_singleton ..,fun i => ?_⟩
    rw [List.mem_singleton,SharedTerms.freeAt_idx,decide_eq_true_eq]
    omega
  intro yes
  have bad := (finite_iff live 2 0 σ σ).mp yes 7 List.mem_cons_self
  simp [Plans.atWidth] at bad

end Controls
end Mettapedia.Machines.Delayed.BindingTrees.Representative
