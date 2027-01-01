module

public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasureBounds
public import Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductAdmission

/-!
# Size separations and failure cases for product cursors

A binary factor has two values and two ends. A chain of n such factors
has three input nodes per factor but includes all nonempty prefixes
of the resulting length-n binary strings. An empty set of attachment
points makes a large remaining suffix irrelevant to the requested count.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure.Controls

open Mettapedia.OSLF.PathMap.Trie
open Mettapedia.Machines.Cursor.Polling
open Mettapedia.GSLT.Compilation.BottomUp
open Mettapedia.GSLT.Compilation.AnswerSearch.PortUse
open Mettapedia.OSLF.PathMap.PathAlgebra.ZippyPolling (visit)
open BridgeProductAdmission

def binary : FTrie Unit :=
  .node none [(0,.node (some ()) []),(1,.node (some ()) [])]

theorem leaf_keys : Leaves binary := by
  refine .fork ?_
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  rintro c (rfl|rfl) <;> exact .tip

theorem charges (n : Nat) :
    let s := chain (List.replicate n binary)
    s.work = 3*n ∧ s.values + 2 = 2^(n+1) := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only at ih ⊢
    rw [List.replicate_succ,chain]
    change 3 + _ = _ ∧ 2 + 2 * (chain (List.replicate n binary)).values + 2 = _
    rw [pow_succ 2 (n+1),Nat.mul_succ 3 n]
    omega

theorem visible_size (n : Nat) :
    let pc := (BridgeProductCursorState.mk binary (List.replicate n binary) []).focusedCursor
    (ProductCursor.snapshot pc).entries.length + 2 = 2^(n+2) := by
  intro pc
  rw [← count_exact]
  have h := (charges (n+1)).2
  rw [List.replicate_succ] at h
  change 0 + (chain (binary :: List.replicate n binary)).values + 2 = _
  rwa [Nat.zero_add]

theorem actual_overflow (max n : Nat) (large : max+2 < 2^(n+1)) :
    Bounded.run max (List.replicate n binary) = none := by
  rw [Bounded.exact_chain,Bounded.fit]
  have h := (charges n).2
  exact ite_eq_right (by omega)

theorem irrelevant_overflow (max n : Nat) (large : max+2 < 2^(n+1)) :
    let ts := FTrie.empty :: List.replicate n binary
    Bounded.run max ts = some 0 ∧ Bounded.strict max ts = none := by
  intro ts
  constructor
  · change Bounded.fit max 0 = some 0
    exact ite_eq_left (Nat.zero_le _)
  · cases e : Bounded.strict max ts with
    | none => rfl
    | some k =>
      have bad := ((Bounded.strict_iff ..).mp e).2 _ (List.suffix_cons _ _)
      have h := (charges n).2
      omega

/-- Suffix overflow at 64 bits, with a final result of zero. The
example concerns the general factor algebra, independent of any
surface bound on the number of arguments. -/
theorem word_boundary :
    let ts := FTrie.empty :: List.replicate 64 binary
    Bounded.run (2^64-1) ts = some 0 ∧ Bounded.strict (2^64-1) ts = none :=
  irrelevant_overflow _ _ (by decide)

def oneKey : FTrie Unit := .singleton [0] ()

theorem largest_and_first_excess (n : Nat) :
    (chain (oneKey :: List.replicate n binary)).values + 1 = 2^(n+1) ∧
    (chain (binary :: oneKey :: List.replicate n binary)).values = 2^(n+2) := by
  have h := (charges n).2
  change 1 + 1 * (chain (List.replicate n binary)).values + 1 = _ ∧
    2 + 2 * (1 + 1 * (chain (List.replicate n binary)).values) = _
  rw [pow_succ 2 (n+1)]
  omega

theorem on_the_limit :
    Bounded.run (2^64-1) (oneKey :: List.replicate 63 binary) = some (2^64-1) ∧
    Bounded.run (2^64-1) (binary :: oneKey :: List.replicate 62 binary) = none := by
  have limit := (largest_and_first_excess 63).1
  have excess := (largest_and_first_excess 62).2
  rw [Bounded.exact_chain,Bounded.exact_chain,excess,
    show (chain (oneKey :: List.replicate 63 binary)).values = 2^64-1 by omega]
  exact ⟨ite_eq_left le_rfl,ite_eq_right (by decide)⟩

theorem hidden_by_middle :
    let ts := binary :: FTrie.empty :: List.replicate 64 binary
    Bounded.run (2^64-1) ts = some 2 ∧ Bounded.strict (2^64-1) ts = none := by
  intro ts
  constructor
  · unfold ts
    rw [Bounded.run,word_boundary.1]
    decide
  · unfold ts
    rw [Bounded.strict,word_boundary.2]
    rfl

theorem two_nonempty (d : Need) :
    ¬Preserves (ProductPorts.direct binary binary) (visit (stitched binary binary)) d := by
  rw [admissible leaf_keys rfl]
  decide

theorem epsilon_includes_boundary (d : Need) :
    Preserves (ProductPorts.direct binary (binary.withRootValue ()))
      (visit (stitched binary (binary.withRootValue ()))) d :=
  (admissible leaf_keys rfl _ _).mpr (.inr rfl)

theorem no_partner (d : Need) :
    ¬Preserves (ProductPorts.direct binary .empty) (visit (stitched binary .empty)) d := by
  rw [admissible leaf_keys rfl]
  decide

theorem valueless :
    let t : FTrie Unit := .node none [(0, .node none [])]
    (below t).values = 0 ∧ (below t).ends = 1 ∧ (chain [t,binary]).values = 2 := by decide

/-- Even when the right side is definitely empty, failure on the left
survives. Cancelling an effectful left side would need a further law. -/
theorem absent_side :
    let p : Pull Unit Bool := fun _ => (.failed .incomplete,())
    let q : Pull Unit Bool := fun _ => (.exhausted,())
    Reads (Product.pull p q ()) .all (.outer ()) 1 [] (.failed .incomplete) (.outer ()) ∧
      ¬ ∃ n t, Reads (Product.pull p q ()) .all (.outer ()) n [] .exhausted t := by
  intro p q
  refine ⟨.fault rfl,?_⟩
  rw [Product.empty_right_iff p () (show Reads q .all () 1 [] .exhausted () from .empty rfl)]
  rintro ⟨n,xs,t,h⟩
  have bad := (h.unique (show Reads p .all () 1 [] (.failed .incomplete) () from .fault rfl)).2.2.1
  cases bad

end Mettapedia.Languages.ProcessCalculi.MORK.BridgeProductMeasure.Controls
