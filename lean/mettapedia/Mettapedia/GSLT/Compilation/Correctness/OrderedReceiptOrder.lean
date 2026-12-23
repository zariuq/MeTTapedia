module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedCopyReceipts

/-!
# The exact conversion and query log of a selected receipt

Separate selection of the original positions from interpretation of
their terms. This determines all receiving visits, answers, displayed
representatives and conversion pairs in order, preserving duplicates.
The erasure to native witnesses is deliberately coarser.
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

variable {I J : Type} (before : I → Nat) (site : I → J) (f : Image) (d : Phase)

def full (f : Image) : Phase := ⟨f,fun _ => Order.once⟩
def select (d : Phase) : Phase := ⟨.identity,d.copies⟩
def selected (w : Receipt I) := d.select.receipt before id w

theorem divided : d.select.comp (full d.image) = d := by
  have eq : (fun i => Order.comp (d.copies i) Order.once) = d.copies :=
    funext fun _ => Order.comp_once _
  exact congrArg (Phase.mk d.image) eq

mutual
theorem full_receipt : ∀ w, (full f).receipt before site w = f.tree site w
  | .rule .. => by
    rw [receipt,Image.tree]
    exact congrArg (Receipt.rule _ _) (full_records 0 _)
  | .fresh .. | .query .. => rfl
  | .call .. => by rw [receipt,Image.tree,full_receipt];rfl
  | .each .. => by rw [receipt,Image.tree,full_records]

theorem full_records : ∀ j ws,
    (full f).records before site Order.once j ws = f.forest site ws
  | _,[] => rfl
  | j,w :: ws => by rw [records,Image.forest,full_receipt,full_records];rfl
end

theorem receipt_id (w : Receipt I) : identity.receipt before id w = w :=
  (full_receipt before id .identity w).trans (Image.tree_id w)

theorem split (w : Receipt I) :
    d.receipt before site w = d.image.tree site (d.selected before w) := by
  have eq := d.select.receipt_comp (full d.image) before before id site (fun _ => rfl) w
  rw [divided,full_receipt] at eq
  exact eq

theorem ports (w : Receipt I) :
    (d.receipt before site w).ports = d.image.ports (d.selected before w).ports := by
  rw [split,Image.port_order]

theorem visits (w : Receipt I) :
    (d.receipt before site w).visits = (d.selected before w).visits.map site := by
  rw [split,Image.visits]

#print axioms receipt_id
#print axioms ports
#print axioms visits

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Ordered.Native.Copying.Phase
