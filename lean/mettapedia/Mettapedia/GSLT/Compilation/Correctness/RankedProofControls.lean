module

public import Mettapedia.GSLT.Compilation.Correctness.RankedProofReplay
public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveCollisions
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveChoices
import all Mettapedia.GSLT.Compilation.Correctness.CertifiedPrimitiveRecords

/-!
# An order obstruction on verified histories

Three submissions establish the same judgment. The first and third
cite the same path at different supply positions. The middle one
uses a different rewrite to traverse the very same vertices.

Remove the first submission. Then identify the two copies of that
path, leaving just one slot for each kind of proof. Both routes
recover the same typed proofs with the same final positions and
multiplicities. They return those proofs in opposite orders.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Crossing.Order

open Paths (Mode)
open Mettapedia.Machines.Cursor.RankedReplies

def start := [competitor,found,copied]
def middle := [found,copied]
def finish := [competitor,retained]

def merge : Image .modulo .modulo :=
  { Image.identity with position := fun _ i => i - 1 }

def direct := relocateRows another both (Image.identity.comp merge) start finish
def via := along another another both Image.identity merge start middle finish

def rivalRow : Row .modulo := ((out,competitor),0)
def fullRow : Row .modulo := ((out,retained),1)

theorem issued :
    another.rows start = [((out,competitor),0),((out,found),1),((out,copied),2)] ∧
    another.rows middle = [((out,found),0),((out,copied),1)] ∧
    both.rows finish = [rivalRow,fullRow] := by
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

theorem admissible :
    Carries another another Image.identity start ∧
    Carries another both merge middle ∧
    Carries another both (Image.identity.comp merge) start := by
  have one : Linked another both merge competitor := by apply linked_iff.mp; kernel_reflexivity
  have two : Linked another both merge found := by apply linked_iff.mp; kernel_reflexivity
  have three : Linked another both merge copied := by apply linked_iff.mp; kernel_reflexivity
  have all : Carries another both merge start := by
    intro x h
    rcases List.mem_cons.mp h with e|h
    · exact e.symm ▸ one
    rcases List.mem_cons.mp h with e|h
    · exact e.symm ▸ two
    exact (List.mem_singleton.mp h).symm ▸ three
  have self : Carries another another .identity start := by
    intro x h
    obtain ⟨_,yes,_⟩ := (all x h).output
    exact identity.mpr (Option.isSome_of_eq_some yes)
  refine ⟨self,fun x h => all x (List.mem_cons_of_mem _ h),self.factor.mpr ?_⟩
  have eq : start.map Image.identity.send = start :=
    (List.map_congr_left (fun x _ => Image.send_id x)).trans (List.map_id _)
  exact (congrArg (Carries another both merge) eq).mpr all

theorem direct_order : direct = [rivalRow,fullRow] := by
  kernel_reflexivity

theorem via_order : via = [fullRow,rivalRow] := by
  kernel_reflexivity

theorem same_rows : direct.Perm via := by
  rw [direct_order,via_order]
  exact List.Perm.swap _ _ _

theorem different_order : direct ≠ via := by
  rw [direct_order,via_order]
  intro eq
  have atHead := congrArg Prod.snd (List.cons.inj eq).1
  exact Nat.zero_ne_one atHead

theorem positions : via.map Prod.snd = [1,0] ∧ direct.map Prod.snd = [0,1] := by
  rw [via_order,direct_order]
  exact ⟨rfl,rfl⟩

theorem same_multiplicity (k : Key .modulo) :
    counts proofKey direct k = counts proofKey via k :=
  (same_rows.filter _).length_eq

theorem independent_origins :
    merge.send competitor = competitor ∧ merge.send copied = competitor ∧
    merge.send found = retained ∧ competitor ≠ copied := by
  refine ⟨?_,?_,?_,?_⟩
  · kernel_reflexivity
  · kernel_reflexivity
  · kernel_reflexivity
  · decide +kernel

theorem erasure_stale :
    relocateRows old gone Image.identity [original] [competitor] = [] ∧
    old.family.check raw = some out ∧ gone.family.check raw = some out := by
  constructor
  · kernel_reflexivity
  constructor <;> kernel_reflexivity

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.Crossing.Order
