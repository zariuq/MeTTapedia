module

public import Mettapedia.Languages.MeTTa.PeTTa.ClauseHeadFrameControls
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaFrameAlignmentReference
public import Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaOpenedBranchComparison

/-! # The independent reference and the incremental checker on nested, resumed calls -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaNestedFrameControls
open Mettapedia.Logic.LP
open Mettapedia.Languages.MeTTa.PeTTa
open IntrinsicTypeFacts (TypeTerm signature named)
open ClauseHeadEvidenceControls (World)
open ClauseHeadFrameControls
open ClauseHeadFrameAlignment

private theorem toReference (xs ys : List (Packet World)) :
    (scan fixed xs ys).isSome = SpaceTheory.PeTTaFrameAlignmentReference.reference [(40,40)] [] xs ys :=
  SpaceTheory.PeTTaFrameAlignmentReference.differential fixed_known xs ys

theorem independent_allocations : compare? (word 100 8 9) (word 800 17 42) = some true := by
  simp only [compare?,toReference]
  decide +kernel

/-- Swap a private name in just one observed cut. A comparison begun there
from scratch can choose a fresh correspondence, but the original word cannot. -/
def moveVars (x y : Nat) (p : Packet World) : Packet World :=
  {p with terms := {p.terms with fields := IncrementalVariantMatching.act (Equiv.swap x y) p.terms.fields}}

theorem retries_remember :
    (do
      let l ← word 100 8 9
      let r ← word 800 17 42
      let a ← l[9]?
      let b ← r[9]?
      let swap_ := moveVars 801 981 b
      let reparent := {b with lineage := [93,42]}
      let reticket := {b with lineage := [17,94]}
      return [(scan fixed [a] [swap_]).isSome,(scan fixed l (r.set 9 swap_)).isSome,
        (scan fixed [a] [reparent]).isSome,(scan fixed l (r.set 9 reparent)).isSome,
        (scan fixed [a] [reticket]).isSome,(scan fixed l (r.set 9 reticket)).isSome,
        (scan fixed l (r.eraseIdx 9)).isSome]) = some [true,false,true,false,true,false,false] := by
  simp only [toReference]
  decide +kernel

/-- Equal baselines without exposed schema variables carry no identity.
A caller-owned variable or a variable in the observed world still does. -/
theorem interfaces :
    let constant := named "fixed"
    let noNames : Plan := ⟨⟨"f",[],[],[]⟩,.evaluated,[],⟨[],.value constant,[]⟩,.keep (.value constant)⟩
    let ctx := Invocation.mk [] 40 (named "f") [] [] none
    let mk := fun first (ts : List TypeTerm) =>
      ClauseHeadFrameAgreement.body ctx 0 first noNames (Subst.id signature) (Cut.mk "same" ts)
    (scan fixed [mk 0 []] [mk 40 []]).isSome ∧
    !(scan fixed [mk 0 [.var 40]] [mk 40 [.var 42]]).isSome ∧
    !(scan fixed [mk 0 [.var 2,.var 3]] [mk 40 [.var 5,.var 5]]).isSome := by
  simp only [SpaceTheory.PeTTaFrameAlignmentReference.differential fixed_known]
  decide +kernel

/-- Even a name occurring only in the expected destination (or only in a
retained caller value) has an observable binding. It must not be silently
imported as another public spelling, nor may its changed value be ignored. -/
theorem destination_and_retained :
    let k := named "fixed"
    let c : Plan := ⟨⟨"f",[],[],[]⟩,.evaluated,[],⟨[],.value k,[]⟩,.keep (.value k)⟩
    let ctx := Invocation.mk [] 8 (named "f") [] [.var 11] (some (.var 10))
    let packet_ := fun call b => ClauseHeadFrameAgreement.body call 7 3 c b (Cut.mk "same" [])
    let old := packet_ ctx (Subst.id signature)
    (scan fixed [old] [old]).isSome ∧
    !(scan fixed [old] [packet_ {ctx with destination:=none} (Subst.id signature)]).isSome ∧
    !(scan fixed [old] [packet_ ctx (Subst.single 10 k)]).isSome ∧
    !(scan fixed [old] [packet_ ctx (Subst.single 11 k)]).isSome := by
  simp only [PeTTaFrameAlignmentReference.differential fixed_known]
  decide +kernel

/-- The non-observed part of a total permutation is not a new obligation.
A previous swap witnessing 3→5 need not force 5→3 forever. -/
theorem unseen_remains_free :
    PeTTaFrameAlignmentReference.possible [(3,5),(5,7)] = true ∧
    PeTTaFrameAlignmentReference.possible [(3,5),(3,7)] = false ∧
    PeTTaFrameAlignmentReference.possible [(3,5),(7,5)] = false := by decide +kernel

/-- Two generations of one handle are two invocations. Forgetting the
generation makes a return to the old invocation look like entry to a new one. -/
theorem handle_only_loses_invocations :
    let mk := fun ticket => Packet.mk [ticket] (⟨(7,.beforeBody,0),[]⟩ : VariantObservationWord.Item signature _)
    let fresh := [mk (2^32+9),mk (2*2^32+9)]
    let stale := [mk (2^32+9),mk (2^32+9)]
    let erase := fun (pkt : Packet Nat) => {pkt with lineage:=pkt.lineage.map (· % 2^32)}
    (scan fixed fresh stale).isSome = false ∧
    (scan fixed (fresh.map erase) (stale.map erase)).isSome = true := by
  simp only [PeTTaFrameAlignmentReference.differential fixed_known]
  decide +kernel

end Mettapedia.Languages.MeTTa.SpaceTheory.PeTTaNestedFrameControls

