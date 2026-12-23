module

public import Mettapedia.GSLT.Compilation.Correctness.CertifiedPayloadRecovery
public import Mettapedia.GSLT.Compilation.Correctness.DependentLogTransport

/-!
# Matching the cited proof sites at a selected local rank

Checking that two proofs establish the same tuple does not identify
their rule choices. A caller can require that the dependent script
visit precisely the mapped rule and hypothesis positions of the
inference receipt. Direct interpretation preserves this comparison.
The stronger statement about the two dependent logs keeps all moves,
including their arguments and premise requests.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows

open Paths (Mode)
open DependentJudgments (Language Context Call Term Receipts Direct)
open Hosting.Premises.ReturnReplay (Move)

abbrev Label := Nat ⊕ Nat

mutual
def rootSites : Receipt → List Label
  | .hyp i => [.inl i]
  | .rule i _ ds => .inr i :: childSites ds

def childSites : List Receipt → List Label
  | [] => []
  | p :: ps => rootSites p ++ childSites ps
end

variable {m : Mode} {L K : Language} {n : Nat}

def site : Direct.Action L → Option Label
  | .enter (.hypothesis _ _ i) => some (.inl i.val)
  | .enter (.rule i ..) => some (.inr i.val)
  | _ => none

def citations (p : DependentJudgments.Record L) :=
  (p.map Direct.visible).filterMap site

def matchesSites (rule : Nat → Nat) (x : Fact m L n) :=
  decide (citations x.proof = (rootSites x.origin.1.2.receipt).map (Sum.map id rule))

def selectProofs (rule : Nat → Nat) (x : Publication m L K n) : Bool :=
  x.before.all (matchesSites rule)

theorem site_image (d : Direct L K) (send : Nat → Nat)
    (indices : ∀ i, (d.image i).position.val = send i.val) (x : Direct.Action L) :
    site (d.change x) = (site x).map (Sum.map id send) := by
  cases x with
  | enter c =>
    cases c with
    | hypothesis => rfl
    | rule i _ _ _ =>
      change some (Sum.inr (d.image i).position.val : Label) = some (.inr (send i.val))
      rw [indices]
  | _ => rfl

variable {a : Catalog} {ps : List (Record a.mode)} {s : Input L n} {d : Direct L K}
    {fuel : Nat} {Γ : Context n} {src : Receipts L.declarations}
    {dst : Receipts K.declarations} {logs : List (DependentJudgments.Record L)}
    {available : List (Table n)} {x : Publication a.mode L K n}
    (ok : publish a ps s d fuel Γ src dst logs available = some x)
    {k : Key n} {j : Nat} {z : Payload a.mode L K n}
    (read : resolve x k j = some z)

include ok read

theorem visible :
    z.target.proof.map Direct.visible = (z.source.proof.map Direct.visible).map d.change := by
  have issued := (verified ok read).2.2.2.2.2.2.2.2.2.1
  simp only [Direct.transfer,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq] at issued
  obtain ⟨_,_,_,_,_,transferred,_,_,rfl⟩ := issued
  exact d.visible_transport transferred

theorem carried_sites (send : Nat → Nat) (indices : ∀ i, (d.image i).position.val = send i.val) :
    citations z.target.proof = (citations z.source.proof).map (Sum.map id send) := by
  rw [citations,citations,visible ok read,List.filterMap_map,List.map_filterMap]
  exact List.filterMap_congr fun t _ => site_image d send indices t

theorem selected_sites (first next : Nat → Nat)
    (picked : selectProofs first x) (indices : ∀ i, (d.image i).position.val = next i.val) :
    matchesSites first z.source ∧ matchesSites (next ∘ first) z.target := by
  have selected := List.all_eq_true.mp picked z.source
    (List.mem_of_getElem? (resolve_iff.mp read).1)
  refine ⟨selected,?_⟩
  have agree := of_decide_eq_true selected
  have moved := (verified ok read).2.2.2.1
  unfold matchesSites
  rw [carried_sites ok read next indices,agree,moved,List.map_map]
  apply decide_eq_true
  apply List.map_congr_left
  intro t _
  cases t <;> rfl

end Mettapedia.GSLT.Compilation.Correctness.CertifiedStages.Inference.Primitive.TypedRows
