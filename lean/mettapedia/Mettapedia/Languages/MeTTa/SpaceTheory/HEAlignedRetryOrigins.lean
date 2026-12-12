module

public import Mettapedia.Languages.MeTTa.SpaceTheory.HEEquationRetryCursor
public import Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedEquationPublication

/-! # Independently named native offers at the original call boundary
Check the complete order once. Only private syntax and binding names are
transported; the slot, rank, destination and raw declaration stay literal.
The resulting word can enter the ordinary retained-retry law. -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedRetryOrigins
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.MeTTa.HE
open Spec.Eval Spec.Eval.Steps
open HEAddressedEquationBranch (Call raw)
open Mettapedia.Machines.Cursor
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph
open Publication HEStampedEquationOrigins HEEquationWordAlignment
open HEPinnedEquationCommit (Lookup)
open HEEquationRetryCursor (Invocation Original)

def items (dst : Address Nat) (os : List Offer) : List (Item Nat) := os.map (fun o => (o.slot,dst,o.work))

def proposed (ticket : Lookup) (entry : StampedSnapshots.Reader) (c : Call) (claim : List (Item Nat)) : Invocation :=
  ⟨ticket,entry,c,claim.map (fun (i,_,w) => ⟨i,w⟩)⟩

/-- Only defined ranks are used by an admitted source frontier. The
auxiliary total function is not exported as a lookup API. -/
private def index (es : Entries) (n : Nat) := (es[n]?.map Prod.fst).getD 0

def compare (s : StampedSnapshots.Store Atom) (lookup reported : Lookup) (c : Call) (dst : Address Nat) (extra : List String)
    (prior : History) (seed fuel : Nat) (claim : List (Item Nat)) : Option (Option Moves) :=
  if reported ≠ lookup then some none else
  let es := entries s (StampedSnapshots.start s)
  let keep := extra ++ prior.map Prod.fst
  (HEEquationEmission.captureAtEmission es c keep seed fuel).map fun os =>
    align (HEAlignedEquationPublication.publicNames c extra) prior (items dst os) claim

private theorem captured_items {es c keep seed fuel os} (dst : Address Nat)
    (ok : capture es c keep seed fuel = some os) :
    items dst os = HEEquationWordAlignment.enter (index es) dst (os.map Offer.work) := by
  simp only [items,HEEquationWordAlignment.enter,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro o member
  simp [index,(work_word ok).2 o member]

/-- Admission supplies an original word in the claimant's own spelling,
including a real source for every alternative. In particular a forged
slot cannot become valid by retaining the right number of equal bodies.
This proves agreement with the supplied original; the runtime must still
emit its evidence at the actual call boundary. -/
theorem accepted {s c dst extra prior seed fuel claim ms} (ticket reported : Lookup)
    (ok : compare s ticket reported c dst extra prior seed fuel claim = some (some ms)) :
    reported = ticket ∧ Original s ticket c (proposed reported (StampedSnapshots.start s) c claim) ∧
      (∀ item ∈ claim, item.2.1 = dst) ∧ extendsOn (NameAlignment.perm ms) prior := by
  let es := entries s (StampedSnapshots.start s)
  have same : reported=ticket := by
    by_contra miss; simp [compare,miss] at ok
  subst reported
  simp only [compare,ne_eq,not_true_eq_false,ite_false,HEEquationEmission.capture_exact] at ok
  obtain ⟨os,yes,aligned⟩ := Option.map_eq_some_iff.mp ok
  have source := query_sound (work_word yes).1
  rw [captured_items dst yes] at aligned
  obtain ⟨frontier,equals,names⟩ := HEAlignedEquationPublication.aligned_frontier source aligned
  let ws := claim.map (fun item => item.2.2)
  change claim = HEEquationWordAlignment.enter (index es) dst ws at equals
  have read (item : Item Nat) (mem : item ∈ claim) :
      es[item.2.2.position]? = some (item.1,raw item.2.2) ∧ item.2.1 = dst := by
    have m := mem
    rw [equals] at m
    obtain ⟨w,_,ident⟩ := List.mem_map.mp m
    have actual : item.2.2 ∈ ws := List.mem_map_of_mem mem
    obtain ⟨_,occ⟩ := frontier.occurrence actual
    have stored := occ.stored
    change (es.map Prod.snd)[item.2.2.position]? = some (raw item.2.2) at stored
    rw [List.getElem?_map] at stored
    obtain ⟨⟨slot,atom⟩,at_,val⟩ := Option.map_eq_some_iff.mp stored
    subst item
    simp only at at_ val ⊢
    simp [index,at_,val]
  refine ⟨rfl,⟨rfl,rfl,rfl,?_,?_⟩,fun i m => (read i m).2,names⟩
  · simpa [proposed,List.map_map,Function.comp_def] using frontier
  · intro o mem
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
    exact (read i hi).1

end Mettapedia.Languages.MeTTa.SpaceTheory.HEAlignedRetryOrigins
