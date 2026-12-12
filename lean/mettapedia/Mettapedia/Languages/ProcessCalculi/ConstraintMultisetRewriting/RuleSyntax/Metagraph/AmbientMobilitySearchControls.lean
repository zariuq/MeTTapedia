module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearchReplay
import all Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilitySearchReplay
import all Init.Data.String.Basic
import all Init.Data.String.Defs
import all Init.Data.String.Slice
import all Init.Data.String.Substring
import all Init.Data.String.TakeDrop
import all Init.Data.String.Search
import all Init.Data.String.Modify
import all Init.Data.String.Legacy
import all Init.Data.String.Pattern.Basic
import all Init.Data.String.Pattern.String
import all Init.Data.String.Pattern.Char
import all Init.Data.Char.Basic
import all Init.Data.ByteArray.Basic

@[expose] public section

/-!
# Capability, mover, and boundary all count as occurrences

Two equal capabilities, two equal movers, and two equal boundaries
give eight reaction choices. An outward relocation has a different
address action from an inward one.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (canon)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (toProcess)

def idle : Pattern := .apply "AZero" []
def n : Pattern := .fvar "mover"
def m : Pattern := .fvar "dock"
def command (d : Direction) : Pattern := .apply d.capability [m,idle]
def mover (d : Direction) := ambient n (bag [command d,command d])
def sailed (d : Direction) := ambient n (bag [idle,command d])
def receiver := ambient m (bag [])
def loaded := ambient m (bag [mover .outward,mover .outward])
def permit (_ _ _ _ : Pattern) := true
private theorem permit_reorders : Reorderable permit := by
  intro _ _ _ o a b
  exact ⟨rfl,rfl⟩

def inward := [mover .inward,mover .inward,receiver,receiver]
def inwardMixed := [mover .inward,receiver,mover .inward,receiver]
def outward := [loaded,loaded,receiver]
def outwardMixed := [receiver,loaded,loaded]

private theorem inward_perm : inward.Perm inwardMixed :=
  .cons _ (.swap _ _ _)

private theorem outward_perm : outward.Perm outwardMixed :=
  (List.Perm.cons loaded (List.Perm.swap receiver loaded [])).trans (List.Perm.swap receiver loaded [loaded])

theorem entering_counts_caps_and_both_compartments :
    (search permit inward .inward).card = 8 ∧
      (search permit inwardMixed .inward).card = 8 ∧
      (observations permit inward .inward).card = 8 ∧
      observations permit inward .inward = observations permit inwardMixed .inward ∧
      result permit inwardMixed .inward (2,1,1) =
        some (bag [mover .inward,ambient m (bag [sailed .inward]),receiver]) := by
  refine ⟨?_,?_,?_,observations_exact permit permit_reorders inward_perm _,?_⟩ <;> decide +kernel

theorem departing_counts_caps_and_children_inside_the_holder :
    (search permit outward .outward).card = 8 ∧
      (search permit outwardMixed .outward).card = 8 ∧
      (observations permit outward .outward).card = 8 ∧
      observations permit outward .outward = observations permit outwardMixed .outward ∧
      result permit outwardMixed .outward (2,1,1) =
        some (bag [sailed .outward,receiver,loaded,ambient m (bag [mover .outward])]) := by
  refine ⟨?_,?_,?_,observations_exact permit permit_reorders outward_perm _,?_⟩ <;> decide +kernel

theorem permission_to_cross_does_not_authorize_an_invented_site :
    search permit [ambient m (bag [command .inward])] .inward = ∅ ∧
    result permit [ambient m (bag [mover .inward])] .outward (0,0,0) = none ∧
    result permit [ambient (.fvar "other") (bag [mover .outward])] .outward (0,0,0) = none := by
  decide_cbv

theorem different_address_actions :
    relocate (Equiv.swap 0 1) .inward (0,1,3) = (1,0,3) ∧
    relocate (Equiv.swap 0 1) .outward (0,1,3) = (1,1,3) := by
  decide_cbv

def orderGrant (_ parent _ _ : Pattern) := decide (parent = bag outward)

theorem an_outward_grant_can_observe_the_parent_order :
    (search orderGrant outward .outward).card = 8 ∧
      (search orderGrant outwardMixed .outward).card = 0 ∧ ¬ Reorderable orderGrant := by
  refine ⟨by decide_cbv,by decide_cbv,fun lawful => ?_⟩
  have different : orderGrant (bag []) (bag outward) idle idle ≠
    orderGrant (bag []) (bag outwardMixed) idle idle := by decide_cbv
  exact different (lawful outward_perm (bag []) idle idle).2

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Search.Controls

end
