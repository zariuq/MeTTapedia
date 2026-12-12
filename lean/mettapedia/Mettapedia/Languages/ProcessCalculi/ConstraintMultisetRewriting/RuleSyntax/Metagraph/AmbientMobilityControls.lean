module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobilityPublication

@[expose] public section

/-!
# Capability and compartment occurrences in a nested ambient step

Two equal capabilities do not both disappear. A second equal
compartment outside the receiver is not moved. A different boundary
name cannot satisfy the same selected capability.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Controls

open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern)
open Mettapedia.OSLF.MeTTaIL.CanonicalBags (Same)
open Mettapedia.GSLT.Compilation.Hosting.Nested (Context)
open Mettapedia.GSLT.Compilation.Hosting.Nested.Ambients (AmbientRule toProcess)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open Mettapedia.GSLT.Compilation.Hosting
open RuleDomains RulePositions Publication
open RuleDomains.ClosedValues (ground)

def zero : Pattern := .apply "AZero" []
def n : Pattern := .fvar "mover"
def m : Pattern := .fvar "receiver"
def cap (d : Direction) : Pattern := .apply d.capability [m,zero]
def inner : AmbientWorld := .mk [.fvar "child"] [] []
def childAtom : Pattern := ambient (.fvar "child") (bag [])
def p (d : Direction) : Crossing := ⟨n,m,[cap d],zero,[],[inner],[zero],[]⟩

def scene (d : Direction) : Scene :=
  ⟨[.fvar "alcove"],[zero],[(p d).mover d,(p d).receiver]⟩

def permit (_ _ _ _ : Pattern) := true
def deny (_ _ _ _ : Pattern) := false
def old (d : Direction) := ambient n (bag [cap d,cap d,childAtom])
def sent (d : Direction) := ambient n (bag [zero,cap d,childAtom])
def vacant := ambient m (bag [zero])

theorem exactly_one_capability_and_one_compartment_move :
    localRule (scene .inward) (p .inward) permit .inward (toProcess ((scene .inward).before (p .inward) .inward)) =
      [bag [zero,ambient m (bag [sent .inward,zero]),old .inward,vacant]] ∧
    localRule (scene .outward) (p .outward) permit .outward (toProcess ((scene .outward).before (p .outward) .outward)) =
      [bag [sent .outward,zero,vacant,old .outward,vacant]] :=
  ⟨by decide_cbv,by decide_cbv⟩

theorem wrong_receiver_and_denied_grant_refuse :
    localRule (scene .inward) (p .inward) permit .inward
      (bag [zero,old .inward,ambient (.fvar "wrong") (bag [zero]),vacant]) = [] ∧
    localRule (scene .outward) (p .outward) permit .outward
      (bag [zero,ambient (.fvar "wrong") (bag [zero,old .outward]),vacant]) = [] ∧
    advance .inward m 1 (old .outward) = none ∧
    localRule (scene .inward) (p .inward) deny .inward (toProcess ((scene .inward).before (p .inward) .inward)) = [] :=
  ⟨by decide_cbv,by decide_cbv,by decide_cbv,by decide_cbv⟩

def ctx : Context Pattern :=
  .inside [] [zero] [inner] (.inside [.fvar "hall"] [] [] .hole)

def host (d : Direction) : Store Nat :=
  ⟨{0},fun _ => wire (toProcess (ctx.fill ((scene d).before (p d) d)))⟩

def result (d : Direction) :=
  wire (embed ctx ((scene d).before (p d) d) (localResult (scene d) (p d) d))

def targetProgram (d : Direction) := CollectionPublication.program (localRule (scene d) (p d) permit d)

theorem one_transform_firing_at_depth_two (d : Direction) :
    position ctx = [1,1,0,1] ∧
    Nested.Fires (AmbientRule ∅) (∅ : Set String) (ctx.fill ((scene d).before (p d) d))
      (ctx.fill ((scene d).after (p d) d)) [] ∧
    Same (embed ctx ((scene d).before (p d) d) (localResult (scene d) (p d) d))
      (toProcess (ctx.fill ((scene d).after (p d) d))) ∧
    RuleDomains.Fires (E := CollectionPublication.E) (.parts anywhere (targetProgram d)) ground
      ⟨(),[],(host d).live,(host d).label⟩
      ⟨(),[(wire (toProcess ((scene d).before (p d) d)),wire (toProcess ((scene d).before (p d) d)))],
        (host d).live,Function.update (host d).label 0 (result d)⟩ (fun _ => true) := by
  have permitted : Allowed (scene d) (p d) permit d := by cases d <;> rfl
  have valid : ground.Models (a := ()) (b := ()) () [] := by intro pair hit; cases hit
  obtain ⟨_,_,commit⟩ := publish (scene d) (p d) d ctx permit permitted (host d) 0 (Finset.mem_singleton_self _)
    rfl [] valid (fun _ => true)
  exact ⟨rfl,source_step ∅ ∅ (scene d) (p d) d ctx,readback (scene d) (p d) d ctx,commit rfl⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.AmbientMobility.Controls

end
