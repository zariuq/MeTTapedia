module

public import Mettapedia.Languages.MeTTa.Relay.ProofPublication
public import Mettapedia.GSLT.ProofPlans.Derivations
public import Mettapedia.Logic.TierZero.QMetagraph.Library
public import Mettapedia.Logic.TierZero.QMetagraph.Outcomes
public import Mettapedia.Logic.LP.ClausalTableau

/-!
# Concurrent proof refinement examples

Two positions in a verified definition demand the same judgment. The
first and second contributor choose different closed proofs. The edits
are compatible precisely because they fill different positions.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RefinementControls
open Mettapedia.GSLT.ProofPlans Concurrent Fixture
open Mettapedia.GSLT.LanguageDef.CertificateGSLT

abbrev pair : DerivationPlan kernel D := ofOpen (object := kernel) planPair

def left : Edits pair := fun i =>
  match i with
  | ⟨0,_⟩ => some (OpenDerivation.ofClosed dA₁)
  | ⟨1,_⟩ => none

def right : Edits pair := fun i =>
  match i with
  | ⟨0,_⟩ => none
  | ⟨1,_⟩ => some (OpenDerivation.ofClosed dA₂)

theorem compatible : left.Agree right := by
  rintro ⟨i,hi⟩ x y hx hy
  change i < 2 at hi
  match i with
  | 0 => cases hy
  | 1 => cases hx
  | n+2 => omega

theorem same_proof :
    (pair.refine (splice pair left)).refine (splice pair right) =
    (pair.refine (splice pair right)).refine (splice pair left) :=
  order_independent _ _ _ compatible

def witness (n : Nat) : Draft (fun _ : Unit => Nat) := fun _ => some n

theorem inconsistent_witness :
    ¬ ∃ d, Draft.Extends d (witness 3) ∧ Draft.Extends d (witness 7) := by
  rw [Draft.joint_iff]
  intro agree
  exact (by decide : (3 : Nat) ≠ 7) (agree () 3 7 rfl rfl)

open Mettapedia.Machines.ReadOnlyQuery Mettapedia.Machines.ReadOnlySpecialization
open ProofPublication Mettapedia.Machines.SpaceService

/-- A missing revocation is required only when the invitation exists. -/
def permitted : Query Bool :=
  .read (· == 1) fun invitations =>
    if invitations.isEmpty then .pure false
    else .read (· == 2) fun revoked => .pure revoked.isEmpty

def live : Store := ⟨0,0,[1]⟩
def specialized := drive (fun _ => true) (memory live) 2 permitted

theorem unrelated_write_reuses :
    (specialized.tryRun (memory ⟨0,1,[1,3]⟩)).map Observation.answer = some true := by
  decide

theorem revoked_restarts :
    specialized.tryRun (memory ⟨0,1,[1,2]⟩) = none ∧
    (review specialized ⟨0,1,[1,2]⟩).answer = false := by
  constructor <;> rfl

open Mettapedia.Logic.TierZero DeclarationSlice QMetagraph.Library

def catalogue : List Row := [⟨[],[]⟩,⟨[],[]⟩,⟨[0,0],[1]⟩]

theorem signature_and_support :
    blocks catalogue {2} = {0,1,2} ∧ logical catalogue {2} = {0,2} ∧
    grade (fun i => if i = 1 then {7} else ∅) catalogue {2} = (∅ : Finset Nat) := by
  decide

theorem missing_signature :
    accept (fun _ x args => x == args.sum) (fun i => if i = 1 then none else some 0)
      catalogue {2} = false := by decide

end Mettapedia.Languages.MeTTa.Relay.RefinementControls
