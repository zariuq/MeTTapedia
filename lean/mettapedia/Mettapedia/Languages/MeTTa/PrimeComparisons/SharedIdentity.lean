module

public import Mettapedia.TypeTheory.ContextualIdentityTypes
public import Mettapedia.GraphTheory.Representation.InterpretedIncidence
public import Mettapedia.Languages.MeTTa.PrimeComparisons.SharedInstrument

/-!
# Where an interpretation licenses dependent elimination

Use the existing contextual identity eliminator of the full set-families
model. A path at a shared node does not change the original source.
For a given field, we characterize exactly when every motive over that
field can be transported through such a path. This model does not install
equality reflection or uniqueness of identity proofs in any language.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.SharedIdentity

open Mettapedia.GSLT.Core.ContextualLadder
open Mettapedia.TypeTheory.ContextualIdentityTypes
open Mettapedia.GraphTheory.Representation

universe u

variable {T : Type u}

abbrev Path (x y : T) : Type u := (Families.identityFormation.idTy
  (context := PUnit.{u+1}) (fun _ => T) (fun _ => x) (fun _ => y)) PUnit.unit

def introPath (x : T) : Path x x :=
  Families.identityReflexivity.refl (context := PUnit.{u+1}) (type := fun _ => T)
    (fun _ => x) PUnit.unit

def change (P : T → Type u) {x y : T} (p : Path x y) : P x → P y :=
  Families.identityElimination.j
    (context := PUnit.{u+1}) (type := fun _ => T)
    (fun atPath => P atPath.1.1.2 → P atPath.1.2)
    (fun _ value => value) ⟨⟨⟨PUnit.unit,x⟩,y⟩,p⟩

theorem beta (P : T → Type u) (x : T) (v : P x) :
    change P (introPath x) v = v := rfl

variable {X Y : Type u}

/-- The dependent caller supplies a motive and asks to move a witness.
It is not supplied a path between the original records. -/
structure Handles (view : X → Y) (field : X → T) where
  carry : ∀ (P : T → Type u) (x y : X), Path (view x) (view y) → P (field x) → P (field y)
  stays : ∀ (P : T → Type u) (x : X) (v : P (field x)), carry P x x (introPath _) v = v

def viaJ (view : X → Y) (field : X → T)
    (same : ∀ x y, view x = view y → field x = field y) : Handles view field where
  carry P x y p := change P (show Path (field x) (field y) from ⟨⟨same x y p.down.down⟩⟩)
  stays P x v := beta P (field x) v

/-- Necessity tests a family anchored at the first returned field.
Sufficiency uses J, not a rule treating asserted links as raw paths. -/
theorem handles_iff (view : X → Y) (field : X → T) :
    Nonempty (Handles view field) ↔ ∀ x y, view x = view y → field x = field y := by
  constructor
  · rintro ⟨C⟩ x y p
    have result : Path (field x) (field y) :=
      C.carry (Path (field x)) x y ⟨⟨p⟩⟩ (introPath _)
    exact result.down.down
  · exact fun same => ⟨viaJ view field same⟩

open SourceAmalgamation PortIncidence InterpretedIncidence

theorem node_iff {I : Type} {N R E : I → Type}
    (G : ∀ i, Metagraph.Rep (N i) (R i) (E i))
    (L : Links (here Schema) (tables G)) {T : Type} (field : Item N → T) :
    Nonempty (Handles (node G L) field) ↔ Shared G L field :=
  (handles_iff ..).trans (shared_iff ..).symm

section Change

open _root_.CategoryTheory Mettapedia.GSLT.Dynamics.JointInterpretation
variable {I B : Type u} [Category.{u} B] {A : I → Type u} [∀ i, Category.{u} (A i)]
  {K : ∀ i, A i ⥤ B} {X : ∀ i, A i ⥤ Type u}

/-- The database update criterion has a dependent reading. Every
destination-indexed predicate can move along the old identity exactly
when the new archive admits a map fixing the original records. -/
theorem revision_iff (L M : Links K X) :
    (∀ b, Nonempty (Handles (position (b := b) L) (position (b := b) M))) ↔
      Projects L M := by
  simp_rw [handles_iff]
  rw [Projects,SourceCollage.update_iff]
  constructor
  · intro test b p q e
    apply test b p q
    exact Quot.sound (by simpa using Equation.share (L := L) e (𝟙 b))
  · intro valid b p q eq
    have comp : Compatible L (includeSource M) := by
      intro c s t e
      rw [read_inclusion,read_inclusion]
      exact valid c s t e
    have r := (forced_iff L p q).mpr ((eq_iff L p q).mp eq) _ _ comp
    rwa [read_inclusion,read_inclusion] at r

end Change

namespace Controls

open PortIncidence.Controls (copies agree cross_source)
open InterpretedIncidence.Controls (Objects content_shared attribution_not_shared)

theorem scopes :
    Nonempty (Handles (node (N := Objects) copies agree) (fun x => x.2)) ∧
    ¬ Nonempty (Handles (node (N := Objects) copies agree) (fun x => x.1)) :=
  ⟨(node_iff ..).mpr content_shared,mt (node_iff ..).mp attribution_not_shared⟩

def sameNode : Path (node (N := Objects) copies agree ⟨true,false⟩)
    (node copies agree ⟨false,false⟩) := ⟨⟨cross_source⟩⟩

/-- The receiving identity is inhabited, but a demand to originate
at the first contributor cannot follow it to the second. -/
theorem attribution : ¬ Nonempty (Path true false) :=
  fun ⟨p⟩ => Bool.false_ne_true p.down.down.symm

end Controls

open Mettapedia.GSLT.Dynamics.JointInterpretation

theorem first_channel_alone_is_insufficient :
    ¬ ∀ b, Nonempty (Handles (position (b := b) (SharedInstrument.views false))
      (position (common SharedInstrument.views))) := by
  rw [revision_iff]
  exact SourceCollage.no_recovery _ (SharedInstrument.lossy false) SharedInstrument.faithful

end Mettapedia.Languages.MeTTa.PrimeComparisons.SharedIdentity
