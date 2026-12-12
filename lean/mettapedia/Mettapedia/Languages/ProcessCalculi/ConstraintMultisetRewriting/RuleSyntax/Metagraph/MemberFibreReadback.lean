module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres

/-!
# Read relative annotation keys through the existing term paths

For a slotted member the owner step is its slot index. The subsequent
logical path is resolved by the original collection wire, so the
annotation exposes an actual descendant collection. A class-keyed
set uses its canonical owner representative instead; this does not
claim a raw subterm position for an arbitrary set spelling.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres

open Mettapedia.Languages.MeTTa.WeightedAnswerAlgebra (Space)
open Mettapedia.OSLF.MeTTaIL.Syntax (Pattern CollType)
open Mettapedia.OSLF.Framework.RedexPosition (childAt subtermAt)
open Mettapedia.GSLT.Compilation.EvaluationWirePaths (wire)
open CollectionRoutes (Selector)
open CollectionMovement CollectionGradeGeometry WeightedCollectionMoves

theorem LocalKey.live_iff (k : LocalKey) (p : Pattern) :
    k.live p = true ↔ ∃ descended, subtermAt p k.port = some descended ∧
      (memberAt descended k.member).isSome = true := by
  cases h : subtermAt p k.port <;> simp [LocalKey.live,h]

theorem reads_wire {K : Type*} [Zero K] (kind : CollType) (xs : List Pattern) (slot : Nat) (k : LocalKey)
    (slotted : kind ≠ .hashSet) (g : Located K (.collection kind xs none))
    (weighted : k ∈ (g.grades.grade (.slot slot)).2.support) :
    ∃ path nested,
      CollectionWire.resolve (.collection kind xs none) (slot::k.port) = some path ∧
      part? (wire (.collection kind xs none)) path = some (wire nested) ∧
      (memberAt nested k.member).isSome = true := by
  obtain ⟨owner,atOwner,reached⟩ := g.reached (.slot slot) k weighted
  obtain ⟨nested,inside,member⟩ := (k.live_iff owner).mp reached
  have here : xs[slot]? = some owner := by simpa [memberAt,slotted] using atOwner
  have hit : subtermAt (.collection kind xs none) (slot::k.port) = some nested := by
    change xs[slot]?.bind (fun v => subtermAt v k.port) = _
    rw [here]
    exact inside
  obtain ⟨path,route,reads⟩ := CollectionWire.read_exact hit
  exact ⟨path,nested,route,reads,member⟩

variable {K : Type*} [Semiring K]

/-- A member whose incoming carrier is unchanged already licenses the
identity relocation. No descendant needs to be discovered again. -/
theorem fits_same (p : Pattern) (g : Located K p) (owner : MemberId) (value : Pattern)
    (visible : memberAt p owner = some value) :
    fits? value (g.grades.grade owner).2 id = true := by
  apply (fits_exact ..).mpr
  intro k hit
  obtain ⟨v,read,valid⟩ := g.reached owner k hit
  exact (Option.some.inj (read.symm.trans visible)) ▸ valid

theorem delivery_identity (c : K) (w : Bundle K) : (delivery c w id).2 = w.2 :=
  Finsupp.mapDomain_id

noncomputable def descendantMass {p : Pattern} (s : Located K p) : K :=
  mass (mass s.grades.grade).2

/-- Only the owner's coefficient is scaled: total descendant mass is
independent of the rule coefficient and of the key relocation. -/
theorem transfer_descendant_balance {p q : Pattern} (s : Located K p) (t : Located K q)
    (carry : Pattern → Option Pattern) (grant : Pattern → Pattern → Pattern → Pattern → Bool)
    (choose : Selector) (placement : Placement) (c : K) {m : Move}
    (selected : m ∈ moves carry grant p q choose placement) (relocate : LocalKey → LocalKey)
    (ok : fits? (incomingValue q placement m.delivered) (s.grades.grade m.origin).2 relocate = true) :
    let out := transfer s t carry grant choose placement c selected relocate ok
    descendantMass s + descendantMass t = descendantMass out.source + descendantMass out.target := by
  let facts := (moves_exact ..).mp selected
  let pick : Pick := ⟨m.origin,m.selected,m.remaining⟩
  let credit := delivery c (s.grades.grade m.origin) relocate
  have left := congrArg (fun w : Bundle K => mass w.2)
    (discard_balance s pick (take_taken facts.1))
  have right := congrArg (fun w : Bundle K => mass w.2)
    (give_mass t.grades (placed_shape facts.2.2.2) credit)
  simp only [Prod.snd_add,mass_add] at left right
  change descendantMass s = descendantMass (spendLocated s pick (take_taken facts.1)) +
    mass (s.grades.grade m.origin).2 at left
  change mass (mass (give t.grades (placed_shape facts.2.2.2) credit).grade).2 =
    descendantMass t + mass credit.2 at right
  rw [show mass credit.2 = mass (s.grades.grade m.origin).2 from delivery_preserves_child_mass ..] at right
  intro out
  change descendantMass s + descendantMass t =
    descendantMass (spendLocated s pick (take_taken facts.1)) +
      mass (mass (give t.grades (placed_shape facts.2.2.2) credit).grade).2
  rw [left,right]
  ac_rfl

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.MemberWeightFibres
