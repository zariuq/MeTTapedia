module

public import Mettapedia.Machines.Places.ShiftOrigin
public import Mettapedia.Machines.LiveImageRegions

/-!
# A further shift over a delayed image

The additional shift can be observed independently, one layer at a time.
When it is applied to an opening it acts on the result, including the
selected argument. The child-specific binder arities determine the next
cutoffs. No additional syntax tree is needed to expose the next layer.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement.Raised

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Delayed.BindingTrees Places Binders

variable {V H State : Type}

structure At (V : Type) where
  view : V
  cut : Nat
  amount : Nat

def read (underlying : V → Term H) (p : At V) : Term H :=
  Term.lift p.cut p.amount (underlying p.view)

def move (cut amount : Nat) (layer : Layer (Label H) V) : Layer (Label H) (At V) :=
  match layer.label with
  | .index i => ⟨.index (ShiftOrigin.rise cut amount i), []⟩
  | .node h ds => ⟨.node h ds, (ds.zip layer.children).map fun (d, x) => ⟨x, cut + d, amount⟩⟩

theorem commute (underlying : V → Term H) (cut amount : Nat) (layer : Layer (Label H) V) :
    (move cut amount layer).read (read underlying) =
      (move cut amount (layer.read underlying)).read (read id) := by
  rcases layer with ⟨l, xs⟩
  cases l with
  | index => rfl
  | node h ds =>
    simp only [move, Layer.read]
    congr 1
    induction ds generalizing xs with
    | nil => rfl
    | cons d ds ih =>
      cases xs with
      | nil => rfl
      | cons x xs =>
        simp only [List.map_cons, List.zip_cons_cons, ih]
        rfl

theorem layer_eq (cut amount : Nat) (v : Form H (Term H)) :
    (move cut amount v.outer).read (read id) =
      (shifted amount cut v).read Images.read := by
  cases v with
  | index => rfl
  | op h xs =>
    simp only [move, Form.outer, shifted, descend, Layer.read]
    congr 1
    induction xs with
    | nil => rfl
    | cons p xs ih =>
      rcases p with ⟨_, _⟩
      simp only [List.map_cons, List.zip_cons_cons, ih]
      rfl

variable (M : Machine (Term H) V (Label H))

def expose (p : At V) := move p.cut p.amount (M.expose p.view)

theorem exposed (layout : ∀ t, M.split t = (Images.look t).outer) (p : At V) :
    (expose M p).read (read M.read) = M.split (read M.read p) := by
  rw [expose, commute, M.reveals, layout, layer_eq, Images.shifted_read, layout]
  rfl

def machine (layout : ∀ t, M.split t = (Images.look t).outer) :
    Machine (Term H) (At V) (Label H) where
  split := M.split
  recover := M.recover
  nodes := M.nodes
  size := M.size
  read := read M.read
  expose := expose M
  reveals := exposed M layout
  compare := M.compare
  labels := M.labels
  shared p q := p.amount == q.amount && (p.amount == 0 || p.cut == q.cut) &&
    M.shared p.view q.view
  shortcut := by
    intro p q hit
    simp only [Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true] at hit
    rw [read, read, M.shortcut _ _ hit.2, ← hit.1.1]
    rcases hit.1.2 with zero | same
    · rw [zero, Images.lift_id, Images.lift_id]
    · rw [same]

/-- At the root the argument order is outermost first. -/
def place (t : Term H) (args : Array (Term H)) (cut amount : Nat) :=
  At.mk (SupportShape.openAt t cut args) cut amount

variable [DecidableEq H]

def opening := machine (Images.machine (H := H)) (fun _ => rfl)

theorem materialize (t : Term H) (args : Array (Term H)) (cut amount : Nat) :
    opening.read (place t args cut amount) =
      ShiftOrigin.edit cut amount args.toList.reverse t := by
  change Term.lift cut amount (Images.read (SupportShape.openAt t cut args)) = _
  rw [SupportShape.read_view]
  rfl

theorem agreement (history : History (At (View (Term H))) State)
    (safe : history.hits ⊆ opening.earlyRegion) (s t : Term H) (xs ys : Array (Term H))
    (d k e j : Nat) :
    (∃ limit, opening.attempt history limit limit (place s xs d k) (place t ys e j)) ↔
      ShiftOrigin.edit d k xs.toList.reverse s = ShiftOrigin.edit e j ys.toList.reverse t := by
  rw [Machine.some_budget_iff _ _ safe, materialize, materialize]

/-- A key using only the slot images can be used when the underlying
binding skeletons match, even across a change of position and row. -/
theorem by_support {s t : Term H} (same : SupportShape.shape s = SupportShape.shape t)
    (xs ys : Array (Term H)) (d k e j : Nat) :
    opening.read (place s xs d k) = opening.read (place t ys e j) ↔
      SupportShape.images s (ShiftOrigin.image d k xs.toList.reverse) =
        SupportShape.images t (ShiftOrigin.image e j ys.toList.reverse) := by
  rw [materialize, materialize, ShiftOrigin.edit_key same]

end Mettapedia.Machines.ImageAgreement.Raised
