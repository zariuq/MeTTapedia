module

public import Mettapedia.Machines.LiveImageRegions
public import Init.Data.List.MapIdx

/-!
# Changing the observation of a suspended image

An observation has a mode at the root. The current label and the
position of a child determine the mode for the child. Two examples
are a depth that changes at each binder and a distinction between
sorts and indices. The comparison still needs only the exposed
label and a list of child views. It does not construct either image.

The law for a change of observation mentions only material syntax,
so the same operation applies to any representation exposing those
layers. Observations can be composed before choosing a representation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ImageAgreement

variable {T L Mode X Y V : Type} {split : T → Layer L T}

def decorate (label : Mode → L → L) (child : Mode → L → Nat → Mode)
    (mode : Mode) (node : Layer L X) : Layer L (Mode × X) :=
  ⟨label mode node.label,
    node.children.mapIdx fun i x => (child mode node.label i,x)⟩

structure Observation (split : T → Layer L T) (Mode : Type) where
  act : Mode → T → T
  label : Mode → L → L
  child : Mode → L → Nat → Mode
  law : ∀ s t, (decorate label child s (split t)).read (fun v => act v.1 v.2) = split (act s t)

namespace Observation

variable (op : Observation split Mode)

def read (underlying : V → T) (v : Mode × V) := op.act v.1 (underlying v.2)

theorem natural (s : Mode) (node : Layer L V) (underlying : V → T) :
    (decorate op.label op.child s node).read (op.read underlying) =
      (decorate op.label op.child s (node.read underlying)).read (op.read id) := by
  simp only [decorate,Layer.read,Layer.mk.injEq,true_and]
  apply List.ext_getElem?
  intro i
  simp only [List.getElem?_map,List.getElem?_mapIdx,Option.map_map]
  rfl

/-- The second observation sees the label produced by the first
one, including when it chooses a child mode. -/
def thenDo (next : Observation split Y) : Observation split (Mode × Y) where
  act s t := next.act s.2 (op.act s.1 t)
  label s l := next.label s.2 (op.label s.1 l)
  child s l i := (op.child s.1 l i,next.child s.2 (op.label s.1 l) i)
  law := by
    intro s t
    rw [← next.law,← op.law]
    simp only [decorate,Layer.read,Layer.mk.injEq,true_and]
    apply List.ext_getElem?
    intro i
    simp only [List.getElem?_map,List.getElem?_mapIdx,Option.map_map]
    rfl

variable (base : Machine T V L) (change : Observation base.split Mode)

def expose (v : Mode × V) := decorate change.label change.child v.1 (base.expose v.2)

theorem revealed (v : Mode × V) :
    (expose base change v).read (change.read base.read) = base.split (change.read base.read v) := by
  rw [expose,natural,base.reveals]
  exact change.law _ _

variable [DecidableEq Mode]

def machine : Machine T (Mode × V) L where
  split := base.split
  recover := base.recover
  nodes := base.nodes
  size := base.size
  read := change.read base.read
  expose := expose base change
  reveals := revealed base change
  compare := base.compare
  labels := base.labels
  shared x y := decide (x.1 = y.1) && base.shared x.2 y.2
  shortcut := by
    intro x y quick
    obtain ⟨mode,share⟩ := Bool.and_eq_true _ _ |>.mp quick
    rw [read,read,of_decide_eq_true mode,base.shortcut _ _ share]

theorem agrees {State : Type} (cache : History (Mode × V) State)
    (safe : cache.hits ⊆ (machine base change).earlyRegion)
    (a b : Mode) (x y : V) :
    (∃ limit, (machine base change).attempt cache limit limit (a,x) (b,y)) ↔
      change.act a (base.read x) = change.act b (base.read y) :=
  (machine base change).some_budget_iff cache safe _ _

end Observation
end Mettapedia.Machines.ImageAgreement
