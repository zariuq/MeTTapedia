module

public import Mettapedia.Languages.Lean.Spec.Versions.StringLibraryControls

/-!
# An admitted polymorphic selector on the byte fields

The selector uses List.rec and Nat.rec. Its open equations are
checked with the equations of the declared families. The resulting
observations are uniform in the string, the position and the default.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open Bytes Core ConstructorLookup
open NatLitArith (litE natE zeroE succE)
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

def atLevel (j : Nat) := Expr.app (.const listName [.zero]) (.bvar j)
def continuation (j : Nat) :=
  Expr.forallE natE (.forallE (.bvar (j+1)) (.bvar (j+2)))
def entryTy := Expr.forallE kind (.forallE (atLevel 0) (continuation 1))

/-- The extra argument is passed unchanged through every recursive
step. Replacing it by the head changes the answer beyond the tail. -/
def entry (changed : Bool) :=
  let motive := Expr.lam (atLevel 1) (continuation 2)
  let base := Expr.lam natE (.lam (.bvar 2) (.bvar 0))
  let following := Expr.lam natE (.lam (.bvar 7)
    (.app (.app (.bvar 4) (.bvar 1)) (.bvar (if changed then 6 else 2))))
  let choose := Expr.appN (.const `Nat.rec [.succ .zero])
    [.lam natE (.bvar 7),.bvar 4,following,.bvar 1]
  let step := Expr.lam (.bvar 1) (.lam (atLevel 2) (.lam (continuation 3)
    (.lam natE (.lam (.bvar 5) choose))))
  let loop := Expr.appN (.const `List.rec [.succ .zero,.zero])
    [.bvar 1,motive,base,step,.bvar 0]
  Expr.lam kind (.lam (atLevel 0) loop)

def program (changed : Bool) : List Event :=
  declarations readers Shape.canonical ++ [.constant (.defnInfo `entry 0 entryTy (entry changed) .safe)]

def target (changed : Bool) := result Theory.empty (program changed)
def operator := Expr.app (.const `entry []) byte

theorem checked (changed : Bool) : replay policy 60 Theory.empty [] (program changed) := by
  cases changed <;> decide +kernel

theorem extended (changed : Bool) : History policy (target changed) :=
  (from_empty (checked changed)).1

theorem laws (changed : Bool) : Complete (target changed) (rulesAfter [] (program changed)) :=
  (from_empty (checked changed)).2

local notation "J" => Derives (target false) 0 _root_.Lean.DefinitionSafety.safe []

theorem selector_laws : Selector (target false) [] operator := by
  refine ⟨?_,⟨?_,?_⟩,?_⟩
  all_goals
    apply Core.typed (fuel := 60) (laws false).laws
    decide +kernel

theorem entry_ready : Bytes.Ready (target false).visible constructors :=
  check_iff.mp (by decide +kernel)

theorem entry_word (s : String) : render (target false) constructors s = some (word s) :=
  render_iff.mpr ⟨Shape.canonical, Shape.present_iff.mp (by decide +kernel), entry_ready,
    some proof, by rfl, rfl⟩

def item (s : String) (i : Nat) (d : UInt8) :=
  query operator (dataField constructors (word s)) (litE i) (byteOf d)

theorem at_position (s : String) (i : Nat) (d : UInt8) :
    J (item s i d) (byteOf ((utf8 s)[i]?.getD d)) byte := by
  have observed : J (item s i d) (answer (utf8 s) i (byteOf d)) byte :=
    position (entry_word s) (by decide +kernel) (by decide +kernel)
      (extended false).valid.hidden selector_laws (entry_ready.byte_revised d) i
  have same : answer (utf8 s) i (byteOf d) = byteOf ((utf8 s)[i]?.getD d) := by
    unfold answer
    cases (utf8 s)[i]? <;> rfl
  rwa [same] at observed

/-- Out of bounds, the selector returns the supplied argument. -/
theorem beyond (s : String) {i : Nat} (past : (utf8 s).length ≤ i) (d : UInt8) :
    J (item s i d) (byteOf d) byte := by
  have h := at_position s i d
  rwa [List.getElem?_eq_none past] at h

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
