module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementLeaves

/-!
# A reversible presentation of a proof with explicit cuts

Open each outer transitivity into its two subproofs. All other
inference labels keep their checked children. One receiver command
can therefore require several native comparisons, yet a second
interpretation still sees exactly the original command and key.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Equality

def separate (x y : Pattern) : Proof → Shape × Word
  | .infer (.trans z) [l,r] =>
    let a := separate x z l
    let b := separate z y r
    (.cut a.1 b.1,a.2 ++ b.2)
  | p => (.leaf,[.convert x y p])

theorem parsed (x y : Pattern) (p : Proof) :
    (separate x y p).1.Spells x y p (separate x y p).2 := by
  fun_induction separate
  · exact .compose (by assumption) (by assumption)
  · exact .one ..

def send (c : Claim) := separate c.left c.right c.proof
def receive (e : Shape × Word) := e.1.decode e.2

theorem round_trip (c : Claim) : receive (send c) = some c :=
  Shape.decoded.mpr (parsed ..)

theorem faithful : Function.Injective send := by
  intro u v eq
  exact Option.some.inj ((round_trip u).symm.trans ((congrArg receive eq).trans (round_trip v)))

def Valid (A : Stage) (c : Claim) :=
  c.proof.verify A.provider A.definition (.conv c.left c.right) = true

/-- A malformed cut, a stale leaf or a wrong proof rejects the
receipt. It is not enough for some grouping of the leaves to work. -/
theorem reading {a : Claim} {s : Shape} {xs : Word} (ok : s.decode xs = some a) (A : Stage) :
    Valid A a ↔ Checked A a.left a.right xs := Shape.verify A (Shape.decoded.mp ok)

theorem complete (A : Stage) (a : Claim) : Valid A a ↔ Checked A a.left a.right (send a).2 :=
  reading (round_trip a) A

/-- A cut can be checked against a specific proof even when the
supplied word is not the canonical decomposition of that proof. -/
def recognizes (wanted : Claim) (shape : Shape) (xs : Word) : Prop :=
  shape.decode xs = some wanted

local instance : DecidableEq Proof := Ordered.Native.Copying.Converting.proofEq
instance : DecidableEq Claim
  | ⟨_,_,_⟩,⟨_,_,_⟩ => decidable_of_iff _ (eq_iff_iff.mp (Claim.mk.injEq ..)).symm

instance (c : Claim) (s : Shape) (xs : Word) : Decidable (recognizes c s xs) :=
  inferInstanceAs (Decidable (s.decode xs = some c))

theorem supplied {a : Claim} {s : Shape} {xs : Word} (ok : recognizes a s xs) :
    Valid A a ↔ Checked A a.left a.right xs := reading ok A

end Equality

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
