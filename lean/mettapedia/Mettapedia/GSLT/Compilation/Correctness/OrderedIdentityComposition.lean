module

public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityTransport
public import Mettapedia.GSLT.Compilation.Correctness.OrderedIdentityCoherence

/-!
# Successive transports at TagValue

Specialize the open-family comparison to the declared constructor.
The comparison is an identity proof at the last index. It does not
identify either path with an erased pair of endpoints.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation
open Rows (nat zero succ value tag target entry row advance outer outerKey tests good)

open Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId
open TypedEquality.Normalization
open TypedEquality (Equal)

variable {n m : Nat} {Γ : Context n} {x y z p q u : Term n}

def concat (x y z p q : Term n) :=
  Family.concat nat x y z p q

theorem concat_typed (tx : Has Γ x nat) (ty : Has Γ y nat) (tz : Has Γ z nat)
    (first : Has Γ p (.id nat x y)) (second : Has Γ q (.id nat y z)) :
    Has Γ (concat x y z p q) (.id nat x z) :=
  Family.concat_typed natural tx ty tz first second

theorem along_congr (tx : Has Γ x nat) (ty : Has Γ y nat)
    (first : Has Γ p (.id nat x y)) (field : Has Γ u (value x))
    (same : Equal extension Γ p q (.id nat x y)) :
    Equal extension Γ (along x y p u) (along x y q u) (value y) :=
  Family.move_congr natural constructor_type tx ty first field same

def coherence (x y z p q u : Term n) :=
  Family.coherence nat (.const `TagValue) x y z p q u

theorem coherence_typed (tx : Has Γ x nat) (ty : Has Γ y nat) (tz : Has Γ z nat)
    (first : Has Γ p (.id nat x y)) (second : Has Γ q (.id nat y z))
    (field : Has Γ u (value x)) :
    Has Γ (coherence x y z p q u) (.id (value z)
      (along x z (concat x y z p q) u)
      (along y z q (along x y p u))) :=
  Family.coherence_typed natural constructor_type tx ty tz first second field

theorem coherence_subst (σ : Assignment n m) (x y z p q u : Term n) :
    subst σ (coherence x y z p q u) = coherence (subst σ x) (subst σ y) (subst σ z)
      (subst σ p) (subst σ q) (subst σ u) :=
  Family.coherence_subst σ nat (.const `TagValue) x y z p q u

#print axioms concat_typed
#print axioms along_congr
#print axioms coherence_typed
#print axioms coherence_subst

end Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Headers.Transport.Identity
