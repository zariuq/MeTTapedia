module

public import Mettapedia.GSLT.Compilation.Correctness.DerivedMovementEvidence

/-!
# Which derivation is meant by a row of equality claims?

A linear receiver checks the leaves in order. A binary bracketing
recovers precisely the conversion proof at the sender. The reader
consumes one prefix and checks each cut before constructing the proof.
No split point or middle term is guessed.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Structural (Event)
open Ordered.Native.Copying.Converting (Proof)

variable {A B C : Stage} {f g : Pattern → Pattern}

namespace Equality

/-- A leaf is a whole conversion certificate. Its proof may itself
contain applications of reflexivity, symmetry or transitivity. -/
structure Claim where
  left : Pattern
  right : Pattern
  proof : Proof

inductive Shape where
  | leaf
  | cut (left right : Shape)
  deriving DecidableEq, Repr

namespace Shape

def leaves : Shape → ℕ
  | .leaf => 1
  | .cut l r => l.leaves + r.leaves

def read : Shape → Word → Option (Claim × Word)
  | .leaf,.convert x y p::rest => some (⟨x,y,p⟩,rest)
  | .leaf,_ => none
  | .cut l r,xs => do
    let (a,ys) ← l.read xs
    let (b,zs) ← r.read ys
    guard (a.right = b.left)
    return (⟨a.left,b.right,.trans a.right a.proof b.proof⟩,zs)

def decode (s : Shape) (xs : Word) : Option Claim := do
  let (a,rest) ← s.read xs
  guard rest.isEmpty
  return a

/-- The presented word is exactly the list of leaves of the specified
proof. A missing command and an explicit reflexive claim differ. -/
inductive Spells : Shape → Pattern → Pattern → Proof → Word → Prop where
  | one (x y : Pattern) (p : Proof) : Spells leaf x y p [.convert x y p]
  | compose {l r : Shape} {x y z : Pattern} {p q : Proof} {xs ys : Word}
      (left : Spells l x y p xs) (right : Spells r y z q ys) :
      Spells (cut l r) x z (.trans y p q) (xs ++ ys)

variable {s : Shape} {x y z : Pattern} {p : Proof} {xs ys : Word}

theorem emit (h : Spells s x y p xs) (rest : Word) :
    s.read (xs ++ rest) = some (⟨x,y,p⟩,rest) := by
  induction h generalizing rest with
  | one => rfl
  | compose _ _ ihL ihR =>
    rw [List.append_assoc,read,ihL]
    simp [ihR]

theorem parse {a : Claim} (ok : s.read xs = some (a,ys)) :
    ∃ front, Spells s a.left a.right a.proof front ∧ front ++ ys = xs := by
  induction s generalizing xs a ys with
  | leaf =>
    rcases xs with _|⟨_|⟨x,y,p⟩,rest⟩ <;> try contradiction
    cases ok
    exact ⟨_,.one ..,rfl⟩
  | cut l r ihL ihR =>
    rw [read] at ok
    obtain ⟨⟨⟨u,v,p⟩,hs⟩,left,tail⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨⟨w,z,q⟩,zs⟩,right,finish⟩ := Option.bind_eq_some_iff.mp tail
    by_cases key : v = w
    · subst w
      simp only [guard,ite_true,pure,bind,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at finish
      obtain ⟨rfl,rfl⟩ := finish
      obtain ⟨bs,one,rfl⟩ := ihL left
      obtain ⟨cs,two,rfl⟩ := ihR right
      exact ⟨_,.compose one two,List.append_assoc ..⟩
    · simp [guard,key] at finish

theorem decoded : s.decode xs = some ⟨x,y,p⟩ ↔ Spells s x y p xs := by
  constructor
  · intro ok
    obtain ⟨⟨c,rest⟩,read,finished⟩ := Option.bind_eq_some_iff.mp ok
    cases rest with
    | cons => contradiction
    | nil =>
      cases finished
      obtain ⟨front,proof,eq⟩ := parse read
      rw [List.append_nil] at eq
      exact eq ▸ proof
  intro h
  have yes := emit h []
  rw [List.append_nil] at yes
  rw [decode,yes]
  rfl

theorem determined {x' y' : Pattern} {q : Proof}
    (l : Spells s x y p xs) (r : Spells s x' y' q xs) :
    x = x' ∧ y = y' ∧ p = q := by
  have yes := Option.some.inj ((decoded.mpr l).symm.trans (decoded.mpr r))
  exact Claim.mk.inj yes

end Shape
end Equality

end Mettapedia.GSLT.Compilation.Correctness.AuthoredStages.Derived.Movement
