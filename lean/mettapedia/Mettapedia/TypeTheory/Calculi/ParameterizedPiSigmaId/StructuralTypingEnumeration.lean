module

public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.StructuralConversionEnumeration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.FormationSensitiveElaboration

/-!
# Enumerating evidence for dependent typing and telescope formation

Formation is explicit in the proof of every introduction. A constant
takes a proof at the empty context, a body at a binder uses the larger
scope and every conversion cites its own finite derivation. The same
enumeration covers arbitrary families of conversion codes at each
scope, independently of any inference procedure.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration

open Mettapedia.Computability.PrefixEnumeration
open StructuralTypingReplay (Code ContextCode)
open FormationSensitiveElaboration (Submission)

variable {H : Type} {C : Nat → Type} (heads : Enumeration H)
  (conversions : ∀ n, Enumeration (C n))

def typings (d n : Nat) (child : ∀ k, Reader (Code H C k)) :
    List (Reader (Code H C n)) :=
  [value Code.headType,
   value Code.var,
   value Code.const ⋆ heads.read d ⋆ child 0,
   value Code.piForm ⋆ heads.read d ⋆ heads.read d ⋆ child n ⋆ child (n+1),
   value Code.sigmaForm ⋆ heads.read d ⋆ heads.read d ⋆ child n ⋆ child (n+1),
   value Code.lamIntro ⋆ heads.read d ⋆ child n ⋆ child (n+1),
   value Code.appElim ⋆ (terms heads n).read d ⋆ (terms heads (n+1)).read d ⋆ child n ⋆ child n,
   value Code.pairIntro ⋆ heads.read d ⋆ child n ⋆ child n ⋆ child n,
   value Code.fstElim ⋆ (terms heads (n+1)).read d ⋆ child n,
   value Code.sndElim ⋆ (terms heads n).read d ⋆ (terms heads (n+1)).read d ⋆ child n,
   value Code.idForm ⋆ heads.read d ⋆ child n ⋆ child n ⋆ child n,
   value Code.reflIntro ⋆ (terms heads n).read d ⋆ child n,
   value Code.cumul ⋆ heads.read d ⋆ child n,
   value Code.convert ⋆ (terms heads n).read d ⋆ heads.read d ⋆ child n ⋆ child n ⋆ (conversions n).read d]

def proofsAt : Nat → ∀ n, Reader (Code H C n)
  | 0,_,_ => none
  | d+1,n,word => branch (typings heads conversions d n (proofsAt d)) word

abbrev proofFamily (n : Nat) : Family (Code H C n) := fun d => proofsAt heads conversions d n

theorem typing_branch (n d : Nat) :
    proofFamily heads conversions n (d+1) =
      branch (typings heads conversions d n (proofsAt heads conversions d)) := rfl

def proofs (n : Nat) : Enumeration (Code H C n) where
  read := proofFamily heads conversions n
  complete k := by
    induction k with
    | headType => exact offers.select (typing_branch heads conversions _) 0 (offers.single _)
    | var => exact offers.select (typing_branch heads conversions _) 1 (offers.single _)
    | const x1 _ h2 =>
      exact offers.select (typing_branch heads conversions _) 2 (((offers.single _).app (heads.complete x1)).app h2)
    | piForm x1 x2 _ _ h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 3 (((((offers.single _).app (heads.complete x1)).app (heads.complete x2)).app h3).app h4)
    | sigmaForm x1 x2 _ _ h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 4 (((((offers.single _).app (heads.complete x1)).app (heads.complete x2)).app h3).app h4)
    | lamIntro x1 _ _ h2 h3 =>
      exact offers.select (typing_branch heads conversions _) 5 ((((offers.single _).app (heads.complete x1)).app h2).app h3)
    | appElim x1 x2 _ _ h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 6 (((((offers.single _).app ((terms heads _).complete x1)).app ((terms heads (_+1)).complete x2)).app h3).app h4)
    | pairIntro x1 _ _ _ h2 h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 7 (((((offers.single _).app (heads.complete x1)).app h2).app h3).app h4)
    | fstElim x1 _ h2 =>
      exact offers.select (typing_branch heads conversions _) 8 (((offers.single _).app ((terms heads (_+1)).complete x1)).app h2)
    | sndElim x1 x2 _ h3 =>
      exact offers.select (typing_branch heads conversions _) 9 ((((offers.single _).app ((terms heads _).complete x1)).app ((terms heads (_+1)).complete x2)).app h3)
    | idForm x1 _ _ _ h2 h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 10 (((((offers.single _).app (heads.complete x1)).app h2).app h3).app h4)
    | reflIntro x1 _ h2 =>
      exact offers.select (typing_branch heads conversions _) 11 (((offers.single _).app ((terms heads _).complete x1)).app h2)
    | cumul x1 _ h2 =>
      exact offers.select (typing_branch heads conversions _) 12 (((offers.single _).app (heads.complete x1)).app h2)
    | convert x1 x2 _ _ x5 h3 h4 =>
      exact offers.select (typing_branch heads conversions _) 13 ((((((offers.single _).app ((terms heads _).complete x1)).app (heads.complete x2)).app h3).app h4).app ((conversions _).complete x5))

def telescopes : ∀ n, Enumeration (ContextCode H C n)
  | 0 => Enumeration.singleton .nil (by intro x; cases x; rfl)
  | n+1 =>
    ((telescopes n).product (heads.product (proofs heads conversions n))).image
      (fun p => .snoc p.1 p.2.1 p.2.2)
      (by intro x; cases x with | snoc prior level proof => exact ⟨(prior,level,proof),rfl⟩)

def submissions {R : Nat → Type} (roots : ∀ n, Enumeration (R n)) (n : Nat) :
    Enumeration (Submission H R n) :=
  let paths := Presentation.Enumeration.conversions heads roots
  ((telescopes heads paths n).product (proofs heads paths n)).image
    (fun p => ⟨p.1,p.2⟩) (fun u => ⟨(u.context,u.term),rfl⟩)

#print axioms proofs
#print axioms telescopes
#print axioms submissions

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration
