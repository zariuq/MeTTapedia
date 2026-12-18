module

public import Mettapedia.Computability.PrefixEnumeration
public import Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation

/-!
# Enumerating the open dependent grammar

Every constructor reads its arguments in their declared scopes.
A variable reads a member of the ambient ordinal. The bodies of
products, sums and lambdas are generated in the extended context.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration

open Mettapedia.Computability.PrefixEnumeration

def strings : Enumeration String :=
  let chars := (Enumeration.encodable Nat).image Char.ofNat
    (fun c => ⟨c.toNat,Char.ofNat_toNat c⟩)
  chars.lists.image String.ofList (fun x => ⟨x.toList,String.ofList_toList⟩)

/-- Take the word before unfolding a recursive choice. A partial
application can then be passed to a branch without building its subtree. -/
def names : Family DeclName
  | 0, _ => none
  | n+1, word => branch [value .anonymous,value Lean.Name.str ⋆ names n ⋆ strings.read n,
      value Lean.Name.num ⋆ names n ⋆ number] word

def declarations : Enumeration DeclName where
  read := names
  complete x := by
    have split (n) : names (n+1) = branch [value .anonymous,
        value Lean.Name.str ⋆ names n ⋆ strings.read n,value Lean.Name.num ⋆ names n ⋆ number] := rfl
    induction x with
    | anonymous => exact offers.select split 0 (offers.single _)
    | str _ s h => exact offers.select split 1 (((offers.single _).app h).app (strings.complete s))
    | num _ i h => exact offers.select split 2 (((offers.single _).app h).app (offers.numbered i))

variable {H : Type} (heads : Enumeration H)

def constructors (depth n : Nat) (child : ∀ k, Reader (Tm H k)) : List (Reader (Tm H n)) :=
  [value Tm.var ⋆ readAs (Fin n),
   value Tm.const ⋆ declarations.read depth,
   value Tm.head ⋆ heads.read depth,
   value Tm.pi ⋆ child n ⋆ child (n+1),
   value Tm.sigma ⋆ child n ⋆ child (n+1),
   value Tm.id ⋆ child n ⋆ child n ⋆ child n,
   value Tm.lam ⋆ child (n+1),
   value Tm.app ⋆ child n ⋆ child n,
   value Tm.pair ⋆ child n ⋆ child n,
   value Tm.fst ⋆ child n,
   value Tm.snd ⋆ child n,
   value Tm.refl ⋆ child n]

def grammar : Nat → ∀ n, Reader (Tm H n)
  | 0,_,_ => none
  | k+1,n,word => branch (constructors heads k n (grammar k)) word

abbrev expressions (n : Nat) : Family (Tm H n) := fun k => grammar heads k n

theorem open_grammar (n k : Nat) :
    expressions heads n (k+1) = branch (constructors heads k n (grammar heads k)) := rfl

def terms (n : Nat) : Enumeration (Tm H n) where
  read := expressions heads n
  complete x := by
    induction x with
    | var i => exact offers.select (open_grammar heads _) 0 ((offers.single _).app (offers.decoded i))
    | const c => exact offers.select (open_grammar heads _) 1 ((offers.single _).app (declarations.complete c))
    | head h => exact offers.select (open_grammar heads _) 2 ((offers.single _).app (heads.complete h))
    | pi _ _ a b => exact offers.select (open_grammar heads _) 3 (((offers.single _).app a).app b)
    | sigma _ _ a b => exact offers.select (open_grammar heads _) 4 (((offers.single _).app a).app b)
    | id _ _ _ a b c => exact offers.select (open_grammar heads _) 5 ((((offers.single _).app a).app b).app c)
    | lam _ b => exact offers.select (open_grammar heads _) 6 ((offers.single _).app b)
    | app _ _ a b => exact offers.select (open_grammar heads _) 7 (((offers.single _).app a).app b)
    | pair _ _ a b => exact offers.select (open_grammar heads _) 8 (((offers.single _).app a).app b)
    | fst _ a => exact offers.select (open_grammar heads _) 9 ((offers.single _).app a)
    | snd _ a => exact offers.select (open_grammar heads _) 10 ((offers.single _).app a)
    | refl _ a => exact offers.select (open_grammar heads _) 11 ((offers.single _).app a)

def contexts : ∀ n, Enumeration (Ctx H n)
  | 0 => Enumeration.singleton .nil (by intro x; cases x; rfl)
  | n+1 => ((contexts n).product (terms heads n)).image (fun p => .snoc p.1 p.2)
      (by intro x; cases x with | snoc Γ a => exact ⟨(Γ,a),rfl⟩)

#print axioms declarations
#print axioms terms
#print axioms contexts

end Mettapedia.TypeTheory.Calculi.ParameterizedPiSigmaId.Presentation.Enumeration
