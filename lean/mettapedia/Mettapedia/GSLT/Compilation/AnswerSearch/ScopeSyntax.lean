module

public import Mettapedia.GSLT.Compilation.AnswerSearch.ScopedDictionary

/-!
# Faithful atoms for higher-order fields

A field carries both its binding depth and its body. The caller chooses
the constructor tags. A signature with one operation may omit the tag.
A numbered signature can use its number and retain the same field
representation. No operation on an object variable uses a host name.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Syntax

open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT (Term Fields)
open Mettapedia.Languages.MeTTa.OSLFCore (Atom)

def numeral (i : Nat) : Atom := .grounded (.int (Int.ofNat i))

theorem numeral_injective {m n} (e : numeral m = numeral n) : m = n := by
  simpa [numeral] using e

variable {K : Type} (head : K → List Atom → List Atom)

mutual
  def encode : Term K → Atom
    | .idx i => numeral i
    | .node k fields => .expression (head k (encodeFields fields))
  def encodeFields : Fields K → List Atom
    | .nil => []
    | .cons n t more => [numeral n, encode t, .expression (encodeFields more)]
end

theorem faithful (unpack : ∀ a b xs ys, head a xs = head b ys → a = b ∧ xs = ys) :
    Function.Injective (encode head) := by
  intro t
  induction t using Term.rec
    (motive_2 := fun fs => ∀ gs, encodeFields head fs = encodeFields head gs → fs = gs) with
  | idx i =>
    intro u e
    cases u with
    | idx j => exact congrArg Term.idx (numeral_injective e)
    | node => cases e
  | node a fs ih =>
    intro u e
    cases u with
    | idx => cases e
    | node b gs =>
      obtain ⟨eq,same⟩ := unpack a b _ _ (Atom.expression.inj e)
      rw [eq,ih _ same]
  | nil => rename_i gs e; cases gs <;> first | rfl | cases e
  | cons n a as child rest =>
    rename_i gs e
    cases gs with
    | nil => cases e
    | cons m b bs =>
      simp only [encodeFields,List.cons.injEq,Atom.expression.injEq,and_true] at e
      rw [numeral_injective e.1,child e.2.1,rest _ e.2.2]

def numbered (index : K → Nat) : Term K → Atom :=
  encode (fun k args => numeral (index k) :: args)

theorem numbered_faithful {index : K → Nat} (inj : Function.Injective index) :
    Function.Injective (numbered index) := by
  apply faithful
  intro a b xs ys e
  obtain ⟨tags,args⟩ := List.cons.inj e
  exact ⟨inj (numeral_injective tags),args⟩

end Mettapedia.GSLT.Compilation.AnswerSearch.Scoped.Syntax
