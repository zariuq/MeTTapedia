module

public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABTHeadMap
public import Mettapedia.GSLT.LanguageDef.InferenceSupportIndexedABTLowering
public import Mettapedia.OSLF.MeTTaIL.Syntax.OperatorHeads
public import Std.Data.String.ToInt
public import Std.Data.String.ToNat

/-!
# Disjoint operation and value heads on the common binding trees

A grammar can declare both text and a constructor called Tag at the
same sort. Neither arity nor expected sort distinguishes the two.
Reserve a part of the existing escaped head namespace for literal
values. Every authored constructor keeps its usual code. Names, field
depths, binders and collection remainders retain their existing form.

The reader supplies values after lexical conversion. Binary64 payloads
record their bits, including the sign of zero.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Correctness.LiteralHeads

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef.SignatureIndexedABT
open Mettapedia.GSLT.LanguageDef.InferenceSupportIndexedABTLowering (PatternABTHead)

inductive Value where
  | text (s : String)
  | integer (i : Int)
  | boolean (b : Bool)
  | binary64 (bits : UInt64)
  deriving DecidableEq, Repr

def pack (payload : List Char) : String := String.ofList ('$' :: '$' :: '#' :: payload)

def Value.code : Value → String
  | .text s => pack ('s' :: s.toList)
  | .integer i => pack ('i' :: i.repr.toList)
  | .boolean b => pack [if b then 't' else 'f']
  | .binary64 bits => pack ('d' :: bits.toNat.repr.toList)

def payload? : List Char → Option Value
  | 's' :: xs => some (.text (String.ofList xs))
  | 'i' :: xs => (String.ofList xs).toInt?.map .integer
  | ['t'] => some (.boolean true)
  | ['f'] => some (.boolean false)
  | 'd' :: xs => (String.ofList xs).toNat?.map fun n => .binary64 n.toUInt64
  | _ => none

def Value.read? (s : String) : Option Value := do
  let '$' :: '$' :: '#' :: xs := s.toList | none
  let value ← payload? xs
  if value.code = s then some value else none

@[simp] theorem Value.roundtrip (value : Value) : Value.read? value.code = some value := by
  cases value with
  | boolean b => cases b <;> decide
  | binary64 bits =>
      simp only [Value.code, Value.read?, pack, String.toList_ofList, payload?,
        String.ofList_toList, Nat.toNat?_repr]
      simp
  | _ => simp [Value.code, Value.read?, pack, payload?]

def ordinary : PatternABTHead → Bool
  | .apply s => match s.toList with
    | '$' :: '$' :: '#' :: _ => false
    | _ => true
  | _ => true

theorem operation (h : Pattern.Head) : ordinary (.apply h.code) = true := by
  cases h with
  | constructor s =>
    change ordinary (.apply (Pattern.literalHead s)) = true
    unfold Pattern.literalHead
    split
    · simp [ordinary]
    · rename_i other
      simp only [ordinary]
      split
      · rename_i xs heq
        exact False.elim (other ('#' :: xs) heq)
      · rfl
  | _ => rfl

@[simp] theorem value (v : Value) : ordinary (.apply v.code) = false := by
  cases v <;> simp [ordinary, Value.code, pack]

theorem distinct (h : Pattern.Head) (v : Value) : h.code ≠ v.code := by
  intro same
  have yes := operation h
  rw [same, value] at yes
  contradiction

abbrev Head := {h : PatternABTHead // ordinary h = true} ⊕ Value

def encode : Head → PatternABTHead
  | .inl h => h.val
  | .inr v => .apply v.code

def read? (h : PatternABTHead) : Option Head :=
  if ok : ordinary h = true then some (.inl ⟨h,ok⟩) else
  match h with
  | .apply s => (Value.read? s).map Sum.inr
  | _ => none

theorem read_encode (h : Head) : read? (encode h) = some h := by
  cases h with
  | inl h => simp [encode, read?, h.property]
  | inr v => simp [encode, read?]

theorem faithful : Function.Injective encode := by
  intro a b same
  simpa only [read_encode, Option.some.injEq] using congrArg read? same

/-- Equality of encodings reflects equality of the whole open term.
The inverse reconstructs the occurrence at every depth. -/
theorem roundtrip (t : Term Head) : traverseHeads? read? (mapHeads encode t) = some t :=
  traverse_mapHeads encode read? read_encode t

theorem reflects {s t : Term Head} : mapHeads encode s = mapHeads encode t ↔ s = t :=
  ⟨mapHeads_injective encode faithful s t, congrArg (mapHeads encode)⟩

theorem scope (depth : Nat) (t : Term Head) :
    Term.supportedAt depth (mapHeads encode t) = Term.supportedAt depth t :=
  mapHeads_scope encode depth t

theorem substitution (σ : Nat → Term Head) (t : Term Head) :
    mapHeads encode (Term.substituteMany σ t) =
      Term.substituteMany (fun i => mapHeads encode (σ i)) (mapHeads encode t) :=
  mapHeads_substitute encode σ t

theorem application (n : Nat) (args : List (Term Head)) (body : Term Head) :
    ScopedApplication.graft n (args.map (mapHeads encode)) (mapHeads encode body) =
      (ScopedApplication.graft n args body).map (mapHeads encode) :=
  graft_mapHeads encode n args body

example : Pattern.literalHead "Tag" ≠ (Value.text "Tag").code :=
  distinct (.constructor "Tag") _
example (v : Value) : Pattern.literalHead v.code ≠ v.code :=
  distinct (.constructor v.code) v
theorem text_ne_integer (s : String) (i : Int) :
    (Value.text s).code ≠ (Value.integer i).code := by
  intro same
  have bad := congrArg Value.read? same
  simp at bad

example : Value.read? "$#q" = none := by decide

#print axioms distinct
#print axioms roundtrip
#print axioms reflects
#print axioms substitution
#print axioms application

end Mettapedia.GSLT.Compilation.Correctness.LiteralHeads
