module

public import Mettapedia.Languages.HOLLight.ExportCodec

/-! # Symbol-table agreement for structured source decoding -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.HOLLight.ExportCodec

open Lean

private theorem arrayValue_ne_text (symbols : Symbols) (values : List Value) (name : String) :
    arrayValue symbols values ≠ some (.text name) := by
  unfold arrayValue
  split
  all_goals simp [bind, Option.bind_eq_some_iff, pure]

private theorem decodeValue_text {symbols : Symbols} {json : Json} {name : String}
    (found : decodeValue symbols json = some (.text name)) : json = .str name := by
  cases json with
  | str text => simpa only [decodeValue, Option.some.injEq, Value.text.injEq, Json.str.injEq] using found
  | num number =>
      simp only [decodeValue, Option.map_eq_some_iff] at found
      obtain ⟨_, _, different⟩ := found
      cases different
  | arr records =>
      simp only [decodeValue, bind, Option.bind_eq_some_iff] at found
      obtain ⟨decoded, _, equal⟩ := found
      exact (arrayValue_ne_text symbols decoded name equal).elim
  | null | bool | obj => simp only [decodeValue] at found; cases found

private theorem mapM_pointwise {α β : Type} {f g : α → Option β} {input : List α}
    (agree : ∀ x ∈ input, f x = g x) : input.mapM f = input.mapM g := by
  induction input with
  | nil => rfl
  | cons head tail ih =>
      rw [List.mapM_cons, List.mapM_cons, agree head List.mem_cons_self,
        ih (fun x member => agree x (List.mem_cons_of_mem head member))]

inductive LookupKey where
  | operator (name : String)
  | constant (name : String)
  deriving DecidableEq, BEq, Repr

def headLookups : List Json → List LookupKey
  | .str "op" :: .str name :: _ => [.operator name]
  | .str "const" :: .str name :: _ => [.constant name]
  | _ => []

/-- Symbol reads of the decoder are confined to these tagged source positions. -/
def lookupKeys : Json → List LookupKey
  | .arr values =>
      headLookups values.toList ++ values.toList.attach.flatMap (fun value => lookupKeys value.val)
  | _ => []
termination_by json => sizeOf json
decreasing_by
  simp_wf
  have smaller := Array.sizeOf_lt_of_mem (show value.val ∈ values from by simpa using value.property)
  omega

def Symbols.lookupAgrees (left right : Symbols) : LookupKey → Prop
  | .operator name => left.operators.lookup name = right.operators.lookup name
  | .constant name => left.constants.lookup name = right.constants.lookup name

private theorem arrayValue_of_lookupAgreement (left right : Symbols) (values : List Value)
    (operator : ∀ name args, values = [.text "op", .text name, .items args] →
      left.lookupAgrees right (.operator name))
    (constant : ∀ name type, values = [.text "const", .text name, .type type] →
      left.lookupAgrees right (.constant name)) :
    arrayValue left values = arrayValue right values := by
  unfold arrayValue
  split
  all_goals try rfl
  · rename_i name args
    rw [show left.operators.lookup name = right.operators.lookup name from operator name args rfl]
  · rename_i name type
    rw [show left.constants.lookup name = right.constants.lookup name from constant name type rfl]

private theorem mapM_cons_inv {α β : Type} {f : α → Option β} {input : List α}
    {head : β} {tail : List β} (success : input.mapM f = some (head :: tail)) :
    ∃ first rest, input = first :: rest ∧ f first = some head ∧ rest.mapM f = some tail := by
  cases input with
  | nil => cases success
  | cons first rest =>
      simp only [List.mapM_cons, bind, pure, Option.bind_eq_some_iff, Option.some.injEq,
        List.cons.injEq] at success
      obtain ⟨_, headRead, _, tailRead, rfl, rfl⟩ := success
      exact ⟨first, rest, rfl, headRead, tailRead⟩

private theorem decode_text_pair {symbols : Symbols} {values : Array Json}
    {tag name : String} {remaining : List Value}
    (success : values.toList.attach.mapM (fun part => decodeValue symbols part.val) =
      some (.text tag :: .text name :: remaining)) :
    ∃ suffix, values.toList = .str tag :: .str name :: suffix := by
  obtain ⟨first, rest, shape, headRead, tailRead⟩ := mapM_cons_inv success
  obtain ⟨second, suffix, restShape, secondRead, _⟩ := mapM_cons_inv tailRead
  have projected := congrArg (List.map Subtype.val) (shape.trans (congrArg (first :: ·) restShape))
  refine ⟨suffix.map Subtype.val, ?_⟩
  simpa only [List.attach_map_subtype_val, List.map_cons, decodeValue_text headRead,
    decodeValue_text secondRead] using projected

theorem decodeValue_lookup_agreement (left right : Symbols) :
    ∀ json, (∀ key ∈ lookupKeys json, left.lookupAgrees right key) →
      decodeValue left json = decodeValue right json
  | .arr values, agree => by
      have equal : values.toList.attach.mapM (fun part => decodeValue left part.val) =
          values.toList.attach.mapM (fun part => decodeValue right part.val) := by
        apply mapM_pointwise
        intro part _
        apply decodeValue_lookup_agreement
        intro key member
        apply agree key
        rw [lookupKeys, List.mem_append, List.mem_flatMap]
        exact Or.inr ⟨part, List.mem_attach .., member⟩
      simp only [decodeValue, equal]
      cases parts : values.toList.attach.mapM (fun part => decodeValue right part.val) with
      | none => simp only [bind, Option.bind_none]
      | some decoded =>
          simp only [bind, Option.bind_some]
          apply arrayValue_of_lookupAgreement
          · intro name args shape
            obtain ⟨suffix, arrayShape⟩ := decode_text_pair (parts.trans (congrArg some shape))
            apply agree
            rw [lookupKeys, arrayShape]
            simp [headLookups]
          · intro name type shape
            obtain ⟨suffix, arrayShape⟩ := decode_text_pair (parts.trans (congrArg some shape))
            apply agree
            rw [lookupKeys, arrayShape]
            simp [headLookups]
  | .null, _ | .bool _, _ | .num _, _ | .str _, _ | .obj _, _ => by simp only [decodeValue]
termination_by json _ => sizeOf json
decreasing_by
  simp_wf
  have smaller := Array.sizeOf_lt_of_mem (show part.val ∈ values from by simpa using part.property)
  omega

namespace Controls

open Mettapedia.Languages.OpenTheory

private def source : Json :=
  .arr #[.str "const", .str "x", .arr #[.str "op", .str "bool", .arr #[]]]

private def original : Symbols := ⟨[("bool", TypeOp.bool)], [("x", .mk (.global "x") .undefined)]⟩

private def extended : Symbols :=
  { original with constants := ("unused", .mk (.global "unused") .undefined) :: original.constants }

private def changed : Symbols :=
  { original with constants := [("x", .mk (.global "x") (.defined (.var (.global "v") Ty.bool)))] }

example : decodeValue original source = decodeValue extended source := by
  apply decodeValue_lookup_agreement
  intro key member
  have keys : lookupKeys source = [.constant "x", .operator "bool"] := by decide +kernel
  simp only [keys, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl <;> rfl

private def former : SourceTerm := .const (.mk (.global "x") .undefined) Ty.bool

example : (sourceTerm? original source).any (SourceTerm.same former) = true ∧
    (sourceTerm? changed source).isSome = true ∧
    (sourceTerm? changed source).any (SourceTerm.same former) = false := by decide +kernel

end Controls

end Mettapedia.Languages.HOLLight.ExportCodec


#print axioms Mettapedia.Languages.HOLLight.ExportCodec.decodeValue_lookup_agreement
