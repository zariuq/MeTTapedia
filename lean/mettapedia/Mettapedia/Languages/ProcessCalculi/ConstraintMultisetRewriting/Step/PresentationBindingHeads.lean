module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Step.PresentationPayloads
public import Mettapedia.GSLT.LanguageDef.PatternABTCarrier
public import Mettapedia.GSLT.LanguageDef.SignatureIndexedABTHeadMap
public import Mathlib.Logic.Equiv.List
public import Mathlib.Tactic.DeriveEncodable

/-! # Authored binding patterns in the transform head representation

This interpretation uses injective natural codes, not hashes. Schematic
free names use the distinct hole tag; object variables remain ABT indices.
Encoding a name does not assign it a value. A runtime symbol table may use a
different representation after proving its own correspondence.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Presentation.Binding

open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.GSLT.LanguageDef
open InferenceSupportIndexedABTLowering (PatternABTHead)
open SignatureIndexedABT

def scalarCode (text : String) : List Nat := text.toList.map Char.toNat
def scalarRead (points : List Nat) : Option String := some (String.ofList (points.map Char.ofNat))

theorem scalarRead_code (text : String) : scalarRead (scalarCode text) = some text := by
  simp [scalarRead, scalarCode, List.map_map, Function.comp_def]

instance stringEncoding : Encodable String :=
  Encodable.ofLeftInjection scalarCode scalarRead scalarRead_code

@[no_expose] instance : Encodable CollType :=
  Encodable.ofEquiv (Fin 3)
    { toFun := fun | .vec => 0 | .hashBag => 1 | .hashSet => 2
      invFun := fun
        | ⟨0, _⟩ => .vec
        | ⟨1, _⟩ => .hashBag
        | ⟨2, _⟩ => .hashSet
      left_inv := fun | .vec => rfl | .hashBag => rfl | .hashSet => rfl
      right_inv := fun
        | ⟨0, _⟩ => rfl
        | ⟨1, _⟩ => rfl
        | ⟨2, _⟩ => rfl }

@[no_expose] instance : Encodable PatternABTHead :=
  Encodable.ofEquiv
    (String ⊕ (String ⊕ (Option String ⊕ ((Nat × List String) ⊕ (Unit ⊕ (CollType × Option String))))))
    { toFun := fun
        | .free s => .inl s
        | .apply s => .inr (.inl s)
        | .lambda o => .inr (.inr (.inl o))
        | .multiLambda n bs => .inr (.inr (.inr (.inl (n, bs))))
        | .subst => .inr (.inr (.inr (.inr (.inl ()))))
        | .collection ct r => .inr (.inr (.inr (.inr (.inr (ct, r)))))
      invFun := fun
        | .inl s => .free s
        | .inr (.inl s) => .apply s
        | .inr (.inr (.inl o)) => .lambda o
        | .inr (.inr (.inr (.inl (n, bs)))) => .multiLambda n bs
        | .inr (.inr (.inr (.inr (.inl ())))) => .subst
        | .inr (.inr (.inr (.inr (.inr (ct, r))))) => .collection ct r
      left_inv := fun
        | .free _ => rfl
        | .apply _ => rfl
        | .lambda _ => rfl
        | .multiLambda _ _ => rfl
        | .subst => rfl
        | .collection _ _ => rfl
      right_inv := fun
        | .inl _ => rfl
        | .inr (.inl _) => rfl
        | .inr (.inr (.inl _)) => rfl
        | .inr (.inr (.inr (.inl (_, _)))) => rfl
        | .inr (.inr (.inr (.inr (.inl ())))) => rfl
        | .inr (.inr (.inr (.inr (.inr (_, _))))) => rfl }

def encodeHead : PatternABTHead → Payloads.Head
  | .free name => .hole (Encodable.encode name)
  | head => .symbol (Encodable.encode head)

def decodeHead : Payloads.Head → Option PatternABTHead
  | .hole code => PatternABTHead.free <$> Encodable.decode code
  | .symbol code => do
      let head ← (Encodable.decode code : Option PatternABTHead)
      match head with
      | .free _ => none
      | _ => some head
  | _ => none

theorem decode_encode_head (head : PatternABTHead) : decodeHead (encodeHead head) = some head := by
  cases head <;> simp [encodeHead, decodeHead]

theorem encodeHead_injective : Function.Injective encodeHead := by
  intro first second same
  have decoded := congrArg decodeHead same
  simpa only [decode_encode_head, Option.some.injEq] using decoded

def lowerPattern (pattern : Pattern) : Payloads.Term :=
  mapHeads encodeHead (PatternABTCarrier.lower pattern)

theorem lowerPattern_eq_iff_alpha (first second : Pattern) :
    lowerPattern first = lowerPattern second ↔ first.AlphaEquiv second := by
  constructor
  · intro same
    exact (PatternABTCarrier.lower_eq_iff_alpha first second).mp
      (mapHeads_injective encodeHead encodeHead_injective _ _ same)
  · intro same
    exact congrArg (mapHeads encodeHead) ((PatternABTCarrier.lower_eq_iff_alpha first second).mpr same)

theorem lowerPattern_scope (depth : Nat) (pattern : Pattern) :
    Term.supportedAt depth (lowerPattern pattern) = pattern.isWellScopedAt depth := by
  rw [lowerPattern, mapHeads_scope, PatternABTCarrier.lower_scope]

theorem lowerPattern_substitution
    (assignment : Mettapedia.OSLF.MeTTaIL.ContextSubstitution.Assignment) (pattern : Pattern) :
    lowerPattern (Mettapedia.OSLF.MeTTaIL.ContextSubstitution.substitute assignment pattern) =
      Term.substituteMany (fun index => lowerPattern (assignment index)) (lowerPattern pattern) := by
  rw [lowerPattern, PatternABTCarrier.lower_substitute, mapHeads_substitute]
  rfl

theorem object_variable_is_not_schema_hole (index : Nat) (name : String) :
    lowerPattern (.bvar index) ≠ lowerPattern (.fvar name) := by
  intro same
  have alpha := (lowerPattern_eq_iff_alpha _ _).mp same
  simp [Pattern.AlphaEquiv, Pattern.eraseBinderMetadata] at alpha

theorem schema_hole_is_not_quoted_handle (name : String) (handle : Nat) :
    encodeHead (.free name) ≠ Payloads.Head.quotedRule handle := by
  simp [encodeHead]

theorem alpha_renamed_binder_agrees (first second : String) (body : Pattern) :
    lowerPattern (.lambda (some first) body) = lowerPattern (.lambda (some second) body) := by
  apply (lowerPattern_eq_iff_alpha _ _).mpr
  simp [Pattern.AlphaEquiv, Pattern.eraseBinderMetadata]

#print axioms encodeHead_injective
#print axioms lowerPattern_substitution
#print axioms lowerPattern_eq_iff_alpha

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Presentation.Binding
