module

public import Mettapedia.Languages.Megalodon.ConversionEvidence
public import Mettapedia.Languages.Megalodon.NativeSyntaxWire

/-! Printed conversion steps for Megalodon's receiving kernel. The source
name dictionary supplies the term spelling for both evidence producers. -/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Tools.Formats.Megalodon.NativeConversionWire

open Mettapedia.Languages.Megalodon

open RuleModuleBindings (Name Tm Tp)
open ConversionEvidence (MegRule MegDir)
open Mettapedia.GSLT.LanguageDef.CettaWire (Term)

def nativeType : Tp → MathdataKernel.Tp
  | .var i => .var i.toNat
  | .prop => .prop
  | .base i => .base i.toNat
  | .arr a b => .arr (nativeType a) (nativeType b)
  | .all b => .all (nativeType b)

def nativeTerm (name : Name → String) : Tm → MathdataKernel.Tm
  | .db i => .db i.toNat
  | .named key => .named (name key)
  | .prim i => .prim i.toNat
  | .app f x => .app (nativeTerm name f) (nativeTerm name x)
  | .lam a b => .lam (nativeType a) (nativeTerm name b)
  | .imp a b => .imp (nativeTerm name a) (nativeTerm name b)
  | .all a b => .all (nativeType a) (nativeTerm name b)
  | .typeApp f a => .typeApp (nativeTerm name f) (nativeType a)
  | .typeLam b => .typeLam (nativeTerm name b)
  | .typeAll b => .typeAll (nativeTerm name b)

def ruleName : MegRule → String
  | .beta => "beta"
  | .tbeta => "type-beta"
  | .eta => "eta"
  | .teta => "type-eta"
  | .unfold => "unfold"

def fieldName : MegDir → String
  | .appL => "function"
  | .appR => "argument"
  | .lam => "lambda-body"
  | .typeApp => "type-function"
  | .typeLam => "type-lambda-body"
  | .impL => "antecedent"
  | .impR => "consequent"
  | .all => "forall-body"
  | .typeAll => "type-forall-body"

def encodeFiring (name : Name → String) (rule : MegRule) (backwards : Bool)
    (position : List MegDir) (target : Tm) : Term :=
  let direction := Term.symbol (if backwards then "backward" else "forward")
  let path := Term.application "at" (position.map (.symbol ∘ fieldName))
  let term := NativeSyntaxWire.encodeTm (nativeTerm name target)
  .application "step" [.symbol (ruleName rule), direction, path, term]

end Mettapedia.Tools.Formats.Megalodon.NativeConversionWire
