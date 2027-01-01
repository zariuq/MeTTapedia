module

public import Mettapedia.Languages.Lean.Spec.Versions.StringProjection
public import Mettapedia.Languages.Lean.Spec.Versions.BlockLayoutControls
public import Mettapedia.Languages.Lean.Spec.NestedSpellingExamples

/-!
# A declaration library for the direct string rules

The only constants outside inductive blocks are definitions. The
polymorphic list in the library is shared with the nested-family
examples. No character type or character-list encoder is needed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open _root_.Lean (Name)
open Lean4Lean (VLevel)
open Core Bytes

def policy : AxiomPolicy := { allowedAxioms := some [] }

def constructors : Constructors := ⟨`Array,`ByteArray.mk⟩
def truth := Expr.const `True []
def proof := Expr.const `True.intro []
def truthFamily : InductDecl :=
  ⟨0,[],[⟨`True,proposition,[],.zero,[⟨`True.intro,[],[],[]⟩],none⟩]⟩

def arrayFamily : InductDecl :=
  let u := VLevel.param 0
  let A := Expr.sort (.succ u)
  let L := Expr.app (.const listName [u]) (.bvar 0)
  ⟨1,[A],[⟨`Array,.forallE A A,[],.succ u,
    [⟨`Array.mk,[A],[⟨L,L,.succ u,.nonrecursive⟩],[]⟩],none⟩]⟩

def arrayField : Field :=
  let T := array constructors
  ⟨T,T,.succ .zero,.nonrecursive⟩

def byteFamily : InductDecl :=
  ⟨0,[],[⟨`ByteArray,kind,[],.succ .zero,
    [⟨constructors.pack,[],[arrayField],[]⟩],none⟩]⟩

def stringFamily (d : Shape) : InductDecl :=
  let data : Field := ⟨bytes,bytes,.succ .zero,.nonrecursive⟩
  let extra := d.condition.toList.map fun g =>
    Field.mk (g.test (.bvar 0)) (g.test (.bvar 0)) .zero .nonrecursive
  ⟨0,[],[⟨stringName,kind,[],.succ .zero,[⟨d.name,[],data :: extra,[]⟩],none⟩]⟩

def wrapper : Shape := ⟨`String.mk,none⟩
def renamed : Shape := ⟨`String.build,some (.applied `ByteArray.alternative)⟩
def fixed : Shape := ⟨`String.checked,some (.fixed `True)⟩

structure Permissions where
  array : Features := Controls.dataRecord
  bytes : Features := Controls.dataRecord
  text : Features := Controls.dataRecord

def noEta := {Controls.dataRecord with eta := false}
def noProjection := {noEta with projections := false}
def readers : Permissions := ⟨noEta,noEta,noEta⟩

def block (d : InductDecl) (settings : Features) : Event :=
  .family (BlockLayoutControls.family d [settings])

def prelude (settings : Permissions) : List Event :=
  [.family HistoryControls.largeNat,
   block Nested.Spelling.Examples.listFamily { HistoryControls.plain with large := true },
   block truthFamily Controls.propOnly,
   .constant (.defnInfo `UInt8 0 kind (.const natName []) .safe),
   .constant (.defnInfo `UInt8.ofNat 0 (.forallE (.const natName []) byte)
     (.lam (.const natName []) (.bvar 0)) .safe),
   block arrayFamily settings.array,block byteFamily settings.bytes]

def predicate (d : Shape) : List Event :=
  match d.condition with
  | some (.applied n) => [.constant (.defnInfo n 0 predType (.lam bytes truth) .safe)]
  | _ => []

def declarations (settings : Permissions) (d : Shape) : List Event :=
  prelude settings ++ predicate d ++ [block (stringFamily d) settings.text]

def theory (settings : Permissions) (d : Shape) :=
  result Theory.empty (declarations settings d)

def verified (settings : Permissions) (d : Shape) :=
  replay policy 48 Theory.empty [] (declarations settings d)

theorem history {settings : Permissions} {d : Shape} (ok : verified settings d) :
    History policy (theory settings d) :=
  (from_empty ok).1

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
