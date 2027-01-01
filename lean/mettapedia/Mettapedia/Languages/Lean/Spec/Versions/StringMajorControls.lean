module

public import Mettapedia.Languages.Lean.Spec.Versions.StringLibraryControls

/-!
# Elimination, projection and comparison of literal representatives

The string recursor can return the byte literal even when ByteArray
cannot be reconstructed. The symmetric example eliminates the byte
array when String cannot be reconstructed. In both cases the open
constructor equation is proved with the library's own rules.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library

open Core Bytes LiteralMajor

def stringOnly : Permissions := { bytes := noEta }
def byteOnly : Permissions := { text := noEta }
def small : Permissions := { text := {Controls.dataRecord with large := false} }

def stringGate (ps : Permissions) :=
  allowed (theory ps wrapper) stringName (stringFamily wrapper) (Recursors.declared ps.text) 0

def byteGate (ps : Permissions) :=
  allowed (theory ps wrapper) `ByteArray byteFamily (Recursors.declared ps.bytes) 0

theorem permissions :
    stringGate {} = true ∧ byteGate {} = true ∧
    stringGate stringOnly = true ∧ byteGate stringOnly = false ∧
    stringGate byteOnly = false ∧ byteGate byteOnly = true ∧
    stringGate small = false ∧ byteGate small = true ∧
    stringGate readers = false ∧ byteGate readers = false := by
  decide +kernel

theorem accepted : verified {} wrapper = true ∧ verified stringOnly wrapper = true ∧
    verified byteOnly wrapper = true ∧ verified small wrapper = true ∧
    verified readers wrapper = true := by
  decide +kernel

theorem comparisons :
    canExpand (theory {} wrapper) constructors "" = true ∧
    canExpand (theory stringOnly wrapper) constructors "" = false ∧
    canExpand (theory byteOnly wrapper) constructors "" = false ∧
    canExpand (theory small wrapper) constructors "" = true ∧
    canRestore (theory stringOnly wrapper) constructors "" = true := by
  decide +kernel

abbrev outer := theory stringOnly wrapper
abbrev inner := theory byteOnly wrapper
abbrev neither := theory readers wrapper

def stripText := forward (stringFamily wrapper) 0 typeOf bytes
def stripBytes := forward byteFamily 0 bytes (array constructors)

theorem outer_rule : Folds outer [] (stringFamily wrapper) 0 `String.mk typeOf bytes := by
  constructor
  all_goals
    apply Core.typed (fuel := 60) (from_empty accepted.2.1).2.laws
    decide +kernel

theorem inner_rule : Folds inner [] byteFamily 0 `ByteArray.mk bytes (array constructors) := by
  constructor
  all_goals
    apply Core.typed (fuel := 60) (from_empty accepted.2.2.1).2.laws
    decide +kernel

/-- On an already visible constructor the equation is available
without eta. This does not authorize exposing a literal as one. -/
theorem visible_rule : Folds neither [] (stringFamily wrapper) 0 `String.mk typeOf bytes := by
  constructor
  all_goals
    apply Core.typed (fuel := 60) (from_empty accepted.2.2.2.2).2.laws
    decide +kernel

def wrapped (s : String) := wrapper.wrap (bytesOf s) none

theorem eliminate_text (s : String) :
    Derives outer 0 .safe [] (.app stripText (wrapped s)) (bytesOf s) bytes := by
  have installed : Shape.Installed outer wrapper := Shape.present_iff.mp (by decide +kernel)
  have read : render outer constructors s = some (wrapped s) :=
    render_iff.mpr ⟨wrapper,installed,check_iff.mp (by decide +kernel),none,rfl,rfl⟩
  exact Text.eliminate installed (typed read) (direct read (by decide +kernel)) permissions.2.2.1
    outer_rule (history accepted.2.1).valid.hidden

theorem eliminate_bytes {e : Expr} {xs : List UInt8}
    (seen : Bytes.Observed inner constructors [] xs e) :
    Derives inner 0 .safe [] (.app stripBytes e) (data xs) (array constructors) :=
  Bytes.eliminate seen (by decide +kernel) permissions.2.2.2.2.2.1 inner_rule
    (history accepted.2.2.1).valid.hidden

theorem observed_bytes (xs : List UInt8) :
    Derives inner 0 .safe [] (.app stripBytes (expand constructors xs)) (data xs)
      (array constructors) :=
  eliminate_bytes ((payload_sound (t := inner) (k := constructors) (by decide +kernel)).realize xs)

theorem visible_constructor (s : String) :
    Derives neither 0 .safe [] (.app stripText (wrapped s)) (bytesOf s) bytes :=
  visible_rule.constructor_case (history accepted.2.2.2.2).valid.hidden
    (((check_iff (E := neither.visible) (k := constructors)).mp
      (by decide +kernel)).typed_revised (t := neither) (utf8 s))

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library
