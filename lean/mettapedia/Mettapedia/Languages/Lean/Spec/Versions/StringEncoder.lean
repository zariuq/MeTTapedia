module

public import Mettapedia.Languages.Lean.Spec.Versions.StringExtension
public import Mettapedia.Languages.Lean.Spec.Versions.StringPositions
public import Mettapedia.Languages.Lean.Spec.UniverseScope

/-!
# An encoder that ignores its argument

The same library admits either a definition or an opaque value of
type List Char → String. The implementation always returns one fixed
string. Its behavior on input lists and the interpretation of a source
literal are separate statements.
-/

@[expose] public section

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

namespace Mettapedia.Languages.Lean.Spec.Revision.Text.Library.Encoder

open Core Bytes

def character := Expr.const `Char []
def characters := Expr.app (.const listName [.zero]) character
def signature := Expr.forallE characters typeOf

def alphabet : List Event :=
  [.constant (.defnInfo `Char 0 kind (.const natName []) .safe),
   .constant (.defnInfo `Char.ofNat 0 (.forallE (.const natName []) character)
     (.lam (.const natName []) (.bvar 0)) .safe)]

abbrev before := result (target false) alphabet

theorem prepared : History policy before ∧ Grows (target false) before ∧
    Complete before (rulesAfter (rulesAfter [] (program false)) alphabet (target false)) := by
  apply replay_sound (fuel := 48) (catalog := []) (extended false) (laws false)
  decide +kernel

theorem domain : Derives before 0 .safe [] characters characters kind := by
  apply Core.typed (fuel := 48) prepared.2.2.laws
  decide +kernel

theorem shape : Shape.Installed before Shape.canonical :=
  Shape.present_iff.mp (by decide +kernel)

def body (w : String) := Expr.lam characters (word w)
def encoder (hide : Bool) (w : String) :=
  if hide then ConstInfo.opaqueInfo `String.ofList 0 signature (body w) false
  else ConstInfo.defnInfo `String.ofList 0 signature (body w) .safe

def withEncoder (hide : Bool) (w : String) :=
  (Event.constant (encoder hide w)).next before

variable {Γ : List LocalDecl}

theorem image (w : String) : Derives before 0 .safe Γ (word w) (word w) typeOf :=
  (Text.typed (Γ := Γ) (entry_word w)).weakenTheory prepared.2.1

theorem function (w : String) : Derives before 0 .safe [] (body w) (body w) signature :=
  .lamDF domain (image w)

theorem signature_checked :
    Derives before 0 .safe [] signature signature
      (.sort (.imax (.succ .zero) (.succ .zero))) :=
  .forallEDF domain shape.type

theorem move (hide : Bool) (w : String) : Step policy before (withEncoder hide w) := by
  have scope := (prepared.1.typed (function w)).closedLevels
  have fresh : before.env.lookup `String.ofList = none := by rfl
  have name : isQuotFamily `String.ofList = false := by rw [Check.isQuotFamily_eq]; rfl
  rw [withEncoder,Event.next_eq]
  change Step policy before (before.append [encoder hide w])
  cases hide
  · exact .single fresh name (.definition (by decide) (by intro h; cases h)
      scope.2.2 scope.1 signature_checked (function w))
  · exact .single fresh name (.opaqueValue (by intro h; cases h)
      scope.2.2 scope.1 signature_checked (function w))

theorem admitted_encoder (hide : Bool) (w : String) : History policy (withEncoder hide w) :=
  prepared.1.step (move hide w)

theorem grows (hide : Bool) (w : String) : Grows (target false) (withEncoder hide w) :=
  prepared.2.1.trans ((move hide w).preserves prepared.1.valid).1

theorem opaque_body (w : String) :
    Check.deltaJ (withEncoder true w).visible 0 .safe `String.ofList [] = none := rfl

theorem constant (w : String) {xs : Expr}
    (given : Derives (withEncoder false w) 0 .safe Γ xs xs characters) :
    Derives (withEncoder false w) 0 .safe Γ (.app (.const `String.ofList []) xs) (word w) typeOf := by
  have scope := (prepared.1.typed (function w)).closedLevels
  have delta := Derives.delta (t := withEncoder false w) (U := 0) (Γ := Γ)
    (safety := .safe) (c := `String.ofList) (ci := encoder false w)
    (val := body w) (ls := []) rfl (by simp [encoder,constAllowed,ConstInfo.isUnsafe,ConstInfo.isPartial])
    rfl scope.2.2 scope.1 (fun _ m => nomatch m) rfl
  change Derives _ 0 .safe Γ _ ((body w).instL []) (signature.instL []) at delta
  rw [show (body w).instL [] = body w from scope.1.instL_params,
      show signature.instL [] = signature from scope.2.2.instL_params] at delta
  have argument := (image (Γ := .cdecl characters :: Γ) w).weakenTheory
    ((move false w).preserves prepared.1.valid).1
  have beta := Derives.beta argument given
  rw [(prepared.1.valid.stored (image w)).1.inst_eq' _ 0] at beta
  exact .trans (.appDF (A := characters) (B := typeOf) delta given) beta

/-- Neither the choice of constant result nor its opacity changes the
projection of an input literal. -/
theorem projects (hide : Bool) (w s : String) :
    Text.readField (withEncoder hide w) constructors stringName 0 (.lit (.strVal s)) =
      some (utf8 s) :=
  read_after_extension (grows hide w) (Text.readField_iff.mpr ⟨s,rfl,rfl,rfl,by decide +kernel,
    available_iff.mp (Option.isSome_iff_exists.mpr ⟨_,entry_word s⟩),rfl⟩)

theorem equal_payload (hide : Bool) (w s : String) :
    Text.readField (withEncoder hide w) constructors stringName 0 (.lit (.strVal s)) =
      some (utf8 w) ↔ s = w := by
  rw [projects,Option.some.injEq,utf8_inj]

theorem selected (hide : Bool) (w s : String) (i : Nat) (d : UInt8) :
    Derives (withEncoder hide w) 0 .safe [] (item s i d)
      (byteOf ((utf8 s)[i]?.getD d)) byte :=
  (at_position s i d).weakenTheory (grows hide w)

end Mettapedia.Languages.Lean.Spec.Revision.Text.Library.Encoder
