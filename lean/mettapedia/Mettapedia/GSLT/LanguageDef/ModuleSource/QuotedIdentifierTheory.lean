module

public import Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
public import Mettapedia.GSLT.Core.DefinitionalExtension
public import Mettapedia.OSLF.MeTTaIL.Syntax

/-! # Constructor applications with delimited labels

Interpret the payload of a lexical token as the constructor head, recursively
interpreting its arguments. Any algebra interpreting labelled applications
admits this surface notation. Its GSLT expansion preserves finite runs.
-/

@[expose] public section

namespace Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier

inductive Head where
  /-- A constructor label already supplied by the core syntax. -/
  | resolved (label : String)
  | quoted (payload : String) (valid : '»' ∉ payload.toList)

def Head.label : Head → String
  | .resolved s | .quoted s _ => s

def readHead (token : String) : Option Head :=
  match h : decode token with
  | some name => some (.quoted name (decode_sound h).2)
  | none => none

theorem read_render (name : String) (valid : '»' ∉ name.toList) :
    readHead (render name) = some (.quoted name valid) := by
  unfold readHead
  split
  · congr 2
    exact Option.some.inj (Eq.trans (Eq.symm ‹_›) (decode_render name valid))
  · simp_all [decode_render]

universe u
inductive Surface (A : Type u) where
  | core (term : A)
  | app (head : Head) (arguments : List (Surface A))

def expand {A : Type u} (apply : String → List A → A) : Surface A → A
  | .core a => a
  | .app h args => apply h.label (args.map (expand apply))

theorem same_application {A : Type u} (apply : String → List A → A) (name : String)
    (valid : '»' ∉ name.toList) (arguments : List (Surface A)) :
    expand apply (.app (.quoted name valid) arguments) =
      expand apply (.app (.resolved name) arguments) := by
  simp [expand, Head.label]

noncomputable def extension (base : GSLT.{u}) (apply : String → List base.Term → base.Term) :
    DefinitionalExtension base
      (DefinitionalExtension.withDefinitions base (expand apply) (fun _ _ => False)) :=
  DefinitionalExtension.ofRules Surface.core (expand apply) (fun _ => by simp [expand]) _
    (fun {_ _} impossible => impossible.elim)

open Mettapedia.OSLF.MeTTaIL.Syntax in
example : expand Pattern.apply
    (.app (.quoted "a:b" (by decide)) [.core (.apply "Zero" [])]) =
      .apply "a:b" [.apply "Zero" []] := by simp [expand, Head.label]

end Mettapedia.GSLT.LanguageDef.ModuleSource.QuotedIdentifier
