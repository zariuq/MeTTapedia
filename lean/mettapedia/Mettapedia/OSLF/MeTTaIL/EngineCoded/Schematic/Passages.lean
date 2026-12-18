module

public import Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic.Matching
public import Mettapedia.OSLF.MeTTaIL.EngineCoded.DeclaredInstantiation

/-!
# Scope movement of the public reading: shared definitions

A value crosses from its binding occurrence to a use along a passage (`ReferenceStep.Passage`): kept, moved across
binders, or recovered as a contextual value through the arguments written at one occurrence and instantiated at
the arguments of another. This module names the pieces of that movement which the computation on codes reads: the
body recovered at an occurrence (`recoveredBody`, `recoverValue?_eq`), the elements of a closed collection
(`closedElements`) and the values a rest splices in (`restValues`), together with binds and maps whose
continuation is named (`bindOf`, `mapOf`). The passages themselves are computed on codes, uniformly in the
language, in `Uniform.Values` and `Uniform.Frames`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic

open Mettapedia.Computability
open Mettapedia.OSLF.MeTTaIL.Syntax
open Mettapedia.OSLF.MeTTaIL.Match (Bindings)
open Mettapedia.OSLF.MeTTaIL.PatternCode
open Mettapedia.OSLF.MeTTaIL.RuleBinding (ContextualValue recoverValue? recoverValue?_instance)
open Mettapedia.OSLF.MeTTaIL.ReferenceStep (Frame)
open CodeComputable

variable {α β γ : Type} [Coded α] [Coded β] [Coded γ]

/-- A bind with its continuation named. -/
theorem bindOf {option : α → Option β} (next : α → β → Option γ) (hOption : CodeComputable option)
    (hNext : CodeComputable fun x : α × β => next x.1 x.2) : CodeComputable fun a => (option a).bind (next a) :=
  (option_casesOn hOption (const none) hNext).of_eq fun a => by cases option a <;> rfl

/-- A map with its image named. -/
theorem mapOf {option : α → Option β} (image : α → β → γ) (hOption : CodeComputable option)
    (hImage : CodeComputable fun x : α × β => image x.1 x.2) : CodeComputable fun a => (option a).map (image a) :=
  option_map hOption hImage

/-- The patterns a number is read as. -/
def patterns : Decoder (List Pattern) := Decoder.list pattern

/-! ## Recovery at an occurrence -/

/-- The body recovered at an occurrence, when there is one. -/
def recoveredBody (dependencies : List TypeExpr) (depth : ℕ) (arguments : List Pattern) (ambient : ℕ)
    (target : Pattern) : Option Pattern :=
  (recoverValue? dependencies ambient depth arguments target).map ContextualValue.body

theorem recoverValue?_eq (dependencies : List TypeExpr) (depth : ℕ) (arguments : List Pattern) (ambient : ℕ)
    (target : Pattern) :
    recoverValue? dependencies ambient depth arguments target =
      (recoveredBody dependencies depth arguments ambient target).map fun body => ⟨dependencies, ambient, body⟩ := by
  unfold recoveredBody
  cases recovered : recoverValue? dependencies ambient depth arguments target with
  | none => rfl
  | some value =>
      obtain ⟨same, _⟩ := recoverValue?_instance recovered
      simp only [Option.map_some]
      exact congrArg some same

/-! ## Collections -/

theorem optionStringIsNone : CodeComputable fun rest : Option String => rest.isNone :=
  (nat_eq code' (const 0)).of_eq fun rest => by
    cases rest with
    | none => rfl
    | some name =>
        have positive : 0 < Nat.pair 1 (stringCode name) :=
          (Nat.zero_le _).trans_lt (lt_pair_of_pos (tag := 1) (by omega) _)
        simp only [code_optionString, optionStringCode, Option.isNone_some]
        exact decide_eq_false (Nat.pos_iff_ne_zero.mp positive)

/-- The elements of a closed collection of a given kind. -/
def closedElements (kind : CollType) (value : Pattern) : Option (List Pattern) :=
  match value with
  | .collection actual values none => if actual == kind then some values else none
  | _ => none

/-- The values a closed collection bound to a rest splices in, moved along a passage. -/
def restValues (f : Frame) (port : ℕ) (bs : Bindings) (name : String) (path : List ℕ) (depth : ℕ)
    (kind : CollType) (value : Pattern) : Option (List Pattern × Option String) :=
  match value with
  | .collection actual values none =>
      if actual == kind then (values.mapM (f.sending bs port name path depth).act).map fun ys => (ys, none)
      else some ([], some name)
  | _ => some ([], some name)

end Mettapedia.OSLF.MeTTaIL.EngineCoded.Schematic
