module

public import Mettapedia.Logic.TierZero.QMetagraph
public import Mettapedia.Logic.TierZero.QMetagraph.Oscillator

/-!
# Separating examples

Substitution preserves a free occurrence under a binder. Choice and
multiplicity remain observable even when syntax is shared. A key, a hint
and a repeated numerical slot each need an interpretation.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QMetagraph.Controls
open Mettapedia.OSLF.Binding (Signature Term Var)
open Execution Views

abbrev language : Signature where
  Srt := Unit
  Op _ := Unit
  arity _ := [([()],())]

/-- The exit abstracts over a fresh argument and reads the private port
under that binder. The port's equation points at the external parameter. -/
def capture : Block language [()] [()] () where
  equations
    | _, .zero => .var (.succ .zero)
  result := .op () (.cons (.var (.succ .zero)) .nil)

def seed : Mettapedia.OSLF.Binding.Sub language [()] [()]
  | _, .zero => .var .zero

theorem under_binder :
    capture.exit (capture.step seed) =
      .op () (.cons (.var (.succ .zero)) .nil) := rfl

theorem avoids_capture :
    capture.exit (capture.step seed) ≠ .op () (.cons (.var .zero) .nil) := by
  rw [under_binder]
  intro eq
  cases eq

/-- Two occurrences with the same textual payload may differ in identity. -/
def addressed : Contract language where
  Payload _ := Nat × String
  Seen _ := Nat
  observe p := p.1
  grade _ := .linear
  ordered _ := true

theorem same_text_is_insufficient :
    ¬ (∀ client : Nat → Bool,
      client (addressed.observe (s := ()) (3,"x")) =
      client (addressed.observe (s := ()) (4,"x"))) := by
  intro all
  have h := all (fun n => n == 3)
  contradiction

theorem cannot_issue_copy :
    addressed.receive () ((QDag.Store.empty).write ((),.save) (3,"x")) 0
      [.copy,.consume] = none := rfl

theorem inspect_then_consume :
    (addressed.receive () ((QDag.Store.empty).write ((),.save) (3,"x")) 0
      [.inspect,.consume]).map Prod.fst =
        some [.inl (3 : Nat),.inr (3,"x")] := rfl

/-- One step chooses a bit and appends it to the world. -/
def choose (x : List Bool) (bit : Bool) (y : List Bool) : Prop :=
  y = x ++ [bit]

theorem independently_chosen :
    Run choose [] [false,true] [false,true] := by
  exact .next (y := [false]) rfl (.next rfl (.idle _))

theorem shared_choice_loses_run :
    ¬ ∃ bit, Run choose [] [bit,bit] [false,true] := by
  rintro ⟨bit,h⟩
  cases h with
  | next left rest =>
    cases rest with
    | next right last =>
      cases last
      simp [choose] at left right
      subst_vars
      cases bit <;> simp_all

theorem arbitrary_hints (a b : Nat) :
    scan choose [] [.hint a,.event false,.hint b,.event true] [false,true] :=
  (scan_iff ..).mpr independently_chosen

theorem hint_cannot_repair :
    ¬ scan choose [] [.event false,.hint (7 : Nat),.event false] [false,true] :=
  fun h => shared_choice_loses_run ⟨false,(scan_iff ..).mp h⟩

theorem image_inside_larger_program (a b : Nat) :
    indexed choose #[true,false,true,false] 1 2 [] [false,true] :=
  (image_segment choose [true] [false] [.hint a,.event false,.hint b,.event true] _ _).mpr
    (arbitrary_hints a b)

end Mettapedia.Logic.TierZero.QMetagraph.Controls
