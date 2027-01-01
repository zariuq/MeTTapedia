module

public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScopeConsumers
public import Mettapedia.GSLT.Compilation.AnswerSearch.PacketScopePlacement

/-!
# Controls for packet copying, placement, and first selection

The tests use symbolic answers, arbitrary source spellings, and the
structural model of a caller. Different values for two identical answers
are possible after collection. The two occurrences of a repeated name
within one returned expression must still agree.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Mettapedia.Languages.ProcessCalculi.MORK (Subst applySubst)
open Mettapedia.Languages.MeTTa.PeTTa
open Mettapedia.ScopedString (Before)
open EagerDFS OpenAnswers
open Unifying (Answer Idempotent resolve copies freshName)
open UnifyingConstraintPresentation (presentation read_expression)

def q (t : Atom) : Atom := .expression [.symbol "q", t]

def openPacket (x : String) : Answer := ⟨q (.var x), []⟩

private theorem empty_model (σ : Env) : Satisfies σ [] := by intro pair h; cases h

private theorem empty_valid : Idempotent [] := by intro n t h; cases h

theorem read_open (x tag : String) : Reads (openPacket x) (q (.symbol tag)) := by
  refine ⟨assign tag, empty_model _, ?_⟩
  simp [openPacket, q, Destination.read, Destination.encode, Destination.decode, assign]

/-- Two occurrences of the very same packet may be instantiated
independently, even when x is an open formal of the caller. -/
theorem duplicate_copies (x left right : String) (n : Nat) (outer : Env) :
    ∃ combined, Preserves n outer combined ∧
      (copies n [openPacket x, openPacket x]).map (Destination.read combined) =
        [q (.symbol left), q (.symbol right)] :=
  extend_copies n outer (.cons (read_open x left) (.cons (read_open x right) .nil))

theorem shared_cannot_split (x left right : String) (diff : left ≠ right) :
    ¬InstanceOf [q (.var x), q (.var x)] [q (.symbol left), q (.symbol right)] := by
  rintro ⟨σ, pair⟩
  simp only [List.map_cons, List.map_nil, List.cons.injEq] at pair
  have same := pair.1.symm.trans pair.2.1
  simp [q, diff] at same

theorem repeated_inside (x left right : String) (diff : left ≠ right) :
    ¬Reads ⟨.expression [q (.var x), q (.var x)], []⟩
      (.expression [q (.symbol left), q (.symbol right)]) := by
  rintro ⟨σ, _, pair⟩
  rw [read_expression] at pair
  exact shared_cannot_split x left right diff ⟨σ, Atom.expression.inj pair⟩

/-- Keeping an open caller variable and returning it in the only packet
does not identify the caller with the copy. -/
theorem collector_forgets_alias (scope : Nat) (x : String) :
    let key := freshName scope x
    Collected (scope + 1) [] (.var key) [openPacket key] (.symbol "caller") [q (.symbol "private")] ∧
      ¬Together (openPacket key) (.var key) (.symbol "caller") (q (.symbol "private")) := by
  intro key
  constructor
  · have old : Unifying.Supported (Before (scope + 1)) (.var key) :=
      (Unifying.supported_var _ _).mpr (Mettapedia.ScopedString.new_identity_before_next scope x)
    refine (singleton_product (by simp [Unifying.SupportedBindings]) old empty_valid).mpr
      ⟨⟨assign "caller", empty_model _, ?_⟩, read_open key "private"⟩
    simp [Destination.read, Destination.encode, Destination.decode, assign]
  · rintro ⟨σ, _, caller, result⟩
    change Destination.read σ (q (.var key)) = _ at result
    simp [q, read_expression, caller] at result

/-- A packet with a fixed, unrelated return value allows the same
movement for an open input. The universal criterion is stricter. -/
theorem independent_constant (n : Nat) (a : Atom)
    (known : Unifying.Supported (Before n) a) (c : String) :
    ∀ x y, Collected n [] a [⟨.symbol c, []⟩] x [y] ↔
      Together ⟨.symbol c, []⟩ a x y := by
  apply (fixed_packet_iff (b := []) (p := ⟨.symbol c, []⟩) (by simp [Unifying.SupportedBindings]) known
    ⟨empty_valid, Unifying.Refines.refl empty_valid⟩).mpr
  rintro x y ⟨σ, model, rfl⟩ ⟨τ, _, rfl⟩
  exact ⟨σ, model, rfl, by simp [Destination.read, Destination.encode, Destination.decode]⟩

def colored (tag : String) : Answer := ⟨.symbol "same", [("x", .symbol tag)]⟩

theorem color_model (tag value : String) :
    Satisfies (assign value) (colored tag).bindings ↔ value = tag := by
  simp [Satisfies, Destination.Solves, presentation, colored, resolve, applySubst, Subst.lookup,
    Destination.read, Destination.encode, Destination.decode, assign]

/-- Both branches display the same value. A later constraint compatible
only with the second branch distinguishes filtering before commitment
from filtering the committed packet. -/
theorem equal_display_different_commit (left right : String) (diff : left ≠ right) :
    (colored left).value = (colored right).value ∧
      ¬∀ σ, ([colored left, colored right].take 1).filter (fun p => agrees σ p.bindings) =
        ([colored left, colored right].filter (fun p => agrees σ p.bindings)).take 1 := by
  refine ⟨rfl, ?_⟩
  rw [once_filter_iff]
  intro dominates
  obtain ⟨head, selected, good⟩ :=
    dominates (assign right) (colored right).bindings (by simp)
      ((color_model right right).mpr rfl)
  have first : (colored left).bindings = head := Option.some.inj selected
  rw [← first] at good
  exact diff ((color_model left right).mp good).symm

/-- Folding is ordered even when collection preserves all multiplicities.
A missing step retains the previous accumulator. -/
theorem fold_order (left right : Atom) (diff : left ≠ right) (init : Atom) :
    foldAnswers (fun x _ => [x]) init [left, right] ≠
      foldAnswers (fun x _ => [x]) init [right, left] ∧
    foldAnswers (fun _ _ => []) init [left, right] = init := by
  exact ⟨Ne.symm diff, rfl⟩

/-- The pattern of a match and an arm containing a binder are both
fields. A second use in an outer operand forces a wider owner. -/
def pieces : List Field :=
  [⟨[1, 0], .expression [.symbol "p", .var "x"]⟩,
   ⟨[1, 1], .expression [.var "x", .var "y"]⟩,
   ⟨[1, 1, 0], .var "y"⟩]

theorem innermost_placement :
    owner [] "x" pieces = some [1] ∧ owner [] "y" pieces = some [1, 1] ∧
      owner [] "x" (⟨[2], .var "x"⟩ :: pieces) = some [] ∧ owner [] "z" pieces = none := by
  decide +kernel

/-- An incoming alias coalesces the two paths. A ground binding
eliminates its unknown altogether. -/
theorem alias_placement :
    owner [("x", .var "y")] "x" pieces = none ∧
    owner [("x", .var "y")] "y" pieces = some [1] ∧
    owner [("x", .symbol "N")] "x" pieces = none ∧
    owner [("x", .symbol "N")] "y" pieces = some [1, 1] := by
  decide +kernel

end Mettapedia.GSLT.Compilation.AnswerSearch.PacketScope.Controls
