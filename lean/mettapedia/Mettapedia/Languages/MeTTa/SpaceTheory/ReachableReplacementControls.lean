module

public import Mettapedia.Languages.MeTTa.SpaceTheory.ReachableReplacement

/-!
# Why updates need an owner and a position

Two modules can contribute equal rows, or contribute the same word at
different inputs. A bag difference can count occurrences, but cannot
identify their owner. A first-answer consumer also distinguishes
replacement in place from removing and appending a whole block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Replacement.Controls

open Mettapedia.Languages.MeTTa.OSLFCore (Atom)
open Contributions EquationalLookupProtection

/-- Two contributions have distinct inputs at the same head. -/
def fact (input result : String) : Atom :=
  .expression [.symbol "=", .expression [.symbol "arity", .symbol input], .symbol result]

def plus := fact "plus" "two"
def own := fact "custom" "one"

def fromBoth (base : Bool) : List Atom := if base then [plus, plus] else [own]

theorem replace_extension :
    publish [true, false] (Function.update fromBoth false [plus]) = [plus, plus, plus] ∧
    publish [true, false] (Function.update fromBoth false []) = [plus, plus] ∧
    publish [true, false] (Function.update fromBoth true []) = [own] := by
  constructor
  · rw [show [true, false] = [true] ++ [false] from rfl, replace _ [] _ _ _ (by decide)]
    rfl
  · constructor <;> decide

/-- A flat updater cannot implement deletion by owner, even if it
knows the owner's name, the complete previous text and the new text. -/
theorem text_insufficient :
    ¬∃ update : List Atom → Bool → List Atom → List Atom,
      ∀ (rows : Bool → List Atom) (k : Bool) (next : List Atom),
        update (publish [true, false] rows) k next =
          publish [true, false] (Function.update rows k next) := by
  rintro ⟨update, works⟩
  let other (base : Bool) := if base then [plus] else [plus, own]
  have first := works fromBoth true []
  have second := works other true []
  have same : publish [true,false] fromBoth = publish [true,false] other := by decide
  rw [same, second] at first
  exact (by decide :
    publish [true,false] (Function.update other true []) ≠
      publish [true,false] (Function.update fromBoth true [])) first

theorem order_matters :
    ([plus, own] : List Atom).Perm [own, plus] ∧
    ([plus, own] : List Atom).head? ≠ [own, plus].head? :=
  ⟨List.Perm.swap _ _ _, by decide⟩

theorem different_bucket :
    Preserves [] [plus] [plus, own] [] (.rows (.definitions (some "eval"))) ∧
    ¬Preserves [] [plus] [plus, own] [] (.rows (.definitions (some "arity"))) := by
  change [plus, own].filter (Bucket.definitions (some "eval")).accepts =
      [plus].filter (Bucket.definitions (some "eval")).accepts ∧
    [plus, own].filter (Bucket.definitions (some "arity")).accepts ≠
      [plus].filter (Bucket.definitions (some "arity")).accepts
  decide

theorem losing_a_generator :
    ClosedClass [link] [] (call cold) ∧ ¬ClosedClass [] [link] (call cold) := by
  have trivialDirection : ClosedClass [link] [] (call cold) := by
    rintro _ _ _ ⟨_, _, _, mem, _⟩
    exact (List.not_mem_nil mem).elim
  exact ⟨trivialDirection, fun gains =>
    unchanged_head_does_not_protect_its_equation_class.2
      ((mutual_boundary ..).mpr ⟨gains,trivialDirection⟩)⟩

end Mettapedia.Languages.MeTTa.SpaceTheory.Reachable.Replacement.Controls
