module

public import Mettapedia.Languages.Megalodon.ComparisonTextAdequacy

@[expose] public section

/-!
# Controls: what a run of the emitted program finds

`ComparisonTextAdequacy` says that a run of the program emitted for Megalodon's conversion finds what the comparison
derived from the module decides. Here are some questions with their verdicts: beta, a definition, the eta of terms and of
types, and what is none of them. A run that finds one verdict never finds the other.
-/

set_option autoImplicit false

namespace Mettapedia.Languages.Megalodon.ComparisonText.Controls

open Mettapedia.Languages.Megalodon.RuleModuleBindings (UNat Name Tp Tm)
open Mettapedia.Languages.Megalodon.RuleModuleLazyConv
open Mettapedia.GSLT.Control.Comparison.Language (decides_of_answer)
open AuthoredTerms
open AuthoredConversion (Places authored definitions)

/-- The letters of a name. -/
def letters : Name → List Char
  | .nil => []
  | .o n => 'o' :: letters n
  | .i n => 'i' :: letters n

theorem letters_injective : Function.Injective letters := by
  intro m
  induction m with
  | nil => intro n same; cases n <;> simp_all [letters]
  | o m ih =>
    intro n same
    cases n with
    | o n => exact congrArg Name.o (ih (by simpa [letters] using same))
    | _ => simp [letters] at same
  | i m ih =>
    intro n same
    cases n with
    | i n => exact congrArg Name.i (ih (by simpa [letters] using same))
    | _ => simp [letters] at same

/-- One way to spell the names. -/
def spelling : Spelling where
  name n := String.ofList (letters n)
  index i := String.ofList (List.replicate i.toNat 'p')
  name_injective m n same := letters_injective (String.ofList_injective same)
  index_injective i j same := UNat.toNat_injective (by
    simpa using congrArg List.length (String.ofList_injective same))

/-- The places of a closed question. -/
def top : Places := ⟨id, id, Function.injective_id, Function.injective_id⟩

/-- One definition: the identity on propositions. -/
def one : TermTrie := .node (.defn (.arr .prop .prop) (.lam .prop (.db .z))) .z .nil .nil

theorem one_closed : ClosedProtDefs one := by
  intro n a b found
  cases n with
  | nil => obtain ⟨-, rfl⟩ : _ ∧ Tm.lam .prop (.db .z) = b := by simpa [one, ttGetFn] using found
           decide
  | o n => simp [one, ttGetFn] at found
  | i n => simp [one, ttGetFn] at found

/-- The verdict of a run, computed by the comparison. -/
theorem finds {a b : Tm} {r : Bool} (closedA : tmBindClosed a = true) (closedB : tmBindClosed b = true) (n : ℕ)
    (found : (authored (definitions spelling one)).language.answer n (top.write spelling a) (top.write spelling b) = some r) :
    Finds spelling one top a b r ∧ ¬ Finds spelling one top a b !r := by
  have decided := decides_of_answer found
  refine ⟨(finds_iff one_closed top closedA closedB).mpr decided, fun other => ?_⟩
  have := ((finds_iff one_closed top closedA closedB).mp other).unique decided
  cases r <;> simp at this

/-- The verdict on a question over `one` is `r`, and no run finds the other. -/
private abbrev Verdict (a b : Tm) (r : Bool) : Prop := Finds spelling one top a b r ∧ ¬ Finds spelling one top a b !r

private abbrev x : Tm := .db .z
private abbrev p : Tm := .prim .z
private abbrev q : Tm := .prim (.s .z)
private abbrev identity : Tm := .named .nil
private abbrev undefined : Tm := .named (.o .nil)
private abbrev a : Tp := .var .z

/-! ## What is convertible -/

-- the beta
example : Verdict (.app (.lam .prop x) p) p true := finds rfl rfl 100 (by decide +kernel)
-- a definition
example : Verdict (.app identity p) p true := finds rfl rfl 100 (by decide +kernel)
-- the eta of terms: `fun x => p x` is `p`
example : Verdict (.lam .prop (.app p x)) p true := finds rfl rfl 100 (by decide +kernel)
-- the eta of types: `Fun a => p [a]` is `p`
example : Verdict (.typeLam (.typeApp p a)) p true := finds rfl rfl 100 (by decide +kernel)
-- a name without a definition is itself
example : Verdict undefined undefined true := finds rfl rfl 100 (by decide +kernel)

/-! ## What is not -/

-- two constants
example : Verdict p q false := finds rfl rfl 100 (by decide +kernel)
-- `fun x => x x` is not `p`, nor is `fun x => p x x`: the bound variable is used
example : Verdict (.lam .prop (.app x x)) p false := finds rfl rfl 100 (by decide +kernel)
example : Verdict (.lam .prop (.app (.app p x) x)) p false := finds rfl rfl 100 (by decide +kernel)
-- `Fun a => p [a] [a]` is not `p`
example : Verdict (.typeLam (.typeApp (.typeApp p a) a)) p false := finds rfl rfl 100 (by decide +kernel)
-- a defined name is not one without a definition
example : Verdict identity undefined false := finds rfl rfl 100 (by decide +kernel)

end Mettapedia.Languages.Megalodon.ComparisonText.Controls
