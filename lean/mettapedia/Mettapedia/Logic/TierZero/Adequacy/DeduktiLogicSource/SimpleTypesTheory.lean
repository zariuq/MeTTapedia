module

public import Mettapedia.GSLT.Dedukti.OrthogonalCheck
public import Mettapedia.GSLT.Dedukti.Phenomena

/-!
# Simple type theory in the λΠ-calculus modulo rewriting

`simpleTypes` is the signature of minimal simple type theory given by F. Blanqui, G. Dowek, E. Grienenberger,
G. Hondet and F. Thiré, *A modular construction of type theories*, Logical Methods in Computer Science 19(1), 2023,
Sections 3.2 to 3.5, 3.9, 3.10 and 5.4: the constants `Set`, `El`, `Prop`, `Prf`, `⇒`, `∀`, `ι`, `o` and `⤳` with
their types, and the four rewrite rules of `⇒`, `∀`, `o` and `⤳`. The names `⇒`, `∀`, `ι` and `⤳` are spelled `imp`,
`all`, `i` and `arr`.

The paper also declares `I : Type`, with the rule `El ι ⟶ I`. This is left out here: `I` is only a second name for
`El ι`. Section 5.4 of the paper mentions the shorter form.

Its declared types are closed, there are no definitions, the four rules pass the test for orthogonal rules, and so
reduction is confluent (`confluent`).
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
open Mettapedia.GSLT.LanguageDef
open Mettapedia.GSLT.LanguageDef.LFTyping (Sig Decl lookupBody)
open Mettapedia.GSLT.Dedukti

/-! ## Terms -/

namespace Calculus

/-- `Set`, the type of the simple types. -/
def set : LF.Term := .con "Set"
/-- `El a`, the type of the terms of the simple type `a`. -/
def el (a : LF.Term) : LF.Term := .app (.con "El") a
/-- `Prop`, the type of the propositions. -/
def prop : LF.Term := .con "Prop"
/-- `Prf p`, the type of the proofs of `p`. -/
def prf (p : LF.Term) : LF.Term := .app (.con "Prf") p
/-- `p ⇒ q`. -/
def imp (p q : LF.Term) : LF.Term := .app (.app (.con "imp") p) q
/-- `∀ a p`: the predicate `p` holds of every term of the simple type `a`. -/
def all (a p : LF.Term) : LF.Term := .app (.app (.con "all") a) p
/-- `i`, the simple type of the individuals. -/
def i : LF.Term := .con "i"
/-- `o`, the simple type of the propositions. -/
def o : LF.Term := .con "o"
/-- `a ⤳ b`, the simple type of the functions from `a` to `b`. -/
def arr (a b : LF.Term) : LF.Term := .app (.app (.con "arr") a) b

end Calculus

open Calculus

/-! ## The signature -/

/-- The nine constants with their types. In `Πx:Set. (El x → Prop) → Prop` index `0` is `x`. -/
def declarations : Sig :=
  [.const "Set" (.srt .type),
    .const "El" (.pi set (.srt .type)),
    .const "Prop" (.srt .type),
    .const "Prf" (.pi prop (.srt .type)),
    .const "imp" (.pi prop (.pi prop prop)),
    .const "all" (.pi set (.pi (.pi (el (.var 0)) prop) prop)),
    .const "i" set,
    .const "o" set,
    .const "arr" (.pi set (.pi set set))]

/-! In a rule the pattern variables `x` and `y` are the indices `1` and `0`. Below the product of a right side, index
`0` is its variable, and `x` and `y` are `2` and `1`. The bound variable does not occur in `Prf x → Prf y`. -/

/-- `Prf (x ⇒ y) ⟶ Prf x → Prf y`. -/
def impRule : RewriteRule := ⟨prf (imp (.var 1) (.var 0)), .pi (prf (.var 1)) (prf (.var 1))⟩
/-- `Prf (∀ x p) ⟶ Πz:El x. Prf (p z)`. -/
def allRule : RewriteRule :=
  ⟨prf (all (.var 1) (.var 0)), .pi (el (.var 1)) (prf (.app (.var 1) (.var 0)))⟩
/-- `El o ⟶ Prop`. -/
def oRule : RewriteRule := ⟨el o, prop⟩
/-- `El (x ⤳ y) ⟶ El x → El y`. -/
def arrRule : RewriteRule := ⟨el (arr (.var 1) (.var 0)), .pi (el (.var 1)) (el (.var 1))⟩

/-- The four rewrite rules. -/
def rewriteRules : List RewriteRule := [impRule, allRule, oRule, arrRule]

/-- **Simple type theory**, as a theory of the λΠ-calculus modulo rewriting. -/
def _root_.Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.simpleTypes : Theory :=
  Theory.ofSig declarations rewriteRules

/-! ## Closed types, no definitions, orthogonal rules -/

/-- No constant has a definition. -/
theorem undefined (name : String) : simpleTypes.body name = none := by
  simp [simpleTypes, Theory.ofSig, declarations, lookupBody]

theorem closedBodies : simpleTypes.ClosedBodies := fun name _ defined => by
  rw [undefined name] at defined
  cases defined

/-- The declared types, one by one. -/
theorem declared {name : String} {type : LF.Term} (found : simpleTypes.constType name = some type) :
    Decl.const name type ∈ declarations := by
  rcases Phenomena.lookupType_mem found with member | ⟨_, member⟩
  · exact member
  · simp [declarations] at member

theorem closedTypes : simpleTypes.ClosedTypes := by
  intro name type found
  have member := declared found
  simp only [declarations, List.mem_cons, Decl.const.injEq, List.not_mem_nil, or_false] at member
  rcases member with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ |
    ⟨_, rfl⟩ <;>
    exact wellScoped_of_test _ 0 (by decide)

/-- **The four rules pass the test for orthogonal rules**: every left side is a linear algebraic pattern, and no two
left sides overlap. -/
theorem check : orthogonalCheck rewriteRules = true := by decide

theorem orthogonal : simpleTypes.Orthogonal :=
  orthogonal_of_check rewriteRules (fun _ member => member) undefined check

/-- **Reduction is confluent.** -/
theorem confluent : Mettapedia.Logic.Relation.Confluent (Step simpleTypes) :=
  confluent_of_orthogonal orthogonal

theorem headed : simpleTypes.Headed := orthogonal.leftAlgebraic.headed

end Mettapedia.Logic.TierZero.Adequacy.DeduktiLogicSource.SimpleTypes
