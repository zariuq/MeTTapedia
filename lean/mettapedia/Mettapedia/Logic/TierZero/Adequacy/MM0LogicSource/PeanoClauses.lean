module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PlainInferences
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoPage
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.LiteralPage

/-!
# The inferences of the Peano page are the definitions and axioms of the table

The clause of a definition or of an axiom of `peano` is computed from its declaration (`LiteralPage.lean`).
`definitions_compared` and `axioms_compared` say that the 6 equations of the page are the clauses of the
definitions, and that its inferences are the clauses of the 26 axioms, each at its place.

There is one exception, `ax_12`: `x = a -> p -> A. x (x = a -> p)`. In MM0 the `x` in front is the variable that
the quantifier binds, so an instance can have any variable there, but no other term. The page has an unknown
`x:Nat` in its place, which can be any number: `pageTwelve`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding

/-! ## The clauses -/

/-- The declaration of an axiom. -/
def axiomAt (k : Nat) : TheoremDecl := (peano.theoremSignature k).getD ⟨[], [], tru⟩

/-- The clause of an axiom. -/
def axiomOf (k : Nat) : Option (AxiomClause peano.termSignature) := axiomClause peano.termSignature (axiomAt k)

/-- The defined terms, in the order of their definitions. -/
def defined : Fin 6 → Nat := ![2, 3, 6, 8, 9, 12]

/-- The clause of a definition. -/
def definitionOf (f : Nat) : Option (DefinitionClause peano.termSignature) :=
  (peano.definitions.lookup f).bind (definitionClause peano.termSignature f)

section
variable {W : Type} {e : W → List Nat × Nat} {Γ : List Nat}

/-- An implication over the table. -/
def implies (s t : TableTerm peano.termSignature e Γ wff) : TableTerm peano.termSignature e Γ wff :=
  .op (.inl ⟨0, ⟨[may wff, may wff], wff, ∅⟩, by kernel_rfl, rfl⟩) (.cons (bs := []) s (.cons (bs := []) t .nil))
end

/-- The unknowns of `ax_12` on the page: `x`, `a`, and `p` with an argument. -/
def twelve : Context := [may nat, may nat, .bound nat, may wff {2}]

/-- `x = a -> p[x] -> A. y (y = a -> p[y])`, for any number `x`. -/
def pageTwelve : AxiomClause peano.termSignature where
  arguments := twelve
  parameters := []
  premises := []
  sort := wff
  conclusion := implies ((form peano.termSignature twelve (eq (v 0) (v 1)) [] [] [] wff).get (by kernel_rfl))
    (implies (.op (.inr (.mk (2 : Fin 3))) (.cons (bs := []) (.op (.inr (.mk (0 : Fin 3))) .nil) .nil))
      ((form peano.termSignature twelve (al 2 (im (eq (v 2) (v 1)) (v 3))) [] [] [] wff).get (by kernel_rfl)))

/-- The clauses of the axioms as the page has them. -/
def pageAxiom (k : Nat) : Option (AxiomClause peano.termSignature) := if k = 12 then some pageTwelve else axiomOf k

/-! ## The comparison -/

/-- The inference at a position of the page says what a clause says. -/
def SaysAxiom (i : Fin 33) (c : Option (AxiomClause peano.termSignature)) : Prop :=
  ∃ r c', PlainReading.at? signature i = some r ∧ c = some c' ∧ SameAxiom listed r c'

/-- The equation at a position of the page is a definition. -/
def SaysDefinition (i : Fin 33) (c : Option (DefinitionClause peano.termSignature)) : Prop :=
  ∃ r c', PlainReading.at? signature i = some r ∧ c = some c' ∧ SameDefinition listed r c'

theorem saysAxiom_of {i : Fin 33} {c : Option (AxiomClause peano.termSignature)}
    (read : (PlainReading.at? signature i).isSome = true) (found : c.isSome = true)
    (same : SameAxiom listed ((PlainReading.at? signature i).get read) (c.get found)) : SaysAxiom i c :=
  ⟨_, _, (Option.some_get read).symm, (Option.some_get found).symm, same⟩

theorem saysDefinition_of {i : Fin 33} {c : Option (DefinitionClause peano.termSignature)}
    (read : (PlainReading.at? signature i).isSome = true) (found : c.isSome = true)
    (same : SameDefinition listed ((PlainReading.at? signature i).get read) (c.get found)) : SaysDefinition i c :=
  ⟨_, _, (Option.some_get read).symm, (Option.some_get found).symm, same⟩

/-- **The equations of the page are the definitions of the table**, in the same order. -/
theorem definitions_compared : ∀ j : Fin 6, SaysDefinition ⟨j.val + 1, by omega⟩ (definitionOf (defined j)) := by
  intro j
  fin_cases j <;> exact saysDefinition_of (by kernel_rfl) (by kernel_rfl)
    ⟨fun _ _ _ => by kernel_rfl, by kernel_rfl, fun _ _ _ _ => by kernel_rfl⟩

/-- **The inferences of the page are the axioms of the table**, in the same order; `ax_12` with an unknown for the
variable that its conclusion mentions. -/
theorem axioms_compared : ∀ k : Fin 26, SaysAxiom ⟨k.val + 7, by omega⟩ (pageAxiom k) := by
  intro k
  fin_cases k <;> exact saysAxiom_of (by kernel_rfl) (by kernel_rfl)
    ⟨by kernel_rfl, fun _ _ _ => by kernel_rfl, fun _ _ _ _ _ => by kernel_rfl, fun _ _ _ _ => by kernel_rfl⟩

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
