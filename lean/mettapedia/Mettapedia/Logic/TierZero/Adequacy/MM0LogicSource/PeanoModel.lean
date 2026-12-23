module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoAgreement

/-!
# The clauses of the Peano page are true of the natural numbers

`standard` reads the terms of `peano.mm0` in the natural numbers: formulas as propositions, numbers as natural numbers
and sets as sets of natural numbers. `axiomMeaning` writes out what each axiom of the page says under this reading, for
arbitrary propositions, numbers and sets, and `axiomMeaning_eq` has the kernel compare it with the clauses.
`axioms_true` and `definitions_true` prove them.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.Languages.MM0.Kernel.Preterm
open Mettapedia.Languages.MM0.GSLTPresentation
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open HypotheticalJudgments (JudgmentAt)
open FamilyFormation (Instances DerivesWith EqualityLaw Equality equation equations)

/-! ## The reading -/

/-- A proposition, a number or a set of numbers. -/
inductive Meaning where
  | truth (p : Prop)
  | number (n : Nat)
  | collection (A : Nat → Prop)

namespace Meaning

instance : Unused Meaning := ⟨.number 0⟩

def holds : Meaning → Prop
  | .truth p => p
  | _ => False

def num : Meaning → Nat
  | .number n => n
  | _ => 0

def members : Meaning → Nat → Prop
  | .collection A => A
  | _ => fun _ => False

/-- The meaning is one for a sort of the table. -/
def Of : Nat → Meaning → Prop
  | 0, m => ∃ p, m = .truth p
  | 1, m => ∃ n, m = .number n
  | 2, m => ∃ A, m = .collection A
  | _ + 3, _ => True
end Meaning
open Meaning (Of)

/-- The meanings of the arguments of a term, as functions of the values of their bound variables. -/
abbrev Arguments := List ((Nat → Meaning) → Meaning)

/-- An argument without bound variables. -/
def argument (gs : Arguments) (j : Nat) : Meaning := gs.getD j (fun _ => junk) fun _ => junk

/-- An argument at a number. -/
def argumentAt (gs : Arguments) (j n : Nat) : Meaning := gs.getD j (fun _ => junk) fun _ => .number n

open Classical in
/-- The only element of a set, and zero if there is no such element. -/
noncomputable def theElement (A : Nat → Prop) : Nat := if h : ∃ a, ∀ n, A n ↔ n = a then h.choose else 0

/-- **What the terms of the table mean.** -/
noncomputable def standard : Nat → Arguments → Meaning
  | 0, gs => .truth ((argument gs 0).holds → (argument gs 1).holds)
  | 1, gs => .truth (¬ (argument gs 0).holds)
  | 2, gs => .truth ((argument gs 0).holds ∧ (argument gs 1).holds)
  | 3, gs => .truth ((argument gs 0).holds ↔ (argument gs 1).holds)
  | 4, _ => .truth True
  | 5, gs => .truth (∀ n, (argumentAt gs 0 n).holds)
  | 6, gs => .truth (∃ n, (argumentAt gs 0 n).holds)
  | 7, gs => .truth ((argument gs 0).num = (argument gs 1).num)
  | 8, gs => .truth ((argument gs 0).num ≠ (argument gs 1).num)
  | 9, gs => .truth (argumentAt gs 1 (argument gs 0).num).holds
  | 10, gs => .collection fun n => (argumentAt gs 0 n).holds
  | 11, gs => .truth ((argument gs 1).members (argument gs 0).num)
  | 12, gs => .truth (∀ n, (argument gs 0).members n ↔ (argument gs 1).members n)
  | 13, _ => .number 0
  | 14, gs => .number ((argument gs 0).num + 1)
  | 15, gs => .number (theElement (argument gs 0).members)
  | 16, gs => .number ((argument gs 0).num + (argument gs 1).num)
  | 17, gs => .number ((argument gs 0).num * (argument gs 1).num)
  | _ + 18, _ => junk

/-- The operations of the table. -/
noncomputable def standardTable : Algebra (tableSignature peano.termSignature) Meaning := fun o gs => standard o.symbol gs

/-- Meanings for the unknowns of a clause. -/
abbrev Unknown := Nat → List Meaning → Meaning

/-- What a formula of a clause says. -/
noncomputable abbrev clauseMeaning (T : Unknown) {arguments : Context} {Γ : List Nat} {s : Nat}
    (t : TableTerm peano.termSignature (unknowns arguments) Γ s) (ν : Valuation Γ Meaning) : Meaning :=
  value (withNames standardTable fun i => T i.val) t ν

/-- **What the axioms of the page say of the natural numbers**, for propositions, numbers and sets `T i`. -/
def axiomMeaning (T : Unknown) : Nat → Prop
  | 0 => (T 0 []).holds → (T 1 []).holds → (T 0 []).holds
  | 1 => ((T 0 []).holds → (T 1 []).holds → (T 2 []).holds) → ((T 0 []).holds → (T 1 []).holds) → (T 0 []).holds → (T 2 []).holds
  | 2 => (¬ (T 0 []).holds → ¬ (T 1 []).holds) → (T 1 []).holds → (T 0 []).holds
  | 3 => (T 1 []).holds
  | 4 => True
  | 5 => ∀ x, (T 0 [.number x]).holds
  | 6 => (∀ x, (T 0 [.number x]).holds → (T 1 [.number x]).holds) → (∀ x, (T 0 [.number x]).holds) → ∀ x, (T 1 [.number x]).holds
  | 7 => (T 0 []).holds → ∀ _x : Nat, (T 0 []).holds
  | 8 => ∃ x, x = (T 0 []).num
  | 9 => (T 0 []).num = (T 1 []).num → (T 0 []).num = (T 2 []).num → (T 1 []).num = (T 2 []).num
  | 10 => (¬ ∀ x, (T 0 [.number x]).holds) → ∀ _y : Nat, ¬ ∀ x, (T 0 [.number x]).holds
  | 11 => (∀ x y, (T 0 [.number x, .number y]).holds) → ∀ y x, (T 0 [.number x, .number y]).holds
  | 12 => (T 0 []).num = (T 1 []).num → (T 2 [T 0 []]).holds → ∀ y, y = (T 1 []).num → (T 2 [.number y]).holds
  | 13 => (T 1 [.number (T 0 []).num]).holds ↔ (T 1 [.number (T 0 []).num]).holds
  | 14 => (T 0 []).num = (T 1 []).num → (T 2 []).members (T 0 []).num → (T 2 []).members (T 1 []).num
  | 15 => (T 0 []).num + 1 ≠ 0
  | 16 => (T 0 []).num + 1 = (T 1 []).num + 1 ↔ (T 0 []).num = (T 1 []).num
  | 17 => (T 0 [.number 0]).holds → (∀ x, (T 0 [.number x]).holds → (T 0 [.number (x + 1)]).holds) → ∀ x, (T 0 [.number x]).holds
  | 18 => (∀ n, (T 0 []).members n ↔ n = (T 1 []).num) → theElement (T 0 []).members = (T 1 []).num
  | 19 => (¬ ∃ y, ∀ n, (T 0 []).members n ↔ n = y) → theElement (T 0 []).members = 0
  | 20 => (T 0 []).num = (T 1 []).num → (T 2 []).num = (T 3 []).num →
      (T 0 []).num + (T 2 []).num = (T 1 []).num + (T 3 []).num
  | 21 => (T 0 []).num = (T 1 []).num → (T 2 []).num = (T 3 []).num →
      (T 0 []).num * (T 2 []).num = (T 1 []).num * (T 3 []).num
  | 22 => (T 0 []).num + 0 = (T 0 []).num
  | 23 => (T 0 []).num + ((T 1 []).num + 1) = (T 0 []).num + (T 1 []).num + 1
  | 24 => (T 0 []).num * 0 = 0
  | 25 => (T 0 []).num * ((T 1 []).num + 1) = (T 0 []).num * (T 1 []).num + (T 0 []).num
  | _ => True

/-- The conclusions of the page's clauses say this. -/
theorem axiomMeaning_eq (T : Unknown) : ∀ (k : Fin 26) {c : AxiomClause peano.termSignature}, pageAxiom k.val = some c →
    ∀ ν : Valuation (sorts c.arguments c.parameters ++ []) Meaning, (clauseMeaning T c.conclusion ν).holds = axiomMeaning T k.val := by
  intro k c found ν
  fin_cases k <;> (obtain rfl := Option.some.inj found; kernel_rfl)

theorem theElement_eq {A : Nat → Prop} {a : Nat} (only : ∀ n, A n ↔ n = a) : theElement A = a := by
  have found : ∃ a, ∀ n, A n ↔ n = a := ⟨a, only⟩
  unfold theElement
  rw [dite_eq_left found]
  exact (only _).mp ((found.choose_spec _).mpr rfl)

/-- What the premises of an axiom say. -/
def premiseMeanings (T : Unknown) : Nat → List Prop
  | 3 => [Nat → (T 0 []).holds → (T 1 []).holds, Nat → (T 0 []).holds]
  | 5 => [∀ x, (T 0 [.number x]).holds]
  | _ => []

/-- The premises of the page's clauses say this, and their new variables stand for numbers. -/
theorem premiseMeanings_eq (T : Unknown) : ∀ (k : Fin 26) {c : AxiomClause peano.termSignature}, pageAxiom k.val = some c →
    ((c.premises.all fun p => (sorts c.arguments p.binders).all (· == nat)) = true) ∧
      ∀ ν : Valuation (sorts c.arguments c.parameters ++ []) Meaning,
        (c.premises.map fun p => ∀ x, (clauseMeaning T p.statement (MM0LogicSource.under _ (fun _ => .number x) ν)).holds) =
          premiseMeanings T k.val := by
  intro k c found
  fin_cases k <;> (obtain rfl := Option.some.inj found; exact ⟨by kernel_rfl, fun ν => by kernel_rfl⟩)

/-- **The axioms are true of the natural numbers.** -/
theorem axioms_true (T : Unknown) (k : Fin 26) (first : k.val = 12 → ∃ n, T 0 [] = .number n)
    (given : ∀ p ∈ premiseMeanings T k.val, p) : axiomMeaning T k.val := by
  fin_cases k
  · exact fun h _ => h
  · exact fun h g p => h p (g p)
  · exact fun h q => Classical.byContradiction fun p => h p q
  · exact given _ (.head _) 0 (given _ (.tail _ (.head _)) 0)
  · trivial
  · exact given _ (.head _)
  · exact fun h p x => h x (p x)
  · exact fun h _ => h
  · exact ⟨_, rfl⟩
  · exact fun h g => h.symm.trans g
  · exact fun h _ => h
  · exact fun h y x => h x y
  · intro same holds y equal
    obtain ⟨n, number⟩ := first rfl
    rw [number] at same holds
    rw [equal, ← same]
    exact holds
  · exact Iff.rfl
  · exact fun same holds => same ▸ holds
  · exact Nat.succ_ne_zero _
  · exact Nat.succ_inj
  · exact fun zero step x => Nat.rec zero step x
  · exact theElement_eq
  · exact fun none => dite_eq_right none
  · intro h g
    show _ + _ = _ + _
    rw [h, g]
  · intro h g
    show _ * _ = _ * _
    rw [h, g]
  · exact Nat.add_zero _
  · exact (Nat.add_assoc _ _ _).symm
  · exact Nat.mul_zero _
  · exact Nat.mul_succ _ _

/-- The arguments of a term when each of them is an unknown, applied to its own variables. -/
def ownArguments (T : Unknown) (arguments : Context) : Arguments :=
  List.ofFn fun i : Fin (regularPositions arguments).length => fun vs =>
    T i.val ((List.range (unknowns arguments i).1.length).map vs)

/-- What the right sides of the definitions say. -/
def definedMeaning (T : Unknown) : Nat → Meaning
  | 2 => .truth (¬ ((T 0 []).holds → ¬ (T 1 []).holds))
  | 3 => .truth (((T 0 []).holds → (T 1 []).holds) ∧ ((T 1 []).holds → (T 0 []).holds))
  | 6 => .truth (¬ ∀ x, ¬ (T 0 [.number x]).holds)
  | 8 => .truth (¬ (T 0 []).num = (T 1 []).num)
  | 9 => .truth (∀ y, y = (T 0 []).num → ∀ x, x = y → (T 1 [.number x]).holds)
  | 12 => .truth (∀ x, (T 0 []).members x ↔ (T 1 []).members x)
  | _ => junk

theorem definedMeaning_eq (T : Unknown) : ∀ (j : Fin 6) {c : DefinitionClause peano.termSignature},
    definitionOf (defined j) = some c → ∀ ν : Valuation [] Meaning,
      clauseMeaning T c.right ν = definedMeaning T (defined j) := by
  intro j c found ν
  fin_cases j <;> (obtain rfl := Option.some.inj found; kernel_rfl)

/-- What the left sides of the definitions say. -/
def termMeaning (T : Unknown) : Nat → Meaning
  | 2 => .truth ((T 0 []).holds ∧ (T 1 []).holds)
  | 3 => .truth ((T 0 []).holds ↔ (T 1 []).holds)
  | 6 => .truth (∃ x, (T 0 [.number x]).holds)
  | 8 => .truth ((T 0 []).num ≠ (T 1 []).num)
  | 9 => .truth (T 1 [.number (T 0 []).num]).holds
  | 12 => .truth (∀ x, (T 0 []).members x ↔ (T 1 []).members x)
  | _ => junk

theorem termMeaning_eq (T : Unknown) : ∀ (j : Fin 6) {c : DefinitionClause peano.termSignature},
    definitionOf (defined j) = some c →
      standard c.symbol (ownArguments T c.declaration.arguments) = termMeaning T (defined j) := by
  intro j c found
  fin_cases j <;> (obtain rfl := Option.some.inj found; kernel_rfl)

/-- **The definitions are true.** -/
theorem definitions_true (T : Unknown) (j : Fin 6) : termMeaning T (defined j) = definedMeaning T (defined j) := by
  fin_cases j
  · exact congrArg Meaning.truth (propext (by tauto))
  · exact congrArg Meaning.truth (propext _root_.iff_def)
  · exact congrArg Meaning.truth (propext (by simp))
  · rfl
  · exact congrArg Meaning.truth (propext ⟨fun h y same x equal => equal ▸ same ▸ h, fun h => h _ rfl _ rfl⟩)
  · rfl

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Peano
