module

public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.PeanoClauses
public import Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource.Substitution

/-!
# The theory of the file is the core with its definitions and axioms

Two specifications: `tablePage` has the clauses of the definitions and axioms of the table; `filePage` is what the
Peano page writes, that is, the same with `pageTwelve` for `ax_12`.

`file_theory` says that the theory which Lean reads from the file derives a sequent, with any further inferences,
exactly when the core derives it with the definitions and axioms of `filePage`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
open Mettapedia.Languages.MM0.Kernel hiding Theory
open Mettapedia.GSLT.LanguageDef.ModuleSource
open Mettapedia.GSLT.LanguageDef.Parametric
open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.OSLF.Binding
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.Interface.Frames (Frame)
open GuardedPremises (Query Facts)
open FamilyFormation (Reading Instances DerivesWith equation)

/-- If every inference of a definition can be read, these are its readings. -/
theorem readings_of_all {H : Sorts} {d : ParametricDecode.Declarations H} {R : FamilyFormation.Position d → Reading d}
    (all : ∀ i, FamilyFormation.reading d i = .ok (R i)) :
    FamilyFormation.readings d = .ok ((List.finRange _).map R) :=
  List.mapM_eq_ok_iff_forall₂.mpr (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun i _ => all i))

namespace Peano

variable {V : Type}

/-- There are no sort parameters. -/
def noSort : Parameter [] → Ty H V := fun x => absurd x.property List.not_mem_nil

theorem noSort_eq (σ : Parameter [] → Ty H V) : σ = noSort := funext fun x => absurd x.property List.not_mem_nil

/-- The definitions and axioms of the table. -/
def tablePage : Specification peano.termSignature where
  definitions := (List.finRange 6).filterMap fun j : Fin 6 => definitionOf (defined j)
  axioms := (List.finRange 26).filterMap fun k : Fin 26 => axiomOf k.val

theorem mem_table_axioms {c : AxiomClause peano.termSignature} :
    c ∈ tablePage.axioms ↔ ∃ k : Fin 26, axiomOf k.val = some c := by
  simp only [tablePage, List.mem_filterMap, List.mem_finRange, true_and]

/-- **What the page writes**: the definitions of the table, and its axioms with `pageTwelve` for `ax_12`. -/
def filePage : Specification peano.termSignature where
  definitions := (List.finRange 6).filterMap fun j : Fin 6 => definitionOf (defined j)
  axioms := (List.finRange 26).filterMap fun k : Fin 26 => pageAxiom k.val

theorem mem_definitions {c : DefinitionClause peano.termSignature} :
    c ∈ filePage.definitions ↔ ∃ j : Fin 6, definitionOf (defined j) = some c := by
  simp only [filePage, List.mem_filterMap, List.mem_finRange, true_and]

theorem mem_axioms {c : AxiomClause peano.termSignature} :
    c ∈ filePage.axioms ↔ ∃ k : Fin 26, pageAxiom k.val = some c := by
  simp only [filePage, List.mem_filterMap, List.mem_finRange, true_and]

theorem conversion_read : FamilyFormation.reading signature (0 : Fin 33) = .ok conversion := by kernel_rfl

/-- The places of the inferences: conversion, then the equations, then the axioms. -/
theorem places (i : Fin 33) : i = 0 ∨ (∃ j : Fin 6, i = ⟨j.val + 1, by omega⟩) ∨ ∃ k : Fin 26, i = ⟨k.val + 7, by omega⟩ := by
  obtain ⟨i, hi⟩ := i
  rcases Nat.lt_or_ge i 7 with low | high
  · rcases i with _ | j
    · exact .inl rfl
    · exact .inr (.inl ⟨⟨j, by omega⟩, rfl⟩)
  · exact .inr (.inr ⟨⟨i - 7, by omega⟩, Fin.ext (by simp only []; omega)⟩)

theorem all_read (i : Fin 33) : ∃ r, FamilyFormation.reading signature i = .ok r := by
  rcases places i with rfl | ⟨j, rfl⟩ | ⟨k, rfl⟩
  · exact ⟨_, conversion_read⟩
  · obtain ⟨r, _, read, _⟩ := definitions_compared j
    exact ⟨_, PlainReading.reading_eq read⟩
  · obtain ⟨r, _, read, _⟩ := axioms_compared k
    exact ⟨_, PlainReading.reading_eq read⟩

variable [DecidableEq V] {B : Frame (Constructor.signature (Terms constructors) V)}
  {C : GuardedPremises.Interpretation B} {D : Query Judged B → Prop}

/-- **The inferences of the file hold of a set of sequents exactly when conversion, the definitions and the axioms
do.** -/
theorem file_holds_iff :
    (∀ (i : Fin 33) (r : Reading signature), FamilyFormation.reading signature i = .ok r → r.Holds B C D) ↔
      (conversion (cs := constructors) (rs := rules)).Holds B C D ∧ (filePage.Written (layout noSort) B).Holds D := by
  constructor
  · intro holds
    refine ⟨holds 0 _ conversion_read, fun ps q rule all => ?_⟩
    cases rule with
    | definition mem hs θ =>
      obtain ⟨j, found⟩ := mem_definitions.mp mem
      obtain ⟨r, c, read, found', same⟩ := definitions_compared j
      obtain rfl := Option.some.inj (found'.symm.trans found)
      exact same.holds.mp (holds _ _ (PlainReading.reading_eq read)) _ noSort hs θ
    | «axiom» mem hs θ κ _ =>
      obtain ⟨k, found⟩ := mem_axioms.mp mem
      obtain ⟨r, c, read, found', same⟩ := axioms_compared k
      obtain rfl := Option.some.inj (found'.symm.trans found)
      exact same.holds.mp (holds _ _ (PlainReading.reading_eq read)) _ noSort hs θ κ all
  · rintro ⟨core, written⟩ i r read
    rcases places i with rfl | ⟨j, rfl⟩ | ⟨k, rfl⟩
    · obtain rfl := Except.ok.inj (conversion_read.symm.trans read)
      exact core
    · obtain ⟨r', c, read', found, same⟩ := definitions_compared j
      obtain rfl := Except.ok.inj ((PlainReading.reading_eq read').symm.trans read)
      refine same.holds.mpr fun Ω σ hs θ => ?_
      obtain rfl := noSort_eq σ
      exact written _ _ (.definition (mem_definitions.mpr ⟨j, found⟩) hs θ) (by simp)
    · obtain ⟨r', c, read', found, same⟩ := axioms_compared k
      obtain rfl := Except.ok.inj ((PlainReading.reading_eq read').symm.trans read)
      refine same.holds.mpr fun Ω σ hs θ κ all => ?_
      obtain rfl := noSort_eq σ
      refine written _ _ (.axiom (mem_axioms.mpr ⟨k, found⟩) hs θ κ ?_) all
      have none : ∀ {s : Nat}, Var (sorts c.arguments c.parameters ++ []) s → False := by
        rw [same.none]
        exact fun v => nomatch v
      exact ⟨fun v => (none v).elim, fun _ _ v => (none v).elim⟩

/-- **The theory that Lean reads from the file is the core with its definitions and axioms.** -/
theorem file_theory (I : Instances Judged B) (q : Query Judged B) :
    DerivesWith (FamilyFormation.reconstructed signature) B C I q ↔
      DerivesWith (FamilyFormation.reconstructed (page constructors)) B C
        (I ⊔ filePage.Written (layout noSort) B) q := by
  choose R read using all_read
  refine (FamilyFormation.derivesWith_iff_readings (readings_of_all (d := signature) (R := R) read) B C I q).trans
    (Iff.trans ?_ (derives_iff _ q).symm)
  constructor
  · intro least D closed both
    obtain ⟨further, written⟩ := (Instances.holds_sup _ _ _).mp both
    have core := closed_iff (C := C) (rs := rules).mpr closed
    refine least D core.1 (fun r mem => ?_) further
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact file_holds_iff.mpr ⟨core.2, written⟩ i _ (read i)
  · intro least D hypothesis holds further
    obtain ⟨core, written⟩ := file_holds_iff (C := C) (D := D).mp fun i r found => by
      obtain rfl := Except.ok.inj ((read i).symm.trans found)
      exact holds _ (List.mem_map_of_mem (List.mem_finRange i))
    exact least D (closed_iff.mp ⟨hypothesis, core⟩) ((Instances.holds_sup _ _ _).mpr ⟨further, written⟩)

end Peano

end Mettapedia.Logic.TierZero.Adequacy.MM0LogicSource
