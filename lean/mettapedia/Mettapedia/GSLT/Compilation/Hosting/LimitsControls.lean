module

public import Mettapedia.GSLT.Compilation.Hosting.Limits.Decision

/-!
# Each hypothesis of the decision theorem is needed

`Limits.decidable_of_weak` asks five things of a weak correspondence:

* a function computable on codes lists the successors of the related states;
* a function computable on codes gives every source term a related state;
* `related` is decidable on codes;
* `shows` is decidable on codes;
* `potential` is computable on codes.

For each of them, a weak correspondence here meets the four others. Its source has a one-step relation that is not
decidable on codes, so by the theorem it fails the fifth. Every source is the halting of programs on the input `0`
(`ComputabilityClasses.haltingTheory`) or a variant of it.

* **Successor lists** (`fuelHosting`, `fuel_no_lists`). The target is `ComputabilityClasses.fuelTheory`, where a
  program steps to the fuel at which it first returns. Its one-step relation is decidable on codes and every state
  has at most one successor (`fuelTheory_branching`), yet no function computable on codes lists the successors of
  the related states. Finite branching and a decidable target step do not bound the search; computable lists do.
* **`related`** (`markHosting`, `mark_related_not_decidable`). Every program steps once to its mark in the target
  (`markTheory`). The step is silent when the program does not halt and observed when it halts; only `related`
  tells the two apart.
* **`shows`** (`choiceHosting`, `choice_shows_not_decidable`). The source steps a program to `1` when it halts and
  to `2` when it does not (`choiceTheory`). Both are hosted by the same marked state, and only `shows` tells which.
* **`potential`** (`searchHosting`, `search_potential_not_computable`). The source also steps every program to
  itself (`loopTheory`). The target counts fuel upwards, and moves to a halted state once the program halts within
  the fuel (`searchTheory`). A count is always observed as the source's step to itself, and before the least
  halting fuel it is also silent: the potential is the fuel left until the program halts, which is not computable.
* **The related state** (`hiddenHosting`, `hidden_no_host`). The target has a waiting state of each program that
  does not halt, and a state of each program at the fuel at which it first returns (`hiddenTheory`). Every source
  term has a related state, and `related` and `shows` are decidable on codes, but no function computable on codes
  finds a related state. The codes of the target's terms are not enumerable; when they are Mathlib's encodings, a
  related state is always found by search (`Limits.host_of_encoded`), so this hypothesis is needed only for such
  targets.

`fuelHosting`, `choiceHosting` and `hiddenHosting` are strict (`Hosting.Strict`), so they also show the hypotheses
of `Limits.decidable_of_strict` needed. `markHosting` and `searchHosting` are not strict: `related` and `potential`
are needed only because of silent steps.
-/


@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.Hosting.Limits.Controls

open Mettapedia.Computability
open Mettapedia.GSLT
open Mettapedia.GSLT.ComputabilityClasses
open Mettapedia.GSLT.ComputabilityExamples (firstFuel halts_iff_firstFuel firstFuel_unique)
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Representation.Hosting
  (WeakCorrespondence SilentStep)
open Nat.Partrec (Code)

/-! ## Programs and fuel -/

/-- The program `c` returns on the input `0` within the fuel `n`. -/
abbrev HaltsWithin (c : Code) (n : ℕ) : Prop := (c.evaln n 0).isSome = true

theorem haltsWithin_primrec : Primrec fun p : Code × ℕ => (p.1.evaln p.2 0).isSome :=
  Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair (Primrec.const 0)))

theorem haltsWithin_mono {c : Code} {m n : ℕ} (le : m ≤ n) (within : HaltsWithin c m) : HaltsWithin c n := by
  obtain ⟨value, seen⟩ := Option.isSome_iff_exists.mp within
  exact Option.isSome_iff_exists.mpr ⟨value, Code.evaln_mono le seen⟩

theorem halts_of_haltsWithin {c : Code} {n : ℕ} (within : HaltsWithin c n) : (c.eval 0).Dom := by
  obtain ⟨value, seen⟩ := Option.isSome_iff_exists.mp within
  exact Part.dom_iff_mem.mpr ⟨value, Code.evaln_sound seen⟩

theorem exists_haltsWithin {c : Code} (halts : (c.eval 0).Dom) : ∃ n, HaltsWithin c n := by
  obtain ⟨value, returned⟩ := Part.dom_iff_mem.mp halts
  obtain ⟨later, seen⟩ := Code.evaln_complete.mp returned
  exact ⟨later, Option.isSome_iff_exists.mpr ⟨value, seen⟩⟩

/-- The least fuel within which the program returns on `0`, or `0` when it does not return. -/
noncomputable def firstHalt (c : Code) : ℕ :=
  haveI := Classical.propDecidable (∃ n, HaltsWithin c n)
  if found : ∃ n, HaltsWithin c n then Nat.find found else 0

theorem firstHalt_spec {c : Code} (halts : (c.eval 0).Dom) :
    HaltsWithin c (firstHalt c) ∧ ∀ m < firstHalt c, ¬ HaltsWithin c m := by
  have found := exists_haltsWithin halts
  unfold firstHalt
  rw [dite_eq_left found]
  exact ⟨Nat.find_spec found, fun m lt => Nat.find_min found lt⟩

/-- The test that the program first returns at this fuel. -/
def firstFuelTest (p : Code × ℕ) : Bool := (p.1.evaln (p.2 + 1) 0).isSome && !(p.1.evaln p.2 0).isSome

theorem firstFuelTest_primrec : Primrec firstFuelTest :=
  Primrec.and.comp
    (Primrec.option_isSome.comp (Code.primrec_evaln.comp (((Primrec.succ.comp Primrec.snd).pair Primrec.fst).pair
      (Primrec.const 0))))
    (Primrec.not.comp (Primrec.option_isSome.comp (Code.primrec_evaln.comp ((Primrec.snd.pair Primrec.fst).pair
      (Primrec.const 0)))))

theorem firstFuelTest_iff (c : Code) (n : ℕ) : firstFuelTest (c, n) = true ↔ firstFuel c n := by
  simp [firstFuelTest, firstFuel]

/-- **A one-step relation that says whether a program halts is not decidable on codes.** On terms coded by
Mathlib's encodings, if a step between two computable images of a program holds exactly when the program halts on
`0`, the one-step relation is not decidable on codes. -/
theorem not_decidable_of_halting {G : GSLT.{0}} [Primcodable G.Term] [Coded G.Term]
    (codes : ∀ t : G.Term, code t = Encodable.encode t) {program result : Code → G.Term}
    (programComputable : Computable program) (resultComputable : Computable result)
    (halting : ∀ c, G.Step (program c) (result c) ↔ (c.eval 0).Dom) : ¬ DecidableSteps G := by
  intro onCodes
  obtain ⟨test, computable, spec⟩ :=
    ComputablePred.computable_iff.mp ((decidableOnCodes_iff codes codes G.Step).mp onCodes)
  apply ComputablePred.halting_problem 0
  refine ComputablePred.computable_iff.mpr
    ⟨fun c => test (program c, result c), computable.comp (programComputable.pair resultComputable), ?_⟩
  funext c
  exact (propext (halting c)).symm.trans (congrFun spec (program c, result c))

/-- The test that two programs with an input are equal. -/
def sameTest (p : (Code × ℕ) × (Code × ℕ)) : Bool := decide (Encodable.encode p.2 = Encodable.encode p.1)

theorem sameTest_primrec : Primrec sameTest :=
  (Primrec.eq.comp (Primrec.encode.comp Primrec.snd) (Primrec.encode.comp Primrec.fst)).decide

theorem sameTest_iff (a t : Code × ℕ) : sameTest (a, t) = true ↔ t = a := by
  rw [sameTest, decide_eq_true_iff, Encodable.encode_inj]

/-! ## Successor lists: the fuel at which a program first returns -/

section Fuel

/-- The state of the fuel theory that shows the halted term `(c, 1)`: the fuel, plus one, at which `c` first
returns. -/
def FuelShows (a t : Code × ℕ) : Prop := a.2 = 1 ∧ t.1 = a.1 ∧ t.2 ≠ 0 ∧ firstFuel a.1 (t.2 - 1)

/-- **Halting, hosted on the fuel at which a program first returns.** A term is hosted by itself; the step of a
program that halts is the fuel theory's step to the fuel at which it first returns. -/
def fuelHosting : WeakCorrespondence haltingTheory fuelTheory where
  related a t := (t : Code × ℕ) = a ∨ FuelShows a t
  shows := FuelShows
  shows_unique := by
    rintro ⟨c, n⟩ ⟨d, m⟩ t ⟨first, same, -, -⟩ ⟨second, same', -, -⟩
    simp only at first second same same'
    rw [first, second, ← same, ← same']
  potential _ _ := 0
  readStep := by
    rintro a t t' (rfl | ⟨-, -, nonzero, -⟩) ⟨zero, sameCode, nonzero', first⟩
    · refine Or.inr ⟨(t.1, 1), ⟨zero, rfl, (halts_iff_firstFuel _).mpr ⟨_, first⟩⟩, Or.inr ?_, ?_⟩ <;>
        exact ⟨rfl, sameCode, nonzero', first⟩
    · exact absurd zero nonzero
  forward := by
    rintro a b t (rfl | ⟨one, -⟩) ⟨zero, rfl, halts⟩
    · obtain ⟨n, first⟩ := (halts_iff_firstFuel _).mp halts
      refine ⟨t, (t.1, n + 1), .refl, ⟨zero, rfl, Nat.succ_ne_zero n, first⟩, Or.inr ?_, ?_⟩ <;>
        exact ⟨rfl, rfl, Nat.succ_ne_zero n, first⟩
    · exact absurd (one.symm.trans zero) (by decide)

theorem fuelHosting_strict : Strict fuelHosting := fun _ _ _ => rfl

/-- **The fuel theory is finitely branching**: every state has at most one successor. -/
theorem fuelTheory_branching (t : fuelTheory.Term) : {t' | fuelTheory.Step t t'}.Subsingleton := by
  rintro ⟨c, n⟩ ⟨zero, same, nonzero, first⟩ ⟨c', n'⟩ ⟨-, same', nonzero', first'⟩
  simp only at same same' nonzero nonzero' first first'
  have fuel := firstFuel_unique _ first first'
  rw [same, same']
  congr 1
  omega

/-- The identity hosts every term. -/
theorem fuelHosting_host : CodeComputable (fun a : haltingTheory.Term => (a : fuelTheory.Term)) ∧
    ∀ a, fuelHosting.related a a :=
  ⟨⟨id, Computable.id, fun _ => rfl⟩, fun _ => Or.inl rfl⟩

/-- The test of `FuelShows`. -/
def fuelShowsTest (p : (Code × ℕ) × (Code × ℕ)) : Bool :=
  decide (p.1.2 = 1) && decide (Encodable.encode p.2.1 = Encodable.encode p.1.1) && !decide (p.2.2 = 0) &&
    firstFuelTest (p.1.1, p.2.2 - 1)

theorem fuelShowsTest_primrec : Primrec fuelShowsTest :=
  Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
    (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)).decide
    (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).decide)
    (Primrec.not.comp (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)).decide))
    (firstFuelTest_primrec.comp ((Primrec.fst.comp Primrec.fst).pair
      (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))

theorem fuelShowsTest_iff (a t : Code × ℕ) : fuelShowsTest (a, t) = true ↔ FuelShows a t := by
  simp only [fuelShowsTest, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not,
    firstFuelTest_iff, Encodable.encode_inj, FuelShows, and_assoc]

/-- The test of the relation of `fuelHosting`. -/
def fuelRelatedTest (p : (Code × ℕ) × (Code × ℕ)) : Bool := sameTest p || fuelShowsTest p

theorem fuelRelatedTest_iff (a t : Code × ℕ) : fuelRelatedTest (a, t) = true ↔ (t = a ∨ FuelShows a t) := by
  rw [fuelRelatedTest, Bool.or_eq_true, sameTest_iff, fuelShowsTest_iff]

theorem fuelHosting_related_decidable : DecidableOnCodes fuelHosting.related :=
  decidableOnCodes_of_computable (γ := haltingTheory.Term) (δ := fuelTheory.Term) code_eq_encode code_eq_encode
    (test := fuelRelatedTest) (Primrec.or.comp sameTest_primrec fuelShowsTest_primrec).to_comp fuelRelatedTest_iff

theorem fuelHosting_shows_decidable : DecidableOnCodes fuelHosting.shows :=
  decidableOnCodes_of_computable (γ := haltingTheory.Term) (δ := fuelTheory.Term) code_eq_encode code_eq_encode
    (test := fuelShowsTest) fuelShowsTest_primrec.to_comp fuelShowsTest_iff

theorem fuelHosting_potential_computable : CodeComputable₂ fuelHosting.potential :=
  CodeComputable.const 0

/-- **Successor lists are needed.** The fuel hosting meets every other hypothesis of `decidable_of_weak`; its target
has a decidable one-step relation and at most one successor per state; its source is not decidable. So no function
computable on codes lists the successors of the related states. -/
theorem fuel_no_lists :
    ¬ ∃ next : fuelTheory.Term → List fuelTheory.Term, CodeComputable next ∧
      ∀ ⦃a : haltingTheory.Term⦄ ⦃t : fuelTheory.Term⦄, fuelHosting.related a t →
        ∀ t', t' ∈ next t ↔ fuelTheory.Step t t' := by
  rintro ⟨next, nextComputable, lists⟩
  exact haltingTheory_not_decidable (decidable_of_weak fuelHosting nextComputable lists fuelHosting_host.1
    fuelHosting_host.2 fuelHosting_related_decidable fuelHosting_shows_decidable fuelHosting_potential_computable)

end Fuel

/-! ## `related`: a mark that is silent unless the program halts -/

section Mark

/-- A program `(c, 0)` steps to its mark `(c, 1)`, whether or not it halts. -/
def markTheory : GSLT.{0} where
  Term := Code × ℕ
  equations := equality _
  rewrites x y := x.2 = 0 ∧ y = (x.1, 1)
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

instance : Primcodable markTheory.Term := inferInstanceAs (Primcodable (Code × ℕ))

instance : Coded markTheory.Term := inferInstanceAs (Coded (Code × ℕ))

/-- The successors of a state of the mark theory. -/
def markNext (t : Code × ℕ) : List (Code × ℕ) := if t.2 = 0 then [(t.1, 1)] else []

theorem markNext_primrec : Primrec markNext :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0))
    (Primrec.list_cons.comp (Primrec.fst.pair (Primrec.const 1)) (Primrec.const [])) (Primrec.const [])

theorem markNext_spec (s t : Code × ℕ) : t ∈ markNext s ↔ s.2 = 0 ∧ t = (s.1, 1) := by
  unfold markNext
  by_cases zero : s.2 = 0 <;> simp [zero]

/-- The mark theory has successor lists computable on codes. -/
theorem markTheory_successors : ComputableSuccessors markTheory :=
  ⟨markNext, codeComputable_of_computable (γ := markTheory.Term) (δ := List markTheory.Term) code_eq_encode
    (code_list_of_encode code_eq_encode) markNext_primrec.to_comp, markNext_spec⟩

/-- `markHosting` relates a term to itself, and a program that does not halt to its mark. -/
def MarkRelated (a t : Code × ℕ) : Prop := t = a ∨ (a.2 = 0 ∧ t = (a.1, 1) ∧ ¬ (a.1.eval 0).Dom)

/-- **Halting, hosted on the mark.** The mark of a program is silent when the program does not halt, and shows the
halted term when it halts. -/
def markHosting : WeakCorrespondence haltingTheory markTheory where
  related := MarkRelated
  shows a t := (t : Code × ℕ) = a
  shows_unique := by
    intro a b t first second
    exact first.symm.trans second
  potential _ t := if (t : Code × ℕ).2 = 0 then 1 else 0
  readStep := by
    intro a t t' related step
    obtain ⟨zero, rfl⟩ := step
    rcases related with same | ⟨-, same, -⟩
    · subst same
      by_cases halts : (t.1.eval 0).Dom
      · exact Or.inr ⟨(t.1, 1), ⟨zero, rfl, halts⟩, Or.inl rfl, rfl⟩
      · refine Or.inl ⟨Or.inr ⟨zero, rfl, halts⟩, ?_⟩
        simp [zero]
    · rw [same] at zero
      exact absurd zero Nat.one_ne_zero
  forward := by
    intro a b t related step
    obtain ⟨zero, rfl, halts⟩ := step
    rcases related with same | ⟨-, -, notHalts⟩
    · subst same
      exact ⟨t, (t.1, 1), .refl, ⟨zero, rfl⟩, Or.inl rfl, rfl⟩
    · exact absurd halts notHalts

/-- The identity hosts every term. -/
theorem markHosting_host : CodeComputable (fun a : haltingTheory.Term => (a : markTheory.Term)) ∧
    ∀ a, markHosting.related a a :=
  ⟨⟨id, Computable.id, fun _ => rfl⟩, fun _ => Or.inl rfl⟩

theorem markHosting_shows_decidable : DecidableOnCodes markHosting.shows :=
  decidableOnCodes_of_computable (γ := haltingTheory.Term) (δ := markTheory.Term) code_eq_encode code_eq_encode
    (test := sameTest) sameTest_primrec.to_comp sameTest_iff

theorem markHosting_potential_computable : CodeComputable₂ markHosting.potential :=
  codeComputable_of_computable (γ := haltingTheory.Term × markTheory.Term) (δ := ℕ) (fun _ => rfl) (fun _ => rfl)
    (f := fun p : (Code × ℕ) × (Code × ℕ) => if p.2.2 = 0 then 1 else 0)
    (Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0)) (Primrec.const 1)
      (Primrec.const 0)).to_comp

/-- **`related` is needed.** The mark hosting meets every other hypothesis of `decidable_of_weak`, and its source is
not decidable, so its relation is not decidable on codes. -/
theorem mark_related_not_decidable : ¬ DecidableOnCodes markHosting.related := fun relatedDecidable =>
  haltingTheory_not_decidable (decidableSteps_of_weak markHosting markTheory_successors markHosting_host.1
    markHosting_host.2 relatedDecidable markHosting_shows_decidable markHosting_potential_computable)

end Mark

/-! ## `shows`: two results hosted by one state -/

section Choice

/-- A program `(c, 0)` steps to `(c, 1)` when it halts and to `(c, 2)` when it does not. -/
def choiceTheory : GSLT.{0} where
  Term := Code × ℕ
  equations := equality _
  rewrites x y := x.2 = 0 ∧ ((y = (x.1, 1) ∧ (x.1.eval 0).Dom) ∨ (y = (x.1, 2) ∧ ¬ (x.1.eval 0).Dom))
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

instance : Primcodable choiceTheory.Term := inferInstanceAs (Primcodable (Code × ℕ))

instance : Coded choiceTheory.Term := inferInstanceAs (Coded (Code × ℕ))

theorem choiceTheory_not_decidable : ¬ DecidableSteps choiceTheory :=
  not_decidable_of_halting (G := choiceTheory) code_eq_encode (program := fun c => (c, 0)) (result := fun c => (c, 1))
    (Computable.pair Computable.id (Computable.const 0)) (Computable.pair Computable.id (Computable.const 1))
    fun c => by simp [choiceTheory, GSLT.Step]

/-- The state hosting a term of the choice theory: the mark `(c, 1)` for `(c, 2)`, and the term itself otherwise. -/
def choiceHost (a : Code × ℕ) : Code × ℕ := if a.2 = 2 then (a.1, 1) else a

theorem choiceHost_primrec : Primrec choiceHost :=
  Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 2)) (Primrec.fst.pair (Primrec.const 1)) Primrec.id

theorem choiceHost_one (c : Code) : choiceHost (c, 1) = (c, 1) := by simp [choiceHost]

theorem choiceHost_two (c : Code) : choiceHost (c, 2) = (c, 1) := by simp [choiceHost]

theorem choiceHost_of_zero {a : Code × ℕ} (zero : a.2 = 0) : choiceHost a = a :=
  ite_eq_right (by omega)

theorem zero_of_choiceHost {a : Code × ℕ} (zero : (choiceHost a).2 = 0) : choiceHost a = a ∧ a.2 = 0 := by
  unfold choiceHost at zero ⊢
  by_cases two : a.2 = 2
  · rw [ite_eq_left two] at zero
    exact absurd zero Nat.one_ne_zero
  · rw [ite_eq_right two] at zero ⊢
    exact ⟨rfl, zero⟩

theorem choiceHost_eq {c d : Code} {i j : ℕ} (same : choiceHost (c, i) = choiceHost (d, j)) :
    (c, i) = (d, j) ∨ (c = d ∧ ((i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1))) := by
  unfold choiceHost at same
  dsimp only at same
  by_cases hi : i = 2 <;> by_cases hj : j = 2
  · rw [ite_eq_left hi, ite_eq_left hj, Prod.mk.injEq] at same
    exact Or.inl (by rw [same.1, hi, hj])
  · rw [ite_eq_left hi, ite_eq_right hj, Prod.mk.injEq] at same
    exact Or.inr ⟨same.1, Or.inr ⟨hi, same.2.symm⟩⟩
  · rw [ite_eq_right hi, ite_eq_left hj, Prod.mk.injEq] at same
    exact Or.inr ⟨same.1, Or.inl ⟨same.2, hj⟩⟩
  · rw [ite_eq_right hi, ite_eq_right hj] at same
    exact Or.inl same

/-- A state shows a term of the choice theory when it hosts it and the term's result is the program's. -/
def ChoiceShows (a t : Code × ℕ) : Prop :=
  t = choiceHost a ∧ (a.2 = 1 → (a.1.eval 0).Dom) ∧ (a.2 = 2 → ¬ (a.1.eval 0).Dom)

/-- **The choice, hosted on the mark.** The mark of a program shows `(c, 1)` when the program halts and `(c, 2)`
when it does not. -/
def choiceHosting : WeakCorrespondence choiceTheory markTheory where
  related a t := (t : Code × ℕ) = choiceHost a
  shows := ChoiceShows
  shows_unique := by
    rintro ⟨c, i⟩ ⟨d, j⟩ t ⟨rfl, one, two⟩ ⟨same, one', two'⟩
    rcases choiceHost_eq same with equal | ⟨rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact equal
    · exact absurd (one rfl) (two' rfl)
    · exact absurd (one' rfl) (two rfl)
  potential _ _ := 0
  readStep := by
    intro a t t' related step
    obtain ⟨zero, rfl⟩ := step
    change (t : Code × ℕ) = choiceHost a at related
    subst related
    obtain ⟨host, aZero⟩ := zero_of_choiceHost zero
    rw [host]
    by_cases halts : (a.1.eval 0).Dom
    · exact Or.inr ⟨(a.1, 1), ⟨aZero, Or.inl ⟨rfl, halts⟩⟩, (choiceHost_one _).symm,
        (choiceHost_one _).symm, fun _ => halts, fun two => absurd two (show (1 : ℕ) ≠ 2 by decide)⟩
    · exact Or.inr ⟨(a.1, 2), ⟨aZero, Or.inr ⟨rfl, halts⟩⟩, (choiceHost_two _).symm,
        (choiceHost_two _).symm, fun one => absurd one (show (2 : ℕ) ≠ 1 by decide), fun _ => halts⟩
  forward := by
    intro a b t related step
    have same : (t : Code × ℕ) = a := (related : (t : Code × ℕ) = choiceHost a).trans
      (choiceHost_of_zero step.1)
    subst same
    obtain ⟨zero, ⟨rfl, halts⟩ | ⟨rfl, halts⟩⟩ := step
    · exact ⟨t, (t.1, 1), .refl, ⟨zero, rfl⟩, (choiceHost_one _).symm, (choiceHost_one _).symm,
        fun _ => halts, fun two => absurd two (show (1 : ℕ) ≠ 2 by decide)⟩
    · exact ⟨t, (t.1, 1), .refl, ⟨zero, rfl⟩, (choiceHost_two _).symm, (choiceHost_two _).symm,
        fun one => absurd one (show (2 : ℕ) ≠ 1 by decide), fun _ => halts⟩

theorem choiceHosting_strict : Strict choiceHosting := fun _ _ _ => rfl

theorem choiceHosting_host : CodeComputable (fun a : choiceTheory.Term => (choiceHost a : markTheory.Term)) ∧
    ∀ a, choiceHosting.related a (choiceHost a) :=
  ⟨codeComputable_of_computable (γ := choiceTheory.Term) (δ := markTheory.Term) code_eq_encode code_eq_encode
    choiceHost_primrec.to_comp, fun _ => rfl⟩

/-- The test of the relation of `choiceHosting`. -/
def choiceRelatedTest (p : (Code × ℕ) × (Code × ℕ)) : Bool := sameTest (choiceHost p.1, p.2)

theorem choiceHosting_related_decidable : DecidableOnCodes choiceHosting.related :=
  decidableOnCodes_of_computable (γ := choiceTheory.Term) (δ := markTheory.Term) code_eq_encode code_eq_encode
    (test := choiceRelatedTest)
    (sameTest_primrec.comp ((choiceHost_primrec.comp Primrec.fst).pair Primrec.snd)).to_comp
    fun a t => sameTest_iff (choiceHost a) t

theorem choiceHosting_potential_computable : CodeComputable₂ choiceHosting.potential :=
  CodeComputable.const 0

/-- **`shows` is needed.** The choice hosting meets every other hypothesis of `decidable_of_weak`, and its source is
not decidable, so `shows` is not decidable on codes. -/
theorem choice_shows_not_decidable : ¬ DecidableOnCodes choiceHosting.shows := fun showsDecidable =>
  choiceTheory_not_decidable (decidableSteps_of_weak choiceHosting markTheory_successors choiceHosting_host.1
    choiceHosting_host.2 choiceHosting_related_decidable showsDecidable choiceHosting_potential_computable)

end Choice

/-! ## `potential`: a count that is silent until the program halts -/

section Search

/-- A program `(c, 0)` steps to itself, and to `(c, 1)` when it halts. -/
def loopTheory : GSLT.{0} where
  Term := Code × ℕ
  equations := equality _
  rewrites x y := x.2 = 0 ∧ (y = x ∨ (y = (x.1, 1) ∧ (x.1.eval 0).Dom))
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

instance : Primcodable loopTheory.Term := inferInstanceAs (Primcodable (Code × ℕ))

instance : Coded loopTheory.Term := inferInstanceAs (Coded (Code × ℕ))

theorem loopTheory_not_decidable : ¬ DecidableSteps loopTheory :=
  not_decidable_of_halting (G := loopTheory) code_eq_encode (program := fun c => (c, 0)) (result := fun c => (c, 1))
    (Computable.pair Computable.id (Computable.const 0)) (Computable.pair Computable.id (Computable.const 1))
    fun c => by simp [loopTheory, GSLT.Step]

/-- The search for the fuel within which a program halts: a state `(c, n, 0)` counts the fuel `n` up, and moves to
the halted state `(c, n, 1)` when `c` returns within the fuel `n`. -/
def searchTheory : GSLT.{0} where
  Term := Code × ℕ × ℕ
  equations := equality _
  rewrites x y := x.2.2 = 0 ∧ (y = (x.1, x.2.1 + 1, 0) ∨ (y = (x.1, x.2.1, 1) ∧ HaltsWithin x.1 x.2.1))
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

instance : Primcodable searchTheory.Term := inferInstanceAs (Primcodable (Code × ℕ × ℕ))

instance : Coded searchTheory.Term := inferInstanceAs (Coded (Code × ℕ × ℕ))

theorem searchCode (t : searchTheory.Term) : code t = Encodable.encode t := rfl

/-- The successors of a state of the search. -/
def searchNext (t : Code × ℕ × ℕ) : List (Code × ℕ × ℕ) :=
  if t.2.2 = 0 then (t.1, t.2.1 + 1, 0) :: (if HaltsWithin t.1 t.2.1 then [(t.1, t.2.1, 1)] else []) else []

theorem searchNext_primrec : Primrec searchNext := by
  have count : Primrec fun t : Code × ℕ × ℕ => (t.1, t.2.1 + 1, 0) :=
    Primrec.fst.pair ((Primrec.succ.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.const 0))
  have halted : Primrec fun t : Code × ℕ × ℕ => (t.1, t.2.1, 1) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair (Primrec.const 1))
  have within : PrimrecPred fun t : Code × ℕ × ℕ => HaltsWithin t.1 t.2.1 :=
    Primrec.eq.comp (haltsWithin_primrec.comp (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)))
      (Primrec.const true)
  exact Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
    (Primrec.list_cons.comp count
      (Primrec.ite within (Primrec.list_cons.comp halted (Primrec.const [])) (Primrec.const [])))
    (Primrec.const [])

theorem searchNext_spec (s t : Code × ℕ × ℕ) :
    t ∈ searchNext s ↔ s.2.2 = 0 ∧ (t = (s.1, s.2.1 + 1, 0) ∨ (t = (s.1, s.2.1, 1) ∧ HaltsWithin s.1 s.2.1)) := by
  unfold searchNext
  by_cases zero : s.2.2 = 0
  · rw [ite_eq_left zero]
    by_cases within : HaltsWithin s.1 s.2.1
    · rw [ite_eq_left within]
      simp [zero, within, HaltsWithin]
    · rw [ite_eq_right within]
      simp only [zero, List.mem_singleton, true_and]
      exact ⟨Or.inl, fun step => step.resolve_right fun halted => within halted.2⟩
  · rw [ite_eq_right zero]
    simp [zero]

/-- The search has successor lists computable on codes. -/
theorem searchTheory_successors : ComputableSuccessors searchTheory :=
  ⟨searchNext, codeComputable_of_computable (γ := searchTheory.Term) (δ := List searchTheory.Term) searchCode
    (code_list_of_encode searchCode) searchNext_primrec.to_comp, searchNext_spec⟩

/-- A state of the search is related to the term of its program and its third component. -/
def SearchRelated (a : Code × ℕ) (t : Code × ℕ × ℕ) : Prop := t.1 = a.1 ∧ t.2.2 = a.2

/-- The fuel left until the program halts. -/
noncomputable def searchPotential (a : Code × ℕ) (t : Code × ℕ × ℕ) : ℕ := firstHalt a.1 - t.2.1

/-- Before the least halting fuel, counting is silent. -/
theorem search_silent_path {c : Code} :
    ∀ k n, n + k = firstHalt c →
      Relation.ReflTransGen (SilentStep searchTheory SearchRelated searchPotential (c, 0)) (c, n, 0)
        (c, firstHalt c, 0)
  | 0, n, sum => by
      rw [Nat.add_zero] at sum
      subst sum
      exact .refl
  | k + 1, n, sum => by
      refine Relation.ReflTransGen.head ⟨⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl⟩, ?_⟩ (search_silent_path k (n + 1) (by omega))
      show firstHalt c - (n + 1) < firstHalt c - n
      omega

/-- **The loop, hosted on the search.** Counting is the source's step to itself, and before the least halting fuel
it is also silent, with the fuel left as potential; the move to the halted state is the step to `(c, 1)`. -/
noncomputable def searchHosting : WeakCorrespondence loopTheory searchTheory where
  related := SearchRelated
  shows := SearchRelated
  shows_unique := by
    intro a b t first second
    obtain ⟨first₁, first₂⟩ := first
    obtain ⟨second₁, second₂⟩ := second
    exact Prod.ext (first₁.symm.trans second₁) (first₂.symm.trans second₂)
  potential := searchPotential
  readStep := by
    intro a t t' related step
    obtain ⟨c, i⟩ := a
    obtain ⟨d, n, m⟩ := t
    obtain ⟨sameCode, sameMark⟩ := related
    dsimp only at sameCode sameMark
    subst sameCode sameMark
    obtain ⟨zero, rfl | ⟨rfl, within⟩⟩ := step
    · have zero : m = 0 := zero
      subst zero
      exact Or.inr ⟨(d, 0), ⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · have zero : m = 0 := zero
      subst zero
      exact Or.inr ⟨(d, 1), ⟨rfl, Or.inr ⟨rfl, halts_of_haltsWithin within⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
  forward := by
    intro a b t related step
    obtain ⟨c, i⟩ := a
    obtain ⟨d, n, m⟩ := t
    obtain ⟨sameCode, sameMark⟩ := related
    dsimp only at sameCode sameMark
    subst sameCode sameMark
    obtain ⟨zero, rfl | ⟨rfl, halts⟩⟩ := step
    · have zero : m = 0 := zero
      subst zero
      exact ⟨(d, n, 0), (d, n + 1, 0), .refl, ⟨rfl, Or.inl rfl⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
    · have zero : m = 0 := zero
      subst zero
      have halts : (d.eval 0).Dom := halts
      by_cases within : HaltsWithin d n
      · exact ⟨(d, n, 0), (d, n, 1), .refl, ⟨rfl, Or.inr ⟨rfl, within⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
      · obtain ⟨found, -⟩ := firstHalt_spec halts
        have lt : n < firstHalt d := by
          by_contra! le
          exact within (haltsWithin_mono le found)
        exact ⟨(d, firstHalt d, 0), (d, firstHalt d, 1), search_silent_path (firstHalt d - n) n (by omega),
          ⟨rfl, Or.inr ⟨rfl, found⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩

/-- The state hosting a term `(c, i)`: the program `c` at fuel `0` with the mark `i`. -/
def searchHost (a : Code × ℕ) : Code × ℕ × ℕ := (a.1, 0, a.2)

theorem searchHosting_host : CodeComputable (fun a : loopTheory.Term => (searchHost a : searchTheory.Term)) ∧
    ∀ a, searchHosting.related a (searchHost a) :=
  ⟨codeComputable_of_computable (γ := loopTheory.Term) (δ := searchTheory.Term) code_eq_encode searchCode
    (Primrec.fst.pair ((Primrec.const 0).pair Primrec.snd)).to_comp, fun _ => ⟨rfl, rfl⟩⟩

/-- The test of `SearchRelated`. -/
def searchRelatedTest (p : (Code × ℕ) × (Code × ℕ × ℕ)) : Bool :=
  decide (Encodable.encode p.2.1 = Encodable.encode p.1.1) && decide (p.2.2.2 = p.1.2)

theorem searchRelatedTest_iff (a : Code × ℕ) (t : Code × ℕ × ℕ) :
    searchRelatedTest (a, t) = true ↔ SearchRelated a t := by
  simp only [searchRelatedTest, Bool.and_eq_true, decide_eq_true_eq, Encodable.encode_inj, SearchRelated]

theorem searchRelated_decidable :
    DecidableOnCodes (fun (a : loopTheory.Term) (t : searchTheory.Term) => SearchRelated a t) :=
  decidableOnCodes_of_computable (γ := loopTheory.Term) (δ := searchTheory.Term) code_eq_encode searchCode
    (test := searchRelatedTest)
    (Primrec.and.comp
      (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).decide
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)) (Primrec.snd.comp Primrec.fst)).decide).to_comp
    searchRelatedTest_iff

/-- **`potential` is needed.** The search hosting meets every other hypothesis of `decidable_of_weak` (its `shows`
is its `related`), and its source is not decidable, so its potential is not computable on codes. -/
theorem search_potential_not_computable : ¬ CodeComputable₂ searchHosting.potential := fun potentialComputable =>
  loopTheory_not_decidable (decidableSteps_of_weak searchHosting searchTheory_successors searchHosting_host.1
    searchHosting_host.2 searchRelated_decidable searchRelated_decidable potentialComputable)

end Search

/-! ## The related state: a target whose states hide whether a program halts -/

section Hidden

/-- The states of `hiddenTheory`: a waiting state `(c, n, 0)` of a program that does not halt, a state `(c, n, 1)`
of a program at the fuel `n` at which it first returns, and a resting state `(c, k, 2)`. -/
def HiddenValid (t : Code × ℕ × ℕ) : Prop :=
  (t.2.2 = 0 ∧ ¬ (t.1.eval 0).Dom) ∨ (t.2.2 = 1 ∧ firstFuel t.1 t.2.1) ∨ t.2.2 = 2

/-- A state of a program at the fuel at which it first returns moves to the resting state `(c, 1, 2)`. -/
def hiddenTheory : GSLT.{0} where
  Term := {t : Code × ℕ × ℕ // HiddenValid t}
  equations := equality _
  rewrites x y := x.val.2.2 = 1 ∧ y.val = (x.val.1, 1, 2)
  rewrites_resp_left := fun {_ _ u} same moved => by
    cases same
    exact ⟨u, moved, rfl⟩
  rewrites_resp_right := fun moved same => by
    cases same
    exact moved

/-- A state of `hiddenTheory` is coded by its value. -/
instance : Coded hiddenTheory.Term := ⟨fun t => code t.val⟩

/-- The resting state of a term. -/
def hiddenRest (c : Code) (k : ℕ) : hiddenTheory.Term := ⟨(c, k, 2), Or.inr (Or.inr rfl)⟩

/-- The successors of a state of `hiddenTheory`. -/
def hiddenNext (t : hiddenTheory.Term) : List hiddenTheory.Term :=
  if t.val.2.2 = 1 then [hiddenRest t.val.1 1] else []

/-- The successors of `hiddenNext`, on values. -/
def hiddenNextValue (t : Code × ℕ × ℕ) : List (Code × ℕ × ℕ) := if t.2.2 = 1 then [(t.1, 1, 2)] else []

theorem hiddenNextValue_primrec : Primrec hiddenNextValue :=
  Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))
    (Primrec.list_cons.comp (Primrec.fst.pair ((Primrec.const 1).pair (Primrec.const 2))) (Primrec.const []))
    (Primrec.const [])

theorem hiddenTheory_successors : ComputableSuccessors hiddenTheory := by
  obtain ⟨track, trackComputable, tracks⟩ :=
    codeComputable_of_computable (γ := Code × ℕ × ℕ) (δ := List (Code × ℕ × ℕ)) (fun _ => rfl)
      (code_list_of_encode fun _ => rfl) hiddenNextValue_primrec.to_comp
  refine ⟨hiddenNext, ⟨track, trackComputable, fun t => ?_⟩, fun s t => ?_⟩
  · have values : code (hiddenNext t) = code (hiddenNextValue t.val) := by
      unfold hiddenNext hiddenNextValue
      split_ifs <;> rfl
    rw [values]
    exact tracks t.val
  · show t ∈ hiddenNext s ↔ s.val.2.2 = 1 ∧ t.val = (s.val.1, 1, 2)
    unfold hiddenNext
    by_cases one : s.val.2.2 = 1
    · rw [ite_eq_left one, List.mem_singleton]
      exact ⟨fun same => ⟨one, by rw [same]; rfl⟩, fun step => Subtype.ext step.2⟩
    · rw [ite_eq_right one]
      simp [one]

/-- A program is related to its waiting state and to its states at fuels, and any other term to its resting state.
-/
def HiddenRelated (a : Code × ℕ) (t : Code × ℕ × ℕ) : Prop :=
  (a.2 = 0 ∧ t.1 = a.1 ∧ t.2.2 ≠ 2) ∨ (a.2 ≠ 0 ∧ t = (a.1, a.2, 2))

/-- **Halting, hosted on states that hide it.** A program steps, when it halts, from its state at the fuel at which
it first returns. -/
def hiddenHosting : WeakCorrespondence haltingTheory hiddenTheory where
  related a t := HiddenRelated a t.val
  shows a t := HiddenRelated a t.val
  shows_unique := by
    intro a b t first second
    rcases first with ⟨aZero, aCode, notRest⟩ | ⟨-, aRest⟩ <;>
      rcases second with ⟨bZero, bCode, notRest'⟩ | ⟨-, bRest⟩
    · exact Prod.ext (aCode.symm.trans bCode) (aZero.trans bZero.symm)
    · exact absurd (by rw [bRest]) notRest
    · exact absurd (by rw [aRest]) notRest'
    · have same := aRest.symm.trans bRest
      simp only [Prod.mk.injEq] at same
      exact Prod.ext same.1 same.2.1
  potential _ _ := 0
  readStep := by
    intro a t t' related step
    obtain ⟨one, moved⟩ := step
    have first : firstFuel t.val.1 t.val.2.1 := by
      rcases t.property with ⟨zero, -⟩ | ⟨-, first⟩ | rest
      · rw [one] at zero
        exact absurd zero (by decide)
      · exact first
      · rw [one] at rest
        exact absurd rest (by decide)
    rcases related with ⟨aZero, aCode, -⟩ | ⟨-, rest⟩
    · refine Or.inr ⟨(a.1, 1), ⟨aZero, rfl, ?_⟩, Or.inr ⟨Nat.one_ne_zero, ?_⟩, Or.inr ⟨Nat.one_ne_zero, ?_⟩⟩
      · rw [← aCode]
        exact (halts_iff_firstFuel _).mpr ⟨_, first⟩
      · rw [moved, aCode]
      · rw [moved, aCode]
    · rw [rest] at one
      exact absurd one (show (2 : ℕ) ≠ 1 by decide)
  forward := by
    intro a b t related step
    obtain ⟨aZero, rfl, halts⟩ := step
    rcases related with ⟨-, aCode, notRest⟩ | ⟨notZero, -⟩
    · rcases t.property with ⟨-, notHalts⟩ | ⟨one, -⟩ | rest
      · rw [aCode] at notHalts
        exact absurd halts notHalts
      · exact ⟨t, hiddenRest t.val.1 1, .refl, ⟨one, rfl⟩, Or.inr ⟨Nat.one_ne_zero, by rw [hiddenRest, aCode]⟩,
          Or.inr ⟨Nat.one_ne_zero, by rw [hiddenRest, aCode]⟩⟩
      · exact absurd rest notRest
    · exact absurd aZero notZero

theorem hiddenHosting_strict : Strict hiddenHosting := fun _ _ _ => rfl

/-- **Every term has a related state.** -/
theorem hiddenHosting_hosted (a : haltingTheory.Term) : ∃ t, hiddenHosting.related a t := by
  by_cases zero : a.2 = 0
  · by_cases halts : (a.1.eval 0).Dom
    · obtain ⟨n, first⟩ := (halts_iff_firstFuel _).mp halts
      exact ⟨⟨(a.1, n, 1), Or.inr (Or.inl ⟨rfl, first⟩)⟩, Or.inl ⟨zero, rfl, show (1 : ℕ) ≠ 2 by decide⟩⟩
    · exact ⟨⟨(a.1, 0, 0), Or.inl ⟨rfl, halts⟩⟩, Or.inl ⟨zero, rfl, show (0 : ℕ) ≠ 2 by decide⟩⟩
  · exact ⟨hiddenRest a.1 a.2, Or.inr ⟨zero, rfl⟩⟩

/-- The test of `HiddenRelated`. -/
def hiddenRelatedTest (p : (Code × ℕ) × (Code × ℕ × ℕ)) : Bool :=
  (decide (p.1.2 = 0) && decide (Encodable.encode p.2.1 = Encodable.encode p.1.1) && !decide (p.2.2.2 = 2)) ||
    (!decide (p.1.2 = 0) && decide (Encodable.encode p.2 = Encodable.encode (p.1.1, p.1.2, 2)))

theorem hiddenRelatedTest_primrec : Primrec hiddenRelatedTest :=
  Primrec.or.comp
    (Primrec.and.comp (Primrec.and.comp
      (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)).decide
      (Primrec.eq.comp (Primrec.encode.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.encode.comp (Primrec.fst.comp Primrec.fst))).decide)
      (Primrec.not.comp (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.const 2)).decide))
    (Primrec.and.comp
      (Primrec.not.comp (Primrec.eq.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 0)).decide)
      (Primrec.eq.comp (Primrec.encode.comp Primrec.snd)
        (Primrec.encode.comp ((Primrec.fst.comp Primrec.fst).pair
          ((Primrec.snd.comp Primrec.fst).pair (Primrec.const 2))))).decide)

theorem hiddenRelatedTest_iff (a : Code × ℕ) (t : Code × ℕ × ℕ) :
    hiddenRelatedTest (a, t) = true ↔ HiddenRelated a t := by
  simp only [hiddenRelatedTest, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
    decide_eq_false_iff_not, Encodable.encode_inj, HiddenRelated, and_assoc]

theorem hiddenHosting_related_decidable : DecidableOnCodes hiddenHosting.related := by
  obtain ⟨test, testComputable, agrees⟩ :=
    decidableOnCodes_of_computable (γ := Code × ℕ) (δ := Code × ℕ × ℕ) (fun _ => rfl) (fun _ => rfl)
      (test := hiddenRelatedTest) hiddenRelatedTest_primrec.to_comp hiddenRelatedTest_iff
  exact ⟨test, testComputable, fun a t => agrees a t.val⟩

theorem hiddenHosting_potential_computable : CodeComputable₂ hiddenHosting.potential :=
  CodeComputable.const 0

/-- **A computable choice of related states is needed.** The hidden hosting meets every other hypothesis of
`decidable_of_weak` (its `shows` is its `related`), every term has a related state, and its source is not
decidable, so no function computable on codes gives a related state. -/
theorem hidden_no_host :
    ¬ ∃ host : haltingTheory.Term → hiddenTheory.Term, CodeComputable host ∧
      ∀ a, hiddenHosting.related a (host a) := by
  rintro ⟨host, hostComputable, hosted⟩
  exact haltingTheory_not_decidable (decidableSteps_of_weak hiddenHosting hiddenTheory_successors hostComputable
    hosted hiddenHosting_related_decidable hiddenHosting_related_decidable hiddenHosting_potential_computable)

end Hidden

end Mettapedia.GSLT.Compilation.Hosting.Limits.Controls

#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.fuel_no_lists
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.fuelTheory_branching
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.mark_related_not_decidable
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.choice_shows_not_decidable
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.search_potential_not_computable
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.hidden_no_host
#print axioms Mettapedia.GSLT.Compilation.Hosting.Limits.Controls.hiddenHosting_hosted
