module

public import Mettapedia.GSLT.Compilation.AnswerSearch.HornSemantics
public import Mathlib.SetTheory.Cardinal.NatCard

/-!
# When the set of answers suffices

For the same admitted Horn program and external facts, compare the
completed equation search and a terminal quantified table. They
agree on every output membership test. Reading one copy per row
is lossless precisely when there is at most one proof per output.
Neither a terminal table nor a completed equation search is assumed
to follow from the other.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.AnswerSearch

theorem single_derivation_iff {Q V : Type*} [DecidableEq V]
    {D : Definition Q V} (positive : ∀ q, Positive (D q)) {q : Q}
    {o : Order} {b : Multiset V} (done : (compile D).Returns o q b) :
    b.Nodup ↔ ∀ v, Subsingleton {t // Derives D (D q) v t} := by
  rw [Multiset.nodup_iff_count_le_one]
  apply forall_congr'
  intro v
  obtain ⟨finite,count⟩ := count_derivations positive done v
  rw [count,Finite.card_le_one_iff_subsingleton]

namespace ModedHorn

open Mettapedia.GSLT.Parsing
open Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax
open CanonicalHornModule CanonicalHornSemantics
open DeclaredHornReading (Label emitted providers)
open ModedRuleModule (CallRow)
open ModuleReading (valueRow)

variable {p : HornCertificate.Program} {modes : Modes}
    {out : List (ModedRuleModule.Clause (Signature (Label p)))}
    (ok : compileProgram? modes p = some out) (facts : Finset RawAtom)

abbrev DataOf (p : HornCertificate.Program) := Datum (Label p)

/-- The finite provider index supplies its own decidable lookup. -/
def finite : Definition (DataOf p) (DataOf p) := definition ok ↑(providers p facts)

theorem positive (x : DataOf p) : Positive (finite ok facts x) :=
  rules_positive _ _ _ _

variable {o : Order} {b : Multiset (DataOf p)}

theorem outputs {x : DataOf p} (done : (compile (finite ok facts)).Returns o x b)
    (y : DataOf p) :
    y ∈ b ↔ ModedRuleModule.Least (emitted ok) (providers p facts) (x,y) := by
  have safe : Safe (emitted ok) :=
    fun i => (compileRule?_components (DeclaredHornReading.emitted_at ok i)).2.2
  exact (answers_iff (positive ok facts) done y).trans
    (least_iff _ _ safe (sites := List.finRange p.length) (by simp) x y)

theorem authored_finite (goal : RawAtom) (row : CallRow (Signature (Label p)))
    (admission : lowerAtom? modes goal = some (.intensional row))
    (done : (compile (finite ok facts)).Returns o row.input b) :
    row.output ∈ b ↔ SourceLeast (rolesOf modes) (fun i : Label p => p[i.val]) facts goal := by
  refine (outputs ok facts done row.output).trans ?_
  simpa only [providers,Finset.coe_image] using
    least_iff_source modes (fun i : Label p => p[i.val]) _ (DeclaredHornReading.emitted_at ok)
      facts goal row admission

variable (timing : SetStore.AskTiming) (ground : ∀ a ∈ facts, a.isGround)
  {x : DataOf p} (closedInput : x.isGround) {store : Finset (DataOf p)}
  (tableDone : DeclaredHornReading.Finished ok timing facts x store)
  (searchDone : (compile (finite ok facts)).Returns o x b)

include ground closedInput tableDone searchDone

theorem support (y : DataOf p) :
    valueRow x y ∈ store ↔ y ∈ b :=
  (ModedRuleModule.completed_every_answers (σ := signature) (Equiv.refl Nat)
    timing (emitted ok) (providers p facts) (DeclaredHornReading.safe ok) x y closedInput
    (DeclaredHornReading.ground_providers ground) tableDone.1 tableDone.2).trans
    (outputs ok facts searchDone y).symm

/-- An observation-preserving exchange of machines must specify whether
duplicate derivations matter. Existence of a set table says nothing
about the multiplicities of its rows. -/
theorem one_copy_iff :
    (∀ y, b.count y = if valueRow x y ∈ store then 1 else 0) ↔
      ∀ y, Subsingleton {t // Derives (finite ok facts) (finite ok facts x) y t} := by
  rw [← single_derivation_iff (positive ok facts) searchDone,Multiset.nodup_iff_count_eq_one]
  have agrees := support ok facts timing ground closedInput tableDone searchDone
  constructor
  · intro equality y h
    simpa [agrees,h] using equality y
  · intro single y
    by_cases inBag : y ∈ b
    · rw [ite_eq_left ((agrees y).mpr inBag),single y inBag]
    · simp [agrees,inBag]

end ModedHorn
end Mettapedia.GSLT.Compilation.AnswerSearch
