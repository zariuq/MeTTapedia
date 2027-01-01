module

public import Mettapedia.Languages.Lean.Spec.SourceReuse

/-!
# Files without external law or declaration reads

A positive derivation in the empty revised theory cannot read any
constant, permission or equation. This applies to an entire file:
a definition can still use the constants of earlier declarations
or the members of its own simultaneous block.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Declaration DefinitionSafety)
open Check Revision Revision.Theory Revision.Evidence Revision.Independent

variable {p q : AxiomPolicy} {u : Theory} {fuel : Nat} {facts : Footprint}
    {raw : List Declaration} {entries : List Decl}

theorem no_fact (s : DefinitionSafety) (d : Need) : ¬ Holds Theory.empty s d := by
  cases d with
  | signature =>
    rintro ⟨_, found, _⟩
    contradiction
  | declaration => intro impossible; cases impossible
  | project | eta => intro impossible; cases impossible
  | equation => rintro ⟨_, wrong, _⟩; exact wrong

theorem no_external_reads (seen : keeps Theory.empty facts) : facts = [] := by
  cases facts with
  | nil => rfl
  | cons item rest =>
    obtain ⟨s, d⟩ := item
    exact (no_fact s d (seen s d List.mem_cons_self)).elim

theorem closed_file (yes : checkValues p [] fuel Theory.empty raw = .ok entries)
    (prior : History q u) :
    (canInstall q u entries = true ↔ Admissible q u entries) ∧
    (canInstall q u entries = false ↔ ¬Admissible q u entries) ∧
    (canInstall q u entries = true → History q (installValues u entries)) := by
  have base : Core.Complete Theory.empty [] := by
    intro df
    exact ⟨(fun no => nomatch no), fun ⟨_, impossible, _⟩ => False.elim impossible⟩
  obtain ⟨bs, agree, done⟩ := publications History.empty base yes
  obtain ⟨read, seen, again⟩ := done.support Theory.init
  have profile : SameProfile Theory.empty u := by
    refine ⟨prior.valid.revision.symm, ?_⟩
    change ProjGuardPolicy.semEqZero = u.guard
    rw [Theory.guard, prior.valid.revision]
  have allowed := again u profile (by rw [no_external_reads seen]; intro _ _ mem; cases mem) q
  have exactTest : canInstall q u entries = true ↔ Admissible q u entries := by
    refine ⟨fun can => ⟨bs, agree, allowed.mpr (Publication.checkNames_iff.mp ?_)⟩,
      Admissible.necessary⟩
    rwa [← same_tests done agree]
  exact ⟨exactTest, by rw [← exactTest, Bool.not_eq_true],
    fun can => (exactTest.mp can).commit prior⟩

end Mettapedia.Languages.Lean.Spec.Source
