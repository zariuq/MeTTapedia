module

public import Mettapedia.Languages.Lean.Spec.SourceRevision
public import Mettapedia.Languages.Lean.Spec.Versions.PublicationTest

/-!
# Reusing a sequence of named Lean value declarations

The input consists of declarations produced by elaboration. A change
to the source that changes one of these declarations is a different
problem. When the input is unchanged a library edit may still change
the meaning of a referenced name or revoke a permission.

The finite observations in this theorem belong to derivations.
Their existence does not say that the search algorithm emitted
a minimal set, or that a miss rules out another derivation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Declaration)
open Check Revision Revision.Theory Revision.Publication

inductive Stop where
  | separate
  | malformed
  | unresolved (question : Decl)
  | permission (entry : Decl)

/-- Only values go through this reader. In particular a declaration
from a different family is never silently skipped. -/
def checkValues (p : AxiomPolicy) (rules : List Equation) (fuel : Nat)
    (t : Theory) : List Declaration → Except Stop (List Decl)
  | [] => .ok []
  | raw :: rest =>
    match submit false t.guard p t.visible rules [] fuel raw with
    | .separate => .error .separate
    | .malformed => .error .malformed
    | .unresolved d => .error (.unresolved d)
    | .admitted d =>
      if permissions p t d then
        match checkValues p rules fuel (Core.insert t d.infos) rest with
        | .ok ds => .ok (d :: ds)
        | .error e => .error e
      else .error (.permission d)

variable {p q : AxiomPolicy} {t u : Theory} {rules : List Equation} {fuel : Nat}
    {raw : List Declaration} {entries : List Decl} {bs : List Publication}

def Represents (b : Publication) (d : Decl) : Prop :=
  b.simultaneous = grouped d ∧ b.records = d.infos

def installValues (t : Theory) (entries : List Decl) : Theory :=
  entries.foldl (fun u d => Core.insert u d.infos) t

theorem same_installation (paired : List.Forall₂ Represents bs entries) :
    Publication.install t bs = installValues t entries := by
  induction paired generalizing t with
  | nil => rfl
  | @cons b d bs ds h _ rest =>
    change Publication.install (t.append b.records) bs = installValues (Core.insert t d.infos) ds
    rw [h.2, Core.insert_eq]
    exact rest

/-- Adding a value does not install a new computation law.
The earlier table is still exact, even for the quotient rule. -/
theorem append_complete {cs : List ConstInfo} (ok : Valid t)
    (earlier : Core.Complete t rules) (more : Grows t (t.append cs)) :
    Core.Complete (t.append cs) rules := by
  intro df
  rw [earlier df]
  refine ⟨more.laws, ?_⟩
  rintro ⟨o, rule, _⟩
  exact ⟨o, rule, ok.active rule⟩

theorem publications (prior : History p t) (table : Core.Complete t rules)
    (yes : checkValues p rules fuel t raw = .ok entries) :
    ∃ bs, List.Forall₂ Represents bs entries ∧ Across (Checked p) t bs := by
  induction raw generalizing t entries with
  | nil =>
    cases yes
    exact ⟨[], .nil, .empty _⟩
  | cons input rest ih =>
    rw [checkValues] at yes
    cases decision : submit false t.guard p t.visible rules [] fuel input with
    | separate | malformed | unresolved => rw [decision] at yes; contradiction
    | admitted d =>
      rw [decision] at yes
      by_cases permit : permissions p t d = true
      · simp only [permit, ite_true, Core.insert_eq] at yes
        cases tail : checkValues p rules fuel (t.append d.infos) rest with
        | error => rw [tail] at yes; contradiction
        | ok ds =>
          rw [tail] at yes
          cases yes
          obtain ⟨b, route, records, checked⟩ := revision_issued table.laws permit decision
          have step : Step p t (t.append d.infos) := records ▸ checked.step
          have next := append_complete prior.valid table (step.preserves prior.valid).1
          obtain ⟨bs, agree, good⟩ := ih (prior.step step) next tail
          exact ⟨b :: bs, .cons ⟨route, records⟩ agree, .next checked (by rwa [records])⟩
      · simp only [permit] at yes
        contradiction

/-- A finite test for replay in a different admitted history. The
positive branch reconstructs the actual resulting theory. On a hit,
the negative branch rules out publication by the specified sequence
of rules. It does not exclude other proofs of the same statements. -/
theorem reuse_values (prior : History p t) (table : Core.Complete t rules)
    (yes : checkValues p rules fuel t raw = .ok entries) :
    ∃ bs facts, List.Forall₂ Represents bs entries ∧ Independent.recheck t rules facts = true ∧
      ∀ u es, Evidence.SameProfile t u → Core.Complete u es →
        Independent.recheck u es facts = true → ∀ q,
          (checkNames q u bs = true ↔ Across (Checked q) u bs) ∧
          (checkNames q u bs = false ↔ ¬Across (Checked q) u bs) ∧
          (History q u → checkNames q u bs = true → History q (installValues u entries)) := by
  obtain ⟨bs, agree, accepted⟩ := publications prior table yes
  obtain ⟨facts, seen, again⟩ := decisions prior accepted table
  refine ⟨bs, facts, agree, seen, ?_⟩
  intro u es profile target kept q
  rw [← same_installation agree]
  exact again u es profile target kept q

end Mettapedia.Languages.Lean.Spec.Source
