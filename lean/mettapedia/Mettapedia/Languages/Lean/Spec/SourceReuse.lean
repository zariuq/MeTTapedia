module

public import Mettapedia.Languages.Lean.Spec.SourceReplay

/-!
# Reuse without retaining inferred sorts of definitions

A successful submission can forget the sort inferred for each domain.
The source declaration determines every residual permission test,
including whether a single definition is part of a recursive block.

A positive test supplies an admission in the new history. A negative
test excludes all choices of inferred sorts for these declarations.
A changed dependency is a miss. Independent checking may still succeed.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source

open _root_.Lean (Declaration)
open Check Revision Revision.Theory Revision.Publication

variable {p q : AxiomPolicy} {t u : Theory} {rules : List Equation} {fuel : Nat}
    {raw : List Declaration} {entries : List Decl} {b : Publication} {bs : List Publication}

def available (p : AxiomPolicy) (t : Theory) (group : Bool) (cs : List ConstInfo) :=
  if group then
    match cs with
    | .defnInfo _ _ _ _ s :: _ =>
      safetyAllowedB p s && cs.all fun c => (t.env.lookup c.name).isNone
    | _ => false
  else
    match cs with
    | [c] => test p t (.one c)
    | _ => false

def canInstall (p : AxiomPolicy) (t : Theory) : List Decl → Bool
  | [] => true
  | d :: ds => available p t (grouped d) d.infos && canInstall p (Core.insert t d.infos) ds

theorem same_test (yes : Checked p t b) :
    available q u b.simultaneous b.records = test q u b := by
  cases b with
  | one => rfl
  | block n s ds =>
    cases ds with
    | nil => exact absurd rfl (Mutual.nonempty yes)
    | cons => rfl

theorem same_tests (yes : Across (Checked p) t bs)
    (paired : List.Forall₂ Represents bs entries) :
    canInstall q u entries = checkNames q u bs := by
  induction yes generalizing u entries with
  | empty => cases paired; rfl
  | next head _ ih =>
    cases paired with
    | cons h rest =>
      rw [canInstall, checkNames, ← h.1, ← h.2, same_test head, ih rest]

/-- Admission with a choice of sorts consistent with the named entries. -/
def Admissible (p : AxiomPolicy) (t : Theory) (entries : List Decl) : Prop :=
  ∃ bs, List.Forall₂ Represents bs entries ∧ Across (Checked p) t bs

theorem Admissible.necessary (h : Admissible p t entries) : canInstall p t entries = true := by
  obtain ⟨_, agree, yes⟩ := h
  rw [same_tests yes agree, checkNames_iff]
  clear agree
  induction yes with
  | empty => exact .empty _
  | next h _ rest => exact .next h.available rest

theorem Admissible.commit (h : Admissible p t entries) (old : History p t) :
    History p (installValues t entries) := by
  obtain ⟨_, agree, yes⟩ := h
  rw [← same_installation agree]
  exact yes.history old

/-- Only the surviving reads and the checked entries are inputs.
An absent answer requests a new search. -/
def reuse (p : AxiomPolicy) (u : Theory) (rules : List Equation)
    (facts : Independent.Footprint) (entries : List Decl) : Option Bool :=
  if Independent.recheck u rules facts then some (canInstall p u entries) else none

theorem reuse_iff (prior : History p t) (table : Core.Complete t rules)
    (yes : checkValues p rules fuel t raw = .ok entries) :
    ∃ facts, reuse p t rules facts entries = some true ∧
      ∀ u es, Evidence.SameProfile t u → Core.Complete u es → ∀ q,
        (reuse q u es facts entries = none ↔ ¬Independent.keeps u facts) ∧
        (reuse q u es facts entries = some true ↔
          Independent.keeps u facts ∧ Admissible q u entries) ∧
        (reuse q u es facts entries = some false ↔
          Independent.keeps u facts ∧ ¬Admissible q u entries) := by
  obtain ⟨bs, agree, done⟩ := publications prior table yes
  obtain ⟨facts, seen, again⟩ := decisions prior done table
  refine ⟨facts, ?_, ?_⟩
  · have admitted : Admissible p t entries := ⟨bs, agree, done⟩
    simp only [reuse, seen, ite_true, admitted.necessary]
  intro u es profile target q
  by_cases hit : Independent.keeps u facts
  · have kept := (Independent.recheck_iff target).mpr hit
    have right : canInstall q u entries = true ↔ Admissible q u entries := by
      refine ⟨fun available => ⟨bs, agree, (again u es profile target kept q).1.mp ?_⟩,
        Admissible.necessary⟩
      rwa [← same_tests done agree]
    simp [reuse, kept, hit, ← right]
  · have miss : Independent.recheck u es facts ≠ true :=
      fun matched => hit ((Independent.recheck_iff target).mp matched)
    simp [reuse, hit, miss]

end Mettapedia.Languages.Lean.Spec.Source
