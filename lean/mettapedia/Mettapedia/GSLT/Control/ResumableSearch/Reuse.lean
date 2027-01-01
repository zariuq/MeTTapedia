module

public import Mettapedia.GSLT.Control.ResumableSearch.Cursor
public import Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrenceMenus
public import Mettapedia.GSLT.Compilation.Correctness.DependentMovementEnumeration

/-!
# Existing enumerations as presentations and cursors

- `ofScoped`: the suspended enumeration of scoped step occurrences
  (`ScopedOccurrences.Cursor`) is the resumable cursor over the levels of the scoped step search:
  its level `n` is round `n + 1`, and its continuation is the cursor's (`ofScoped_next`,
  `ofScoped_resume`).
- `Presentation.ofEnumeration`: a prefix enumeration with an acceptance test presents the accepted
  values.
- `eventually_exhausts_iff`: some round of a cursor exhausts its specification exactly when the
  specification is finite.
- `dependent`: the listing of finite proofs of dependent movement, with its typed reader, presents
  its accepted witnesses, each compared by value; the many ranks of one witness give one
  publication. A cursor publishes a witness exactly when the theory is formed and the typed
  question is derivable (`dependent_iff`), and some round publishes all of them exactly when they
  are finitely many (`dependent_exhausts_iff`). Equality of witnesses is decided classically:
  this cursor is a specification, not a program.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Control.ResumableSearch

/-! ## Scoped step occurrences -/

section Scoped

open Mettapedia.OSLF.MeTTaIL Syntax ReferenceStep
open Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences (Subject byLevel)

local instance : DecidableEq Witness := witnessEq

variable {l : LanguageDef.Source} {env : Engine.RelationEnv} (hints : List Pattern) (s : Subject l env)

/-- The batches of the scoped step search: its witnessed steps at each level. -/
def scopedBatch (k : Nat) : List (Witness × Pattern) :=
  Mettapedia.GSLT.Compilation.Correctness.ScopedSearch.steps env l k s.term hints

theorem byLevel_eq (n : Nat) : byLevel hints s n = publishedUpTo (scopedBatch hints s) (n + 1) := rfl

/-- **The scoped occurrence cursor is a resumable cursor.** Its level `n` is round `n + 1`. -/
def ofScoped (c : Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor hints s) :
    Cursor (scopedBatch hints s) :=
  ⟨c.level + 1, c.rows, c.history.trans (byLevel_eq hints s c.level)⟩

theorem ofScoped_published (c : Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor hints s) :
    (ofScoped hints s c).published = c.rows := rfl

theorem ofScoped_start :
    ofScoped hints s (Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor.start hints s) =
      (Cursor.start : Cursor (scopedBatch hints s)).resume 1 :=
  Cursor.ext_round (by simp [ofScoped, Cursor.round_resume, Cursor.start,
    Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor.start])

theorem ofScoped_next (c : Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor hints s) :
    ofScoped hints s c.next = (ofScoped hints s c).next := Cursor.ext_round rfl

/-- **Resuming either cursor is resuming the other.** -/
theorem ofScoped_resume (c : Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor hints s) (k : Nat) :
    ofScoped hints s (c.resume k) = (ofScoped hints s c).resume k :=
  Cursor.ext_round (by
    simp only [ofScoped, Cursor.round_resume,
      Mettapedia.GSLT.Compilation.Correctness.ScopedOccurrences.Cursor.level_resume]
    omega)

end Scoped

/-! ## Prefix enumerations -/

section Prefix

open Mettapedia.Computability.PrefixEnumeration (Enumeration)

/-- **A presentation from a prefix enumeration** and an acceptance test: description `n` offers
the value at rank `n` when it is accepted. -/
def Presentation.ofEnumeration {α : Type} (e : Enumeration α) (accept : α → Bool) :
    Presentation ℕ α (fun a => accept a = true) where
  offer n _ := match e.atRank n with
    | some a => if accept a then [a] else []
    | none => []
  sound n _ a member := by
    split at member
    · split at member
      · rename_i ok
        obtain rfl := List.mem_singleton.mp member
        exact ok
      · cases member
    · cases member
  complete a ok := by
    obtain ⟨n, found⟩ := e.reaches a
    exact ⟨n, 0, by simp [found, ok]⟩

end Prefix

/-! ## Exhaustion of a cursor of values -/

section Finite

variable {D W : Type} [DecidableEq W] {Valid : W → Prop}

/-- **Some round exhausts the specification exactly when it is finite.** The cursor publishes
values, each once; a value offered at many descriptions or ranks is still one value. -/
theorem eventually_exhausts_iff (P : Presentation D W Valid) {s : Schedule D} (covers : s.Covers) :
    (∃ r, (Cursor.start.resume r : Cursor (batchOf P s)).Exhausts Valid) ↔
      ∃ L : List W, ∀ w, Valid w → w ∈ L := by
  constructor
  · rintro ⟨r, all⟩
    exact ⟨_, all⟩
  · rintro ⟨L, listed⟩
    classical
    let index : W → ℕ := fun w => if h : Valid w then Classical.choose (batchOf_complete P covers h) else 0
    refine ⟨(L.map index).sum + 1, fun w valid => ?_⟩
    have at_ : w ∈ batchOf P s (index w) := by
      unfold index
      split
      · exact Classical.choose_spec (batchOf_complete P covers valid)
      · contradiction
    have le : index w ≤ (L.map index).sum := List.le_sum_of_mem (List.mem_map_of_mem (listed w valid))
    refine (Cursor.start.resume _).mem_published.mpr ⟨index w, ?_, at_⟩
    rw [Cursor.round_resume]
    simp only [Cursor.start]
    omega

end Finite

/-! ## Finite proofs of dependent movement -/

section Dependent

open Mettapedia.GSLT.Compilation.Correctness.DependentJudgments.Motion

attribute [local instance 10] Classical.propDecidable

variable (T : Theory) (q : Query T)

/-- **The accepted dependent witnesses, each published as itself.** A description is a rank of
the listing; the published witness is the value at that rank, compared by value, so the many ranks
of one witness give one publication. -/
def dependent : Presentation ℕ (Listing.Witness T q) (fun w => accept T q w.1 w.2 = true) :=
  Presentation.ofEnumeration (Listing.proofs T q) fun w => accept T q w.1 w.2

/-- **A cursor publishes a witness exactly when the theory is formed and the question
derivable.** -/
theorem dependent_iff (c : Cursor (batchOf (dependent T q) (Schedule.diagonal some))) :
    (∃ k w, w ∈ (c.resume k).published) ↔ T.Formed ∧ TypedDerives T q := by
  rw [← Listing.search_iff T q]
  constructor
  · rintro ⟨k, w, seen⟩
    have ok := (dependent T q).published_valid _ (c.resume k) seen
    obtain ⟨n, found⟩ := (Listing.proofs T q).reaches w
    exact ⟨n, by simp [Listing.search, found, ok]⟩
  · rintro ⟨n, hit⟩
    unfold Listing.search at hit
    cases h : (Listing.proofs T q).atRank n with
    | none => simp [h] at hit
    | some w =>
        simp only [h, Option.any_some] at hit
        obtain ⟨k, seen⟩ := (dependent T q).eventually (Schedule.diagonal_covers fun d => ⟨d, rfl⟩) c hit
        exact ⟨k, w, seen⟩

/-- **Some round publishes every accepted witness exactly when there are finitely many.** -/
theorem dependent_exhausts_iff :
    (∃ r, (Cursor.start.resume r : Cursor (batchOf (dependent T q) (Schedule.diagonal some))).Exhausts
      (fun w => accept T q w.1 w.2 = true)) ↔
      ∃ L : List (Listing.Witness T q), ∀ w, accept T q w.1 w.2 = true → w ∈ L :=
  eventually_exhausts_iff (dependent T q) (Schedule.diagonal_covers fun d => ⟨d, rfl⟩)

end Dependent

#print axioms ofScoped
#print axioms ofScoped_start
#print axioms ofScoped_next
#print axioms ofScoped_resume
#print axioms Presentation.ofEnumeration
#print axioms eventually_exhausts_iff
#print axioms dependent
#print axioms dependent_iff
#print axioms dependent_exhausts_iff

end Mettapedia.GSLT.Control.ResumableSearch
