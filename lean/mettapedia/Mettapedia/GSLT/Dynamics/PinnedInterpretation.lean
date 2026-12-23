module

public import Mettapedia.GSLT.Core.NonFactorization
public import Mettapedia.GSLT.Dynamics.ContextualQuery
public import Mettapedia.GSLT.Dynamics.IndexedQueryRevisionOSLF
public import Mettapedia.Machines.GracePeriodPins

/-!
# Pinned occurrences and changing interpretations

A generation belongs to one store. Its visible occurrences can keep
their identities and payloads while the caller changes what it does
with them. For finite, pure observations that report the source of each
answer, the exact condition for reuse is agreement on the visible rows.
The result includes order, repeated outputs and rows with no answer.

Physical changes use the existing pin protocol including reclamation.
Changes of interpretation are separate, explicitly authorized revisions.
No finiteness of the space of callers or of possible revisions is required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PinnedInterpretation

open Mettapedia.Machines.GracePeriodPins
open Mettapedia.OSLF.Framework.GSLTTypeSynthesis
open Mettapedia.GSLT.Core.NonFactorization
open OrderedOccurrenceBodyAlgebra ContextualQuery IndexedQueryRevision

variable {R P C A : Type}

/-- Within this store, attach the pinned generation and the original
occurrence identity to each result of the caller's interpretation. -/
def answers (g : ℕ) (f : C → Segment P A) (c : C) (xs : List (ℕ × P)) :
    List (Occurrence ℕ ℕ A) :=
  materialized c id f (xs.map fun x => ⟨g, x.1, x.2⟩)

private theorem answers_cons (g : ℕ) (f : C → Segment P A) (c : C)
    (x : ℕ × P) (xs : List (ℕ × P)) :
    answers g f c (x :: xs) =
      (f c x.2).map (fun a => Occurrence.mk g x.1 a) ++ answers g f c xs := by
  simp [answers, materialized, run, project]

/-- A pure rowwise query that projects only payload answers factors
through the ordered payload list. -/
theorem forget_ids (g : ℕ) (f : C → Segment P A) (c : C) (xs : List (ℕ × P)) :
    (answers g f c xs).map Occurrence.row = run (f c) (xs.map Prod.snd) := by
  induction xs with
  | nil => simp [answers, materialized, run]
  | cons x xs ih =>
    rw [answers_cons, List.map_append, ih]
    simp [run, List.map_map, Function.comp_def]

/-- If the consumer observes a bag, permuting inputs is also harmless.
The number of copies still matters. -/
theorem bag_read (g : ℕ) (f : C → Segment P A) (c : C)
    {xs ys : List (ℕ × P)} (same : (xs.map Prod.snd).Perm (ys.map Prod.snd)) :
    ((answers g f c xs).map Occurrence.row).Perm
      ((answers g f c ys).map Occurrence.row) := by
  rw [forget_ids, forget_ids]
  exact List.Perm.flatMap_right _ same

private def atId (i : ℕ) (xs : List (Occurrence ℕ ℕ A)) : List A :=
  xs.filterMap fun x => if x.id = i then some x.row else none

private theorem atId_cons (i g : ℕ) (f : C → Segment P A) (c : C)
    (x : ℕ × P) (xs : List (ℕ × P)) :
    atId i (answers g f c (x :: xs)) =
      (if x.1 = i then f c x.2 else []) ++ atId i (answers g f c xs) := by
  rw [answers_cons]
  by_cases e : x.1 = i <;> simp [atId, List.filterMap_map, e]

private theorem atId_absent (i g : ℕ) (f : C → Segment P A) (c : C)
    (xs : List (ℕ × P)) (h : i ∉ xs.map Prod.fst) :
    atId i (answers g f c xs) = [] := by
  induction xs with
  | nil => simp [answers, materialized, run, atId]
  | cons x xs ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [atId_cons, ite_eq_right (Ne.symm h.1), ih h.2, List.nil_append]

private theorem recover (g : ℕ) (f : C → Segment P A) (c : C)
    {xs : List (ℕ × P)} (unique : (xs.map Prod.fst).Nodup)
    {x : ℕ × P} (mem : x ∈ xs) :
    atId x.1 (answers g f c xs) = f c x.2 := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    obtain ⟨fresh, rest⟩ := List.nodup_cons.mp unique
    rcases List.mem_cons.mp mem with rfl | later
    · rw [atId_cons, ite_eq_left rfl, atId_absent _ _ _ _ _ fresh, List.append_nil]
    · have ne : y.1 ≠ x.1 := fun e => fresh (e.symm ▸ List.mem_map_of_mem later)
      rw [atId_cons, ite_eq_right ne, List.nil_append, ih rest later]

theorem answers_eq_iff (g : ℕ) (f : C → Segment P A) (c d : C)
    {xs : List (ℕ × P)} (unique : (xs.map Prod.fst).Nodup) :
    answers g f c xs = answers g f d xs ↔ ∀ x ∈ xs, f c x.2 = f d x.2 := by
  constructor
  · intro same x mem
    rw [← recover g f c unique mem, ← recover g f d unique mem, same]
  · intro agree
    induction xs with
    | nil => simp [answers, materialized, run]
    | cons x xs ih =>
      rw [answers_cons, answers_cons, agree x (List.mem_cons_self ..),
        ih (List.nodup_cons.mp unique).2 (fun y hy => agree y (List.mem_cons_of_mem _ hy))]

variable [DecidableEq R] {r : R} {g : ℕ} {s t : Store R P}

/-- Every sequence of edits and reclamations allowed by the pin protocol
reduces the reuse question to the caller's behavior on the original rows. -/
theorem reuse_iff (f : C → Segment P A) (c d : C)
    (inv : Inv s.grace) (wf : s.WF) (pin : g ∈ s.grace.pins r)
    (moves : Relation.ReflTransGen (Store.Moves r g) s t) :
    answers g f c (s.entries g) = answers g f d (t.entries g) ↔
      ∀ x ∈ s.entries g, f c x.2 = f d x.2 := by
  rw [(Store.entries_moves inv wf pin moves).2.2.2]
  exact answers_eq_iff _ _ _ _ (wf.nodup.sublist (List.filter_sublist.map Prod.fst))

inductive Revision (C : Type) where
  | storage
  | interpret (next : C)

/-- Storage steps leave the caller alone. An allowed change of caller
leaves the receiver alone. The read interface keeps provenance. -/
def theory (P A : Type) (r : R) (g : ℕ) (change : C → C → Prop) : QueryRevision.Theory where
  World := Store R P × C
  Revision := Revision C
  Query := C → Segment P A
  Observation := List (Occurrence ℕ ℕ A)
  Step event before after := match event with
    | .storage => Store.Moves r g before.1 after.1 ∧ before.2 = after.2
    | .interpret d => change before.2 d ∧ after = (before.1, d)
  query w f := answers g f w.2 (w.1.entries g)

/-- The generated possibility of an observable change at a valid pin
comes exactly from a permitted reinterpretation of a visible occurrence. -/
theorem diamond_change_iff (change : C → C → Prop) (f : C → Segment P A) (c : C)
    (inv : Inv s.grace) (wf : s.WF) (pin : g ∈ s.grace.pins r) :
    gsltDiamond (revisionGSLT (theory P A r g change))
      (fun w => (theory P A r g change).query w f ≠ answers g f c (s.entries g)) (s, c) ↔
      ∃ d, change c d ∧ ∃ x ∈ s.entries g, f d x.2 ≠ f c x.2 := by
  classical
  refine (gsltDiamond_spec (revisionGSLT (theory P A r g change))
    (fun w => (theory P A r g change).query w f ≠ answers g f c (s.entries g)) (s, c)).trans ?_
  have unique : ((s.entries g).map Prod.fst).Nodup :=
    wf.nodup.sublist (List.filter_sublist.map Prod.fst)
  constructor
  · rintro ⟨⟨t, d⟩, ⟨event, step⟩, changed⟩
    change answers g f d (t.entries g) ≠ answers g f c (s.entries g) at changed
    cases event with
    | storage =>
      change Store.Moves r g s t ∧ c = d at step
      obtain ⟨moves, eq⟩ := step
      have stable := (reuse_iff f c d inv wf pin (.single moves)).mpr
        (fun x _ => congrArg (fun k => f k x.2) eq)
      exact (changed stable.symm).elim
    | interpret k =>
      change change c k ∧ (t, d) = (s, k) at step
      obtain ⟨allowed, eq⟩ := step
      cases eq
      refine ⟨_, allowed, ?_⟩
      by_contra! same
      exact changed ((answers_eq_iff _ _ _ _ unique).mpr same)
  · rintro ⟨d, allowed, x, mem, diff⟩
    refine ⟨(s, d), ⟨Revision.interpret d, allowed, rfl⟩, ?_⟩
    exact fun same => diff ((answers_eq_iff g f d c unique).mp same x mem)

/-! ## Controls -/

namespace Controls

/-- Two equally old stores show the same payload after one of two equal
occurrences is erased. Erasing identity 0 next distinguishes them. -/
theorem erasure_requires_more_than_values :
    ¬ Factors
      (fun s : {s : Store Unit ℕ // s.WF} => (s.val.grace.gen, s.val.read s.val.grace.gen))
      (fun s => let t := s.val.erase 0; t.read t.grace.gen) := by
  let pair := ((Store.empty : Store Unit ℕ).insert false 7).insert false 7
  have good : pair.WF := (Store.WF.empty.insert false 7).insert false 7
  let first : {s : Store Unit ℕ // s.WF} :=
    ⟨pair.erase 0, good.erase (o := 0) (by unfold pair; decide)⟩
  let second : {s : Store Unit ℕ // s.WF} :=
    ⟨pair.erase 1, good.erase (o := 1) (by unfold pair; decide)⟩
  intro factors
  have same := factors.constantOnFibers first second
  have equal : (first.val.grace.gen, first.val.read first.val.grace.gen) =
      (second.val.grace.gen, second.val.read second.val.grace.gen) := by dsimp only [first, second, pair]; decide
  have result : (first.val.erase 0).read (first.val.erase 0).grace.gen =
      (second.val.erase 0).read (second.val.erase 0).grace.gen := same equal
  exact (by dsimp only [first, second, pair]; decide : (first.val.erase 0).read (first.val.erase 0).grace.gen ≠
    (second.val.erase 0).read (second.val.erase 0).grace.gen) result

/-- A pin protects the stored 7. A live caller may interpret it as 8
and 9. Holding the interpretation fixed rules out a changed answer. -/
theorem live_and_fixed :
    let start := (Store.sevenPinned, false)
    let different := fun w : Store Unit ℕ × Bool =>
      answers 1 exampleMeanings w.2 (w.1.entries 1) ≠
        answers 1 exampleMeanings false (Store.sevenPinned.entries 1)
    gsltDiamond (revisionGSLT (theory ℕ ℕ () 1 (fun _ d => d = true))) different start ∧
    ¬ gsltDiamond (revisionGSLT (theory ℕ ℕ () 1 (@Eq Bool))) different start := by
  have wf₀ := Store.WF.insert (Store.WF.empty (R := Unit) (P := ℕ)) false 7
  have wf : Store.sevenPinned.WF := ⟨wf₀.given, wf₀.settled, wf₀.unborn, wf₀.nodup⟩
  have reach : Reach (Store.empty : Store Unit ℕ).grace Store.sevenPinned.grace :=
    .tail (.single (Store.insert_step Store.WF.empty false 7)) (.pin _ ())
  have inv := Store.inv_reach (s := Store.sevenPinned) reach
  have pin : 1 ∈ Store.sevenPinned.grace.pins () := by decide
  constructor
  · apply (diamond_change_iff (fun _ d => d = true) exampleMeanings false inv wf pin).mpr
    exact ⟨true, rfl, (0, 7), by decide, by decide⟩
  · intro step
    obtain ⟨d, eq, x, _, differs⟩ :=
      (diamond_change_iff (@Eq Bool) exampleMeanings false inv wf pin).mp step
    exact differs (eq ▸ rfl)

/-- With provenance erased, one row can take over another's contribution.
The pointwise condition in `reuse_iff` would be too strong for this observer. -/
theorem provenance_matters :
    let rows := [(0, false), (1, true)]
    let choose := fun (c p : Bool) => if c = p then [7] else []
    let results := fun c => answers 2 choose c rows
    (results false).map Occurrence.row = (results true).map Occurrence.row ∧
      results false ≠ results true := by
  decide

end Controls

#print axioms bag_read
#print axioms reuse_iff
#print axioms diamond_change_iff
#print axioms Controls.erasure_requires_more_than_values
#print axioms Controls.live_and_fixed
#print axioms Controls.provenance_matters

end Mettapedia.GSLT.Dynamics.PinnedInterpretation
