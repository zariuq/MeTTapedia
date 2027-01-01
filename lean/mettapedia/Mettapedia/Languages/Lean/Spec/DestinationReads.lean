module

public import Mettapedia.Languages.Lean.Spec.SourceGrowth
public import Mettapedia.Machines.EqualityReads

/-!
# How many destination lookups must a returning file make?

Fix an admitted file, a starting library and a policy. The client
receives an extension through individual name lookups, each returning
a full declaration or a miss. It may inspect all fields at no further
charge and adapt any later choice. Only extensions with an admission
history count in the lower bound. No auxiliary index, change log or
summary is supplied.

A successful return requires one read for every name written by the
file. This includes all the members of a simultaneous declaration.
Every particular failure has a one-read certificate. The observation
metric does not count instructions, storage or work inside a lookup.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.Lean.Spec.Source.Destination

open _root_.Lean (Name)
open Check (Decl)
open Revision Revision.Theory
open Mettapedia.Machines.ReadOnlyQuery

abbrev Reader := Program Name (Option ConstInfo) Bool

def Solves (p : AxiomPolicy) (t : Theory) (ds : List Decl) (reader : Reader) :=
  ∀ u, History p u → Grows t u →
    ((run u.env.lookup reader).answer = true ↔ Admissible p u ds)

def cost (reader : Reader) (u : Theory) :=
  (run u.env.lookup reader).reads.length

def scan : List Name → Reader
  | [] => .pure true
  | n :: ns => .read n fun reply => if reply.isNone then scan ns else .pure false

variable {p : AxiomPolicy} {t u : Theory} {ds : List Decl} {r : Reader} {n : Name}

theorem scan_iff (names : List Name) (u : Theory) :
    (run u.env.lookup (scan names)).answer = true ↔
      ∀ n ∈ names, u.env.lookup n = none := by
  induction names with
  | nil => simp [run, scan]
  | cons n rest ih =>
    cases h : u.env.lookup n <;> simp [scan, run, h, ih]

theorem scan_bound (names : List Name) (u : Theory) : cost (scan names) u ≤ names.length := by
  induction names with
  | nil => exact Nat.le_refl _
  | cons n rest ih =>
    cases h : u.env.lookup n <;> simp [cost, scan, run, h] at ih ⊢
    exact ih

theorem solves (ok : Valid t) (file : Admissible p t ds) :
    Solves p t ds (scan (destinations ds)) :=
  fun u _ more => (scan_iff _ u).trans (file.extend_iff ok more).symm

/-- Adding an actual closed theorem at an unread address would preserve
the run and invalidate the publication. -/
theorem necessary (correct : Solves p t ds r) (history : History p u)
    (more : Grows t u) (yes : Admissible p u ds) (used : n ∈ destinations ds) :
    n ∈ Equality.addresses r u.env.lookup := by
  by_contra absent
  obtain ⟨step, extension, blocked⟩ := yes.competing history used
  have same := Equality.same_path u.env.lookup (occupy u n).env.lookup r
    (fun m read => occupy_ne (by rintro rfl; contradiction))
  have answer := (correct u history more).mpr yes
  rw [same] at answer
  exact blocked ((correct _ step (more.trans extension)).mp answer)

/-- The lower bound is attained by the list computed from the entries,
without sorting them or deduplicating them. -/
theorem positive (prior : History p t) (file : Admissible p t ds)
    (history : History p u) (more : Grows t u) (yes : Admissible p u ds) :
    cost (scan (destinations ds)) u = (destinations ds).length ∧
      ∀ reader, Solves p t ds reader → (destinations ds).length ≤ cost reader u := by
  have least (reader : Reader) (correct : Solves p t ds reader) :
      (destinations ds).length ≤ cost reader u := by
    have sub : destinations ds ⊆ Equality.addresses reader u.env.lookup :=
      fun _ hit => necessary correct history more yes hit
    simpa only [Equality.addresses, List.length_map, cost] using yes.unique.length_le_of_subset sub
  exact ⟨Nat.le_antisymm (scan_bound ..) (least _ (solves prior.valid file)), least⟩

theorem negative (prior : History p t) (file : Admissible p t ds)
    (history : History p u) (more : Grows t u) (no : ¬Admissible p u ds) :
    (∃ reader, Solves p t ds reader ∧ cost reader u = 1) ∧
      ∀ reader, Solves p t ds reader → 0 < cost reader u := by
  have conflict := mt (file.extend_iff prior.valid more).mpr no
  push Not at conflict
  obtain ⟨k, used, occupied⟩ := conflict
  constructor
  · have same (u : Theory) : (∀ n ∈ k :: destinations ds, u.env.lookup n = none) ↔
        (∀ n ∈ destinations ds, u.env.lookup n = none) := by
      rw [List.forall_mem_cons]
      exact ⟨And.right, fun h => ⟨h k used, h⟩⟩
    refine ⟨scan (k :: destinations ds), fun u _ grows =>
      (scan_iff _ _).trans ((same u).trans (file.extend_iff prior.valid grows).symm), ?_⟩
    simp [cost, run, scan, Option.isNone_iff_eq_none, occupied]
  · intro reader correct
    cases reader with
    | pure answer =>
      have good := (correct t prior (.refl _)).mpr file
      exact (no ((correct _ history more).mp good)).elim
    | read => exact Nat.succ_pos _

end Mettapedia.Languages.Lean.Spec.Source.Destination
