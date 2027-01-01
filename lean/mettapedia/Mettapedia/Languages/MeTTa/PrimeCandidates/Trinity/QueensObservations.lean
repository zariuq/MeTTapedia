module

public import Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.QueensFrontier

/-!
# What the queens search needs after a guard changes

The lifted program receives evidence for its exact question but branches
only on the decision. After a reply, its subtree therefore determines the
continuation at every other legal reply to that question. An unanswered
question still needs its continuation.

A caller inspecting the row that supplied a collision can distinguish two
rejections even though both rule out the same placement.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Natural.Recorded

open Mettapedia.Languages.MeTTa.Relay Handler AllResults RetainedAnswers
open RequestFrontier.Saved
open Mettapedia.GSLT.Core.NonFactorization
open Frontier (Job)

abbrev Table := Known GuardEvidence

/-- Drop every consumed continuation, keeping the query, evidence and
resulting subtree. -/
def compact (u : Table) (p : Job) : Selective Query GuardEvidence Board :=
  retain (fun _ => false) (save u (withEvidence p))

/-- The two negative witnesses can differ. The continuations of a lifted
program use only the decision at this very column and board. -/
theorem rebuild (u : Table) (p : Job) : reconstruct (compact u p) = withEvidence p := by
  unfold compact
  induction p with
  | ret | fail => rfl
  | choose p q ip iq => simp only [withEvidence, save, retain, reconstruct, ip, iq]
  | ask q k ih =>
    cases h : u q with
    | none => simp [withEvidence, save, h, retain, reconstruct]
    | some a =>
      simp only [withEvidence, save, h, retain, Bool.false_eq_true, ↓reduceIte, reconstruct, ih]
      exact congrArg (Program.ask q) (funext fun b =>
        congrArg (fun x => withEvidence (k x)) (Subsingleton.elim (decision a) (decision b)))

/-- The direct reader uses the old subtree for a replacement and
reports just the open question on withdrawal. It need not reconstruct
the program or re-enter an already answered continuation. -/
theorem read (u v : Table) (p : Job) :
    view v (compact u p) = observe (decisions v) p := by
  rw [← same_observation]
  unfold compact
  induction p with
  | ret | fail => simp [withEvidence, save, retain, view, run, OpenBag.project]
  | choose p q ip iq => simp [withEvidence, save, retain, view, run, ip, iq]
  | ask q k ih =>
    cases h : u q with
    | none => simp [withEvidence, save, h, retain, view]
    | some a =>
      cases e : v q with
      | none => simp [withEvidence, save, h, retain, view, e, run, OpenBag.project]
      | some b =>
        simp [withEvidence, save, h, retain, view, e, run, ih,
          Subsingleton.elim (decision a) (decision b)]

/-- A new order of offers preserves the open bag. For ordered execution
the same compact record supplies the program under the new binders. -/
theorem change_menu {cs ds : List Int} (h : cs.Perm ds) (u v : Table) (n : Nat) (xs : Board) :
    let t := compact u (place cs n xs)
    view v t = observe (decisions v) (place ds n xs) ∧
    save v (reorderCode h n (reconstruct t)) = save v (withEvidence (place ds n xs)) := by
  intro t
  exact ⟨(read u v _).trans (open_perm h _ _ _), by unfold t; rw [rebuild, code]⟩

/-- This legal suffix threatens column 1 both from the nearest queen's
file and from a diagonal two rows away. -/
def collision : Query := (1, widen [1,3])

def near : GuardEvidence collision := .clash (.col (q := 1) (xs := [3]))

def far : GuardEvidence collision := .clash (.next (r := 1) (.down (q := 1) (xs := [])))

def report (e : GuardEvidence collision) : Table := learn (fun _ => none) collision e

/-- A direct cut cannot reinstate the missing closure. A query about
the open bag still succeeds on replacement and on withdrawal. -/
theorem one_guard :
    let t := compact (report near) (place [1] 1 [1,3])
    tryCut (report far) t = none ∧ view (report far) t = 0 ∧
    tryCut (fun _ => none) t = none ∧ view (fun _ => none) t = {.inr collision} := by
  intro t
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · unfold t
    rw [read]
    rfl
  · rfl
  · unfold t
    rw [read]
    simp [observe, place, pick, continueWith, run, decisions, OpenBag.project, collision, widen]

/-- At the nearest collision the client and a constant refusal give
the same record. Their future results differ on the other witness. -/
theorem reads_origin :
    let u := report near
    let v := report far
    decisions u = decisions v ∧
    ¬ Factors (fun p : Checked => retain (fun _ => false) (save u p))
      (fun p => (run v p).map OpenBag.project) := by
  intro u v
  refine ⟨change_reason near far _, ?_⟩
  let client : Checked := .ask collision fun e =>
    if e.origin = some 0 then .fail else .ret [1,3]
  let refuse : Checked := .ask collision fun _ => .fail
  intro recover
  have eq := recover.constantOnFibers client refuse (by rfl)
  have size := congrArg Multiset.card eq
  change 1 = 0 at size
  contradiction

/-- The outstanding continuation cannot in general be replaced by its
journal. Before any answers arrive, filling one row and filling two rows
give the same two waiting histories. After 1 clears, the former delivers
a board and the latter asks both guards on the extended board. -/
theorem needs_waiting :
    let u : Table := fun _ => none
    let v := learn u (1, []) (.clear (.noRows 1))
    let p := fun n => place [1,3] n []
    ¬ Factors (fun n => (compact u (p n)).explanations)
      (fun n => observe (decisions v) (p n)) := by
  intro u v p recover
  have eq := recover.constantOnFibers 1 2 (by rfl)
  have size := congrArg Multiset.card eq
  change 2 = 3 at size
  contradiction

#print axioms rebuild
#print axioms read
#print axioms change_menu
#print axioms one_guard
#print axioms reads_origin
#print axioms needs_waiting

end Mettapedia.Languages.MeTTa.PrimeCandidates.Trinity.Queens.Natural.Recorded
