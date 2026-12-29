module

public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.ArticleInversion
public import Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.Execution

/-!
# Exact dependencies of a Lean article

Each occurrence of a declaration gives a mathematical question in the
library published strictly before it. This is a sequence, since a
requirement can recur in a different environment.

For a well-scoped file, derivability of the closed article is equivalent
to derivability of all of these questions. The result also applies to a
checker using selected programs and shortened stored declarations. Its
recovered questions refer to the full declarations as written.
-/

@[expose] public section

set_option autoImplicit false
set_option maxRecDepth 32768
set_option smartUnfolding false
set_option Elab.async false

namespace Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrder

open Mettapedia.GSLT.Compilation.Correctness
open Mettapedia.GSLT.Compilation.Correctness.JudgmentsWithProofs hiding table
open CodedDerivations
open FamilyFormation (DerivesWith EqualityLaw reconstructed)
open Articles (Policy publishing admitted checked)
open Files (Names Issued)

variable {N : Type} {p : Policy}
abbrev Library (N : Type) := List (N × Files.Says N)
abbrev Task (N : Type) := Library N × Files.Says N

/-- Only publication changes the library. -/
def after : Library N → List (publishing N p).Step → Library N
  | old, [] => old
  | old, .publish c S :: ss => after ((c, S) :: old) ss
  | old, .require _ :: ss | old, .lemma _ :: ss => after old ss

/-- Auxiliary lemmas are absent from the article. Checking a claim
leaves the following library unchanged even when the claim is repeated. -/
def tasks : Library N → List (publishing N p).Step → List (Task N)
  | _, [] => []
  | old, .publish c S :: ss => (old, S) :: tasks ((c, S) :: old) ss
  | old, .require S :: ss => (old, S) :: tasks old ss
  | old, .lemma _ :: ss => tasks old ss

theorem tasks_append (old : Library N) (xs ys : List (publishing N p).Step) :
    tasks old (xs ++ ys) = tasks old xs ++ tasks (after old xs) ys := by
  induction xs generalizing old with
  | nil => rfl
  | cons x xs ih =>
    cases x with
    | «lemma» _ => exact ih old
    | publish c S => exact congrArg (List.cons (old, S)) (ih ((c, S) :: old))
    | require S => exact congrArg (List.cons (old, S)) (ih old)

variable (C : GuardedPremises.Interpretation (Names N))

/-- The permission asked of a particular environment. -/
def Allows (p : Policy) (old : Library N) (S : Files.Says N) : Prop :=
  DerivesWith (reconstructed logicText) (Names N) C (EqualityLaw ⊔ Lines (Issued old))
    ⟨[], [], admitted p.term S⟩

theorem reuse {small large : Library N} {S : Files.Says N}
    (contains : ∀ e ∈ small, e ∈ large) (h : Allows C p small S) : Allows C p large S := by
  refine DerivesWith.mono _ _ C (sup_le_sup_left (Lines.mono ?_) _) h
  rintro _ ⟨e, mem, rfl⟩
  exact ⟨e, contains e mem, rfl⟩

theorem allows_iff (old : Library N) (S : Files.Says N) :
    (pageOf logicText).Cites (V := Empty) (.equality _ _) (((publishing N p).facts old).map .closed)
      ⟨[], [], (publishing N p).admitted S⟩ ↔ Allows C p old S := by
  have same : Issued old = (· ∈ (publishing N p).facts old) := funext fun _ => propext List.mem_map.symm
  unfold Allows
  rw [same]
  exact ((pageOf logicText).cites_closed _ _ _).trans
    (((pageOf logicText).derivesBy_iff C _).trans (derived_iff fits_logic C _))

def Ready (p : Policy) (work : List (Task N)) : Prop := ∀ t ∈ work, Allows C p t.1 t.2

variable [DecidableEq N]

theorem steps_iff {old : Library N} {ss : List (publishing N p).Step}
    (names : (publishing N p).Scoped (old.map (·.1)) ss) :
    (publishing N p).Accepts (.equality _ _) (old.map (·.1)) (((publishing N p).facts old).map .closed) ss ↔
      Ready C p (tasks old ss) := by
  induction ss generalizing old with
  | nil => exact iff_of_true trivial fun _ none => (List.not_mem_nil none).elim
  | cons x xs ih =>
    cases x with
    | «lemma» a => exact False.elim names
    | publish c S =>
      rw [Page.Publishing.Accepts, tasks, Ready, List.forall_mem_cons]
      exact (and_iff_right names.1).trans
        (and_congr (allows_iff C old S) (ih (old := (c, S) :: old) names.2))
    | require S =>
      rw [Page.Publishing.Accepts, tasks, Ready, List.forall_mem_cons]
      exact (and_iff_right names.1).trans (and_congr (allows_iff C old S) (ih names.2))

theorem checked_iff {ss : List (publishing N p).Step} (names : (publishing N p).Scoped [] ss) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf ss)⟩ ↔ Ready C p (tasks [] ss) :=
  (Articles.article_iff C names).trans (steps_iff C (old := []) names)

/-- The questions for two consecutive parts can be solved independently
once the second part is given precisely the library of the first. -/
theorem append_iff {xs ys : List (publishing N p).Step}
    (names : (publishing N p).Scoped [] (xs ++ ys)) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf (xs ++ ys))⟩ ↔
        Ready C p (tasks [] xs) ∧ Ready C p (tasks (after [] xs) ys) := by
  rw [checked_iff C names, tasks_append]
  exact List.forall_mem_append

variable {F : GuardedPremises.Interpretation (movedFrame logic.withSplices (Names N))}

theorem scoped_steps {old : Library N} {ss : List (publishing N p).Step}
    (h : Execution.Checks F p old ss) : (publishing N p).Scoped (old.map (·.1)) ss := by
  induction h with
  | empty => trivial
  | require ready _ _ ih => exact ⟨ready, ih⟩
  | publish fresh ready _ _ _ ih => exact ⟨⟨fresh, ready⟩, ih⟩

/-- The stored bodies in the selected execution may differ from
the file. These obligations contain every original body. -/
theorem original (M : Places N) {ss : List (publishing N p).Step}
    (h : Execution.Checks F p [] ss) : Ready C p (tasks [] ss) :=
  (checked_iff C (scoped_steps h)).mp (Execution.article F M C h).2

theorem before_publish (M : Places N) {xs ys : List (publishing N p).Step} {c : N} {S : Files.Says N}
    (h : Execution.Checks F p [] (xs ++ .publish c S :: ys)) : Allows C p (after [] xs) S :=
  original C M h (after [] xs, S) (by
    rw [tasks_append]
    exact List.mem_append_right _ (List.mem_cons_self (l := tasks ((c, S) :: after [] xs) ys)))

theorem refused_before (M : Places N) {xs ys : List (publishing N p).Step} {c : N} {S : Files.Says N}
    (no : ¬ Allows C p (after [] xs) S) :
    ¬ Execution.Checks F p [] (xs ++ .publish c S :: ys) :=
  fun h => no (before_publish C M h)

/-- A repeated assertion is checked at both occurrences. It never
publishes itself, so it cannot change the context of the next assertion. -/
theorem repeated (S : Files.Says N) (ready : (publishing N p).Over [] (s := (publishing N p).entry) S) :
    DerivesWith (reconstructed logicText) (Names N) C EqualityLaw
      ⟨[], [], checked p.term ((publishing N p).articleOf [.require S, .require S])⟩ ↔ Allows C p [] S := by
  have ok : (publishing N p).Scoped [] [.require S, .require S] := ⟨ready, ready, trivial⟩
  refine (checked_iff C ok).trans ?_
  exact ⟨fun h => h _ List.mem_cons_self, fun h => List.forall_mem_cons.mpr
    ⟨h, List.forall_mem_cons.mpr ⟨h, fun _ none => (List.not_mem_nil none).elim⟩⟩⟩

/-- Two publications with the same external name fail the side condition
even if the underlying nameless article could be opened another way. -/
theorem duplicate (p : Policy) (c : N) (S T : Files.Says N) :
    ¬ (publishing N p).Scoped [] [.publish c S, .publish c T] :=
  fun h => h.2.1.1 List.mem_cons_self

end Mettapedia.Logic.TierZero.Adequacy.LeanComputationSource.DeclarationOrder
