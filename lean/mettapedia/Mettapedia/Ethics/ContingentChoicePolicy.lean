module

public import Mettapedia.Ethics.ContingentChoice
public import Mettapedia.GSLT.Core.ResolverAttainment

/-! # Synthesizing a policy from the whole finite choice point

The search computes all viable first moves. A caller can inspect the whole
menu or supply an explicit selection rule to realize a plan.
Any total resolver that takes its answer from this menu synthesizes a plan
that meets the same bounded all-replies contract.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.ContingentChoice
variable {W A Q B : Type*}

inductive Move (A Q : Type*) where
  | commit (a : A) | inquire (q : Q)
  deriving DecidableEq, Repr

abbrev Pick (X : Type*) := (head : X) → (tail : List X) → {x // x ∈ head :: tail}

def Pick.byScore {X V : Type*} [LinearOrder V] (score : X → V) : Pick X := fun head tail =>
  ⟨GSLT.ResolverAttainment.best score head tail, (GSLT.ResolverAttainment.best_spec score head tail).1⟩

def pick? {X : Type*} (pick : Pick X) : List X → Option X
  | [] => none
  | head :: tail => some (pick head tail).val

private theorem picked_mem {X : Type*} (pick : Pick X) {xs : List X} {x : X} (result : pick? pick xs = some x) :
    x ∈ xs := by
  cases xs with
  | nil => cases result
  | cons h t => exact Option.some.inj result ▸ (pick h t).property

namespace Problem
variable (p : Problem W A Q B) [DecidableEq B]

def firstMoves : ℕ → List W → List (Move A Q)
  | 0,c => (p.commitments c).map .commit
  | n+1,c => (p.commitments c).map .commit ++ (p.goodQuestions (p.solvable n) c).map .inquire

theorem solvable_eq_nonempty (n : ℕ) (c : List W) :
    p.solvable n c = !(p.firstMoves n c).isEmpty := by
  cases n <;> simp [solvable,firstMoves]

/-- The resolver may depend on the current cell and internal model state.
An observation the model cannot update on suspends that branch. -/
def realizeWith {M : Type*} (rank : M → List W → Pick (Move A Q)) (update : M → Q → B → Option M) :
    (n : ℕ) → List W → M → Plan A Q B n
  | 0,c,m => match pick? (rank m c) (p.firstMoves 0 c) with
    | some (.commit a) => .commit a
    | _ => .suspend
  | n+1,c,m => match pick? (rank m c) (p.firstMoves (n+1) c) with
    | some (.commit a) => .commit a
    | some (.inquire q) => .ask q (fun b => match update m q b with
      | none => .suspend
      | some next => realizeWith rank update n (p.posterior c q b) next)
    | none => .suspend

def realize (pick : Pick (Move A Q)) (n : ℕ) (c : List W) : Plan A Q B n :=
  p.realizeWith (fun (_ : Unit) _ => pick) (fun _ _ _ => some ()) n c ()

omit [DecidableEq B] in
private theorem commits_work {c : List W} {a : A} (valid : a ∈ p.commitments c)
    {w : W} (member : w ∈ c) (n : ℕ) : p.works (Plan.commit (n := n) a) w := by
  obtain ⟨listed,all⟩ := (p.mem_commitments ⟨w,member⟩).mp valid
  exact ⟨listed,all w member⟩

private theorem exists_pick (pick : Pick (Move A Q)) {n : ℕ} {c : List W} (can : p.solvable n c = true) :
    ∃ move, pick? pick (p.firstMoves n c) = some move := by
  rw [solvable_eq_nonempty] at can
  cases h : p.firstMoves n c with
  | nil => simp [h] at can
  | cons head tail => exact ⟨_,rfl⟩

/-- Successful synthesis survives changes of internal belief if every
possible reply of a viable inquiry supports an update into the next
admissible belief state. Scores and their changes are otherwise arbitrary. -/
theorem realizeWith_works {M : Type*} (rank : M → List W → Pick (Move A Q))
    (update : M → Q → B → Option M) (consistent : M → List W → Prop)
    (supported : ∀ m c, consistent m c → ∀ n q, q ∈ p.goodQuestions (p.solvable n) c →
      ∀ b ∈ p.replies c q, ∃ next, update m q b = some next ∧ consistent next (p.posterior c q b))
    (n : ℕ) (c : List W) (m : M) (sound : consistent m c) (can : p.solvable n c = true) :
    ∀ w ∈ c, p.works (p.realizeWith rank update n c m) w := by
  induction n generalizing c m with
  | zero =>
    obtain ⟨move,selected⟩ := p.exists_pick (rank m c) can
    have mem := picked_mem (rank m c) selected
    cases move with
    | inquire q => simp [firstMoves] at mem
    | commit a =>
      have valid : a ∈ p.commitments c := by simpa [firstMoves] using mem
      simpa only [realizeWith,selected] using fun w (hw : w ∈ c) => p.commits_work valid hw 0
  | succ n ih =>
    obtain ⟨move,selected⟩ := p.exists_pick (rank m c) can
    have mem := picked_mem (rank m c) selected
    cases move with
    | commit a =>
      have valid : a ∈ p.commitments c := by simpa [firstMoves] using mem
      simpa only [realizeWith,selected] using fun w (hw : w ∈ c) => p.commits_work valid hw (n+1)
    | inquire q =>
      have valid : q ∈ p.goodQuestions (p.solvable n) c := by simpa [firstMoves] using mem
      intro w hw
      obtain ⟨listed,available,branches⟩ := (p.mem_goodQuestions ⟨w,hw⟩).mp valid
      simp only [realizeWith,selected,works]
      refine ⟨listed,available w hw,?_⟩
      rintro ⟨b,v⟩ reply
      have hv : v ∈ p.posterior c q b := p.mem_posterior.mpr ⟨w,hw,reply⟩
      have hb := p.mem_replies.mpr ⟨v,hv⟩
      obtain ⟨next,changed,ok⟩ := supported m c sound n q valid b hb
      simp only [changed]
      exact ih _ next ok (branches b hb) v hv

theorem realize_works (pick : Pick (Move A Q)) (n : ℕ) (c : List W) (can : p.solvable n c = true) :
    ∀ w ∈ c, p.works (p.realize pick n c) w :=
  p.realizeWith_works (fun (_ : Unit) _ => pick) (fun _ _ _ => some ())
    (fun m _ => m = ()) (fun _ _ _ _ _ _ _ _ => ⟨(),rfl,rfl⟩) n c () rfl can

end Problem
end Mettapedia.Ethics.ContingentChoice
