module

public import Mettapedia.Logic.TierZero.ScopedJudgments

/-! # A demand-driven machine for scoped proofs

The active frame contains the remaining goals of one rule application. Entering a
child preserves the caller's pending siblings. Returning requires an empty frame.
This machine checks a proposed sequence of applications and returns. Its stack
carries no theorem cache, so it may revisit a shared subproof.
-/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.TierZero.Scoped.Frames
open Mettapedia.Logic.TierZero.Scoped
open Mettapedia.Logic.TierZero
universe u

inductive Source (R : Type u) where
  | citation (index : Nat)
  | inference (reason : Reason R)
  deriving DecidableEq, Repr

inductive Command (R : Type u) where
  | enter (source : Source R)
  | ret
  deriving DecidableEq, Repr

abbrev Stack (T : Theory.{u}) := List (List (Sequent T))
variable {T : Theory.{u}} [DecidableEq T.Decl] [DecidableEq T.J]

def premises (lib : List (Sequent T)) (g : Sequent T) : Source T.Rule → Option (List (Sequent T))
  | .citation i => if lib[i]? = some g then some [] else none
  | .inference r => do
    let (ps,c) ← (presentation T).inst r g.1
    if c = g then some ps else none

def step (lib : List (Sequent T)) : Stack T → Command T.Rule → Option (Stack T)
  | [] :: k, .ret => some k
  | (g :: siblings) :: k, .enter r => (premises lib g r).map (fun ps => ps :: siblings :: k)
  | _, _ => none

def exec (lib : List (Sequent T)) (s : Stack T) : List (Command T.Rule) → Option (Stack T)
  | [] => some s
  | c :: cs => (step lib s c).bind (fun t => exec lib t cs)

theorem exec_append (lib : List (Sequent T)) (xs ys : List (Command T.Rule)) (s : Stack T) :
    exec lib s (xs ++ ys) = (exec lib s xs).bind (fun t => exec lib t ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons c xs ih => simp only [List.cons_append,exec]; cases step lib s c <;> simp [ih]

/-- A checked source and its certified children license the requested parent. -/
theorem of_premises {lib : List (Sequent T)} {g : Sequent T} {r ps}
    (ok : premises lib g r = some ps) (children : ∀ p ∈ ps, Derives T lib p) : Derives T lib g := by
  cases r with
  | citation i =>
    change (if lib[i]? = some g then some [] else none) = some ps at ok
    split at ok
    · rename_i hit; exact .imported (List.mem_of_getElem? hit)
    · contradiction
  | inference reason =>
    change ((presentation T).inst reason g.1).bind
      (fun row => if row.2 = g then some row.1 else none) = some ps at ok
    cases hi : (presentation T).inst reason g.1 with
    | none => rw [hi] at ok; contradiction
    | some row =>
      obtain ⟨goals,c⟩ := row
      rw [hi] at ok
      change (if c = g then some goals else none) = some ps at ok
      split at ok
      · rename_i same
        obtain rfl := Option.some.inj ok
        exact derivable_iff.mp (same ▸ Derivable.rule (P := presentation T) hi
          (fun p mem _ => derivable_iff.mpr (children p mem)))
      · contradiction

private def Valid (lib : List (Sequent T)) (s : Stack T) := ∀ gs ∈ s, ∀ g ∈ gs, Derives T lib g

private theorem step_back {lib : List (Sequent T)} {s t : Stack T} {c : Command T.Rule}
    (ok : step lib s c = some t) (v : Valid lib t) : Valid lib s := by
  cases s with
  | nil => cases c <;> contradiction
  | cons goals k =>
    cases goals with
    | nil =>
      cases c with
      | enter => contradiction
      | ret => cases ok; simpa [Valid] using v
    | cons g gs =>
      cases c with
      | ret => contradiction
      | enter r =>
        cases hp : premises lib g r with
        | none => simp [step,hp] at ok
        | some ps =>
          simp only [step,hp,Option.map_some,Option.some.injEq] at ok
          subst t
          intro frame hf goal hg
          rcases List.mem_cons.mp hf with rfl | rest
          · rcases List.mem_cons.mp hg with rfl | old
            · exact of_premises hp (v ps (by simp))
            · exact v gs (by simp) goal old
          · exact v frame (by simp [rest]) goal hg

private theorem exec_back {lib : List (Sequent T)} {s t : Stack T} {cs : List (Command T.Rule)}
    (ok : exec lib s cs = some t) (v : Valid lib t) : Valid lib s := by
  induction cs generalizing s with
  | nil => cases ok; exact v
  | cons c cs ih =>
    cases head : step lib s c with
    | none => simp [exec,head] at ok
    | some mid => exact step_back head (ih (by simpa [exec,head] using ok))

private theorem finishChildren {lib : List (Sequent T)} (goals : List (Sequent T)) (k : Stack T)
    (can : ∀ g ∈ goals, ∀ siblings rest, ∃ code, exec lib ((g :: siblings) :: rest) code = some (siblings :: rest)) :
    ∃ code, exec lib (goals :: k) code = some ([] :: k) := by
  induction goals with
  | nil => exact ⟨[], rfl⟩
  | cons g gs ih =>
    obtain ⟨first,a⟩ := can g (by simp) gs k
    obtain ⟨tail,b⟩ := ih (fun x mem => can x (List.mem_cons_of_mem _ mem))
    exact ⟨first ++ tail,by rw [exec_append,a]; exact b⟩

private theorem finishCall {lib : List (Sequent T)} {g : Sequent T} {r ps} (hp : premises lib g r = some ps)
    (can : ∀ x ∈ ps, ∀ siblings rest, ∃ code, exec lib ((x :: siblings) :: rest) code = some (siblings :: rest))
    (siblings : List (Sequent T)) (rest : Stack T) :
    ∃ code, exec lib ((g :: siblings) :: rest) code = some (siblings :: rest) := by
  obtain ⟨inner,done⟩ := finishChildren ps (siblings :: rest) can
  exact ⟨.enter r :: (inner ++ [.ret]),by simp [exec,step,hp,exec_append,done]⟩

/-- A proof may be executed under an arbitrary suspended caller. -/
theorem return_to_caller {lib : List (Sequent T)} {g : Sequent T} (proof : Derives T lib g) :
    ∀ siblings rest, ∃ code, exec lib ((g :: siblings) :: rest) code = some (siblings :: rest) := by
  induction proof with
  | @imported g mem =>
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp mem
    exact finishCall (r := .citation i) (ps := []) (by simp [premises,hi]) (by simp)
  | @localAt Γ i j hit =>
    exact finishCall (r := .inference (.localAt i)) (ps := []) (by simp [premises,presentation,hit]) (by simp)
  | @applyRule Γ r ps j hit _ ih =>
    apply finishCall (r := .inference (.applyRule r)) (ps := ps.map (under Γ)) (by simp [premises,presentation,hit])
    intro x mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact ih p hp

theorem frames_iff (lib : List (Sequent T)) (g : Sequent T) :
    (∃ code, exec lib [[g]] code = some []) ↔ Derives T lib g := by
  constructor
  · rintro ⟨cs,h⟩
    exact exec_back h (by simp [Valid]) [g] (by simp) g (by simp)
  · intro h
    obtain ⟨code,done⟩ := return_to_caller h [] []
    exact ⟨code ++ [.ret],by rw [exec_append,done]; rfl⟩

theorem frames_iff_graph (lib : List (Sequent T)) (g : Sequent T) :
    (∃ code, exec lib [[g]] code = some []) ↔ ∃ dag root, checkGraph lib dag root g = true :=
  (frames_iff lib g).trans (graph_iff lib g).symm

end Mettapedia.Logic.TierZero.Scoped.Frames
