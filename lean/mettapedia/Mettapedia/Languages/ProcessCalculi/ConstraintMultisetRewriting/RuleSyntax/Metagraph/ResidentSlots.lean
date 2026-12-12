module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentBranchReadback

/-! # The allocation boundary for a shared resident name
Abstract an allocation slot by the identity it denotes, not the current
value bound to that variable. Bindings may be undone; a resident-to-slot
table retained across that undo must still denote the same variables.
A pre-reserved prefix suffices for arbitrary nested marks. This is not a
requirement to reserve the entire store for every implementation. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentSlots
open Mettapedia.Logic.LP ResidentBranchReadback OpenBagVariants
variable {V : Type*} {σ : LPSignature}

structure Arena (V : Type*) where
  live : List V
  marks : List Nat
  deriving DecidableEq, Repr

inductive Command (V : Type*) where
  | issue (v : V) | mark | undo | keep
  deriving DecidableEq, Repr

def step (s : Arena V) : Command V → Arena V
  | .issue v => {s with live:=s.live++[v]}
  | .mark => {s with marks:=s.live.length::s.marks}
  | .undo => match s.marks with | [] => s | n::ms => ⟨s.live.take n,ms⟩
  | .keep => {s with marks:=s.marks.tail}

def run (s : Arena V) (actions : List (Command V)) := actions.foldl step s

def Reserved (base : List V) (s : Arena V) :=
  (∃ extra, s.live = base++extra) ∧ ∀ n ∈ s.marks, base.length ≤ n

theorem step_preserves (base : List V) (s : Arena V) (ok : Reserved base s) (a : Command V) :
    Reserved base (step s a) := by
  obtain ⟨⟨xs,he⟩,old⟩ := ok
  cases a with
  | issue v => exact ⟨⟨xs++[v],by simp [step,he]⟩,old⟩
  | mark => exact ⟨⟨xs,he⟩,fun n h => (List.mem_cons.mp h).elim
      (fun eq => by rw [eq,he]; simp) (old n)⟩
  | keep => exact ⟨⟨xs,he⟩,fun n h => old n (List.mem_of_mem_tail h)⟩
  | undo =>
    cases m : s.marks with
    | nil => simpa [step,m,Reserved] using (show Reserved base s from ⟨⟨xs,he⟩,old⟩)
    | cons n ms =>
      have lo := old n (by simp [m])
      refine ⟨⟨xs.take (n-base.length),?_⟩,?_⟩
      · simp [step,m,he,List.take_append,lo]
      · intro t h; have tail : t ∈ ms := by simpa [step,m] using h
        exact old t (by rw [m]; exact .tail _ tail)

theorem run_preserves (base : List V) (s : Arena V) (ok : Reserved base s) (actions : List (Command V)) :
    Reserved base (run s actions) := by
  induction actions generalizing s with
  | nil => exact ok
  | cons a rest ih => exact ih _ (step_preserves base s ok a)

def start (base : List V) : Arena V := ⟨base,[]⟩

/-- Slot numbers in the initial prefix denote the same names after any
sequence of speculative allocations, nested undo, and mark release. -/
theorem resident_lookup (base : List V) (actions : List (Command V)) {i : Nat} {v : V}
    (used : base[i]? = some v) : (run (start base) actions).live[i]? = some v := by
  obtain ⟨⟨tail,shape⟩,_⟩ := run_preserves base (start base) ⟨⟨[],by simp [start]⟩,by simp [start]⟩ actions
  simpa only [shape,List.getElem?_append_left (List.getElem?_eq_some_iff.mp used).choose] using used

theorem recycled :
    let open_ := step (start ([] : List Nat)) .mark
    let l := step open_ (.issue 17)
    let r := step (step l .undo) (.issue 23)
    l.live[0]? = some 17 ∧ r.live[0]? = some 23 := by decide

variable [DecidableEq σ.vars]
def layout (s : ResidentBranchReadback.State σ) := ((s.roots++s.caller).flatMap occurrences).dedup

def fromImages (ids : List σ.vars) (images : List (Term σ)) : Subst σ := fun v =>
  (images[ids.idxOf v]?).getD (.var v)

private theorem located [DecidableEq V] (vs : List V) (v : V) (mem : v ∈ vs) : vs[vs.idxOf v]? = some v := by
  induction vs with
  | nil => simp at mem
  | cons h t ih =>
    by_cases same : h=v
    · subst h; simp
    · simpa [same] using ih ((List.mem_cons.mp mem).resolve_left (Ne.symm same))

theorem layout_live (s : ResidentBranchReadback.State σ) (v : σ.vars) : v ∈ layout s ↔ v ∈ liveNames s := by simp [layout,liveNames]

/-- A scoped image of each live variable is sufficient, and a wrong
image of any live variable is observable in a positioned readback. A
bag-only observer can forget more; it has a different equivalence. -/
theorem close_exact (s : ResidentBranchReadback.State σ) (θ : Subst σ) (images : List (Term σ)) :
    materialize (fromImages (layout s) images) s = materialize θ s ↔
      ∀ v ∈ layout s, (images[(layout s).idxOf v]?).getD (.var v) = θ v := by
  rw [live_images_exact]
  simp only [fromImages,layout_live]

set_option backward.isDefEq.respectTransparency false in
theorem snapshot (s : ResidentBranchReadback.State σ) (θ : Subst σ) :
    materialize (fromImages (layout s) ((layout s).map θ)) s = materialize θ s := by
  apply (close_exact s θ ((layout s).map θ)).mpr
  intro v m
  rw [List.getElem?_map,located (layout s) v m]; rfl

theorem stable_frame (s : ResidentBranchReadback.State σ) (actions : List (Command σ.vars)) {v : σ.vars} (m : v ∈ liveNames s) :
    (run (start (layout s)) actions).live[(layout s).idxOf v]? = some v :=
  resident_lookup _ _ (located _ _ ((layout_live ..).mpr m))

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ResidentSlots
