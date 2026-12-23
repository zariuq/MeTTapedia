module

public import Std

/-!
# Scheduling immutable definitions between ordered events

Keys denote logical occurrences, before bank assignment. An exchange may
share any number of reads. It cannot change a writer, cross an observation,
or move a declaration. Equivalence concerns successful replay, including
the final world. Failure diagnostics require preserving the original order.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Logic.TierZero.QDag.Schedule

variable {K W α : Type}

structure World (K W α : Type) where
  context : W
  entries : K → Option α

structure Let (K W α : Type) where
  key : K
  needs : List K
  eval : W → List α → Option α

def Independent (a b : Let K W α) : Prop :=
  a.key ≠ b.key ∧ a.key ∉ b.needs ∧ b.key ∉ a.needs

theorem Independent.symm {a b : Let K W α} (h : Independent a b) :
    Independent b a := ⟨h.1.symm,h.2.2,h.2.1⟩

def gather (e : K → Option α) : List K → Option (List α)
  | [] => some []
  | k :: ks => do
    let a ← e k
    let as ← gather e ks
    return a :: as

variable [DecidableEq K]

def install (w : World K W α) (k : K) (a : α) : World K W α :=
  { w with entries := fun j => if j = k then some a else w.entries j }

def compute (a : Let K W α) (w : World K W α) : Option α :=
  if (w.entries a.key).isSome then none
  else (gather w.entries a.needs).bind (a.eval w.context)

theorem gather_other (w : World K W α) (k : K) (x : α) (ks : List K)
    (miss : k ∉ ks) :
    gather (install w k x).entries ks = gather w.entries ks := by
  induction ks with
  | nil => rfl
  | cons j js ih =>
    simp only [List.mem_cons, not_or] at miss
    rw [gather, gather, ih miss.2]
    simp [install, Ne.symm miss.1]

theorem compute_other {a b : Let K W α} (h : Independent a b)
    (w : World K W α) (x : α) :
    compute b (install w a.key x) = compute b w := by
  simp only [compute, gather_other w _ _ _ h.2.1]
  simp [install, Ne.symm h.1]

theorem install_comm (w : World K W α) {j k : K} (ne : j ≠ k) (x y : α) :
    install (install w j x) k y = install (install w k y) j x := by
  simp only [install]
  congr 1
  funext i
  by_cases h : i = j
  · subst i; simp [ne]
  · simp [h]

inductive Event (K W α : Type) where
  | bind (a : Let K W α)
  | barrier (effect : World K W α → Option (World K W α))

def run (w : World K W α) : List (Event K W α) → Option (World K W α)
  | [] => some w
  | .bind a :: es => (compute a w).bind fun x => run (install w a.key x) es
  | .barrier f :: es => (f w).bind fun u => run u es

theorem exchange (w : World K W α) {a b : Let K W α} (ok : Independent a b)
    (es : List (Event K W α)) :
    run w (.bind a :: .bind b :: es) = run w (.bind b :: .bind a :: es) := by
  simp only [run, compute_other ok, compute_other ok.symm]
  cases compute a w <;> cases compute b w <;> simp [install_comm w ok.1]

/-- Exchanges are generated locally. A common prefix may contain arbitrary
committed events. No generator moves a bind past such an event. -/
inductive Reorder : List (Event K W α) → List (Event K W α) → Prop
  | refl (es) : Reorder es es
  | swap {a b : Let K W α} (h : Independent a b) (es) :
    Reorder (.bind a :: .bind b :: es) (.bind b :: .bind a :: es)
  | under {xs ys} (e) (h : Reorder xs ys) : Reorder (e :: xs) (e :: ys)
  | trans {xs ys zs} (h : Reorder xs ys) (k : Reorder ys zs) : Reorder xs zs

theorem Reorder.same {xs ys : List (Event K W α)} (h : Reorder xs ys)
    (w : World K W α) : run w xs = run w ys := by
  induction h generalizing w with
  | refl => rfl
  | swap h es => exact exchange w h es
  | under e _ ih =>
    cases e <;> simp only [run] <;> congr 1 <;> funext <;> apply ih
  | trans _ _ left right => exact (left w).trans (right w)

theorem unused_run (w : World K W α) (k : K) (x : α) (bs : List (Let K W α))
    (fresh : ∀ b ∈ bs, k ≠ b.key ∧ k ∉ b.needs) :
    run (install w k x) (bs.map Event.bind) =
      (run w (bs.map Event.bind)).map (fun u => install u k x) := by
  induction bs generalizing w with
  | nil => rfl
  | cons b bs ih =>
    obtain ⟨ne,unused⟩ := fresh b (by simp)
    have h : compute b (install w k x) = compute b w := by
      simp only [compute, gather_other w _ _ _ unused]
      simp [install, Ne.symm ne]
    simp only [List.map_cons, run, h]
    cases compute b w with
    | none => rfl
    | some y =>
      simp only [install_comm w ne]
      exact ih (install w b.key y) (fun u mem => fresh u (List.mem_cons_of_mem _ mem))

/-- Prune a successful producer within one pure region if neither the
following assignments nor the observed roots use its output. The success
premise is essential for preserving failure of unobserved checks. -/
theorem prune (w : World K W α) (a : Let K W α) (bs : List (Let K W α))
    (roots : List K) {x} (success : compute a w = some x)
    (fresh : ∀ b ∈ bs, a.key ≠ b.key ∧ a.key ∉ b.needs) (dead : a.key ∉ roots) :
    (run w (.bind a :: bs.map Event.bind)).bind (fun z => gather z.entries roots) =
      (run w (bs.map Event.bind)).bind (fun z => gather z.entries roots) := by
  rw [run, success]
  change (run (install w a.key x) _).bind _ = _
  rw [unused_run w a.key x bs fresh]
  cases run w (bs.map Event.bind) with
  | none => rfl
  | some z => exact gather_other z _ _ _ dead

end Mettapedia.Logic.TierZero.QDag.Schedule
