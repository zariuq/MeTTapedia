module

public import Mettapedia.Machines.ReadOnlyQuerySupport

/-!
# Borrowing the fields of a linear pattern

After the constructor tests, matching gives equations between local slots
and fields of the input. A field value can itself be an open term, with
identities shared by several fields. No part of it needs copying.

If each slot occurs once and is fresh, the equation solver has exactly the
same result as direct projection. In the direct representation no external
binding is written. Every distinct field that supplies a live slot must be
read if a continuation can inspect the complete assignment. This bound
counts field probes after the constructors have been checked.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PatternFields

open ReadOnlyQuery

variable {S K V A : Type} [DecidableEq S]

/-- Supply a value to an empty slot. An occupied slot imposes a test. -/
def solve [DecidableEq V] (row : K → V) :
    List (S × K) → (S → Option V) → Option (S → Option V)
  | [], w => some w
  | (x,i) :: rest, w =>
    match w x with
    | none => solve row rest (Function.update w x (some (row i)))
    | some v => if v = row i then solve row rest w else none

/-- A reader of the local context goes straight to its input field. -/
def project (row : K → V) (w : S → Option V) : List (S × K) → S → Option V
  | [], x => w x
  | (y,i) :: rest, x => if x = y then some (row i) else project row w rest x

variable {p : List (S × K)} {w : S → Option V}

theorem outside (p : List (S × K)) (row : K → V) (w : S → Option V)
    (x : S) (absent : x ∉ p.map Prod.fst) : project row w p x = w x := by
  induction p with
  | nil => rfl
  | cons hi rest ih =>
    rcases hi with ⟨y,i⟩
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [project, ite_eq_right absent.1, ih absent.2]

theorem reads (row : K → V) (w : S → Option V) (linear : (p.map Prod.fst).Nodup)
    {x : S} {k : K} (mem : (x,k) ∈ p) : project row w p x = some (row k) := by
  induction p with
  | nil => simp at mem
  | cons hi rest ih =>
    rcases hi with ⟨y,i⟩
    simp only [List.map_cons, List.nodup_cons] at linear
    rcases List.mem_cons.mp mem with eq | tail
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
      simp [project]
    · have diff : x ≠ y := by
        intro h
        exact linear.1 (List.mem_map.mpr ⟨(x,k),tail,h⟩)
      rw [project, ite_eq_right diff, ih linear.2 tail]

theorem commute (row : K → V) (w : S → Option V) (x : S) (i : K)
    (absent : x ∉ p.map Prod.fst) :
    project row (Function.update w x (some (row i))) p = project row w ((x,i)::p) := by
  funext y
  by_cases eq : y = x
  · subst y
    rw [outside _ _ _ _ absent, Function.update_self, project, ite_eq_left rfl]
  · rw [project, ite_eq_right eq]
    clear absent
    induction p with
    | nil => exact Function.update_of_ne eq _ _
    | cons h t ih =>
      rcases h with ⟨z,k⟩
      simp only [project, ih]

theorem solve_linear [DecidableEq V] (row : K → V) (linear : (p.map Prod.fst).Nodup)
    (fresh : ∀ x ∈ p.map Prod.fst, w x = none) :
    solve row p w = some (project row w p) := by
  induction p generalizing w with
  | nil => rfl
  | cons hi rest ih =>
    rcases hi with ⟨x,i⟩
    simp only [List.map_cons, List.nodup_cons] at linear
    have later (y : S) (hy : y ∈ rest.map Prod.fst) :
        Function.update w x (some (row i)) y = none := by
      have diff : y ≠ x := fun e => linear.1 (e ▸ hy)
      rw [Function.update_of_ne diff, fresh y (List.mem_cons_of_mem _ hy)]
    rw [solve, fresh x (by simp)]
    exact (ih linear.2 later).trans (congrArg some (commute row w x i linear.1))

/-- The continuation can observe aliases and return any ordered sequence of
answers. Failure of an alternative still sees the initial context. -/
theorem continue_linear [DecidableEq V] (row : K → V) (linear : (p.map Prod.fst).Nodup)
    (fresh : ∀ x ∈ p.map Prod.fst, w x = none)
    (use retry : (S → Option V) → List A) :
    ((solve row p w).toList.flatMap use ++ retry w) =
      use (project row w p) ++ retry w := by
  simp [solve_linear row linear fresh]

theorem extensional {a b : K → V} (same : ∀ i ∈ p.map Prod.snd, a i = b i) :
    project a w p = project b w p := by
  induction p with
  | nil => rfl
  | cons hi rest ih =>
    rcases hi with ⟨x,i⟩
    have tail := ih fun j h => same j (List.mem_cons_of_mem _ h)
    funext y
    simp only [project, same i (by simp), tail]

theorem support (w : S → Option V) (linear : (p.map Prod.fst).Nodup) :
    ExactSupport (fun row => project row w p) (p.map Prod.snd) := by
  intro a b
  refine ⟨fun eq i hi => ?_, fun h => extensional h⟩
  obtain ⟨⟨x,j⟩, mem, rfl⟩ := List.mem_map.mp hi
  exact Option.some.inj ((reads a w linear mem).symm.trans
    ((congrFun eq x).trans (reads b w linear mem)))

theorem attains [DecidableEq K] [DecidableEq V] (w : S → Option V)
    (linear : (p.map Prod.fst).Nodup) (fresh : ∀ x ∈ p.map Prod.fst, w x = none)
    (row initial : K → V) :
    let q := ExactSupport.query (fun cells => project cells w p) (p.map Prod.snd) initial
    solve row p w = some (run row q).answer ∧
      (run row q).reads.length = (p.map Prod.snd).dedup.length := by
  dsimp only
  rw [solve_linear row linear fresh, (support w linear).correct]
  simp [ExactSupport.query, gather_reads, samples]

theorem necessary [DecidableEq K] [Nontrivial V] (w : S → Option V)
    (linear : (p.map Prod.fst).Nodup) (q : Program K V (S → Option V))
    (right : ∀ row, (run row q).answer = project row w p) (row : K → V) :
    (p.map Prod.snd).dedup.length ≤ (run row q).reads.length := by
  have bound := (support w linear).optimal q right row row
  simpa [ExactSupport.query, gather_reads, samples] using bound

theorem alias_kept :
    let w := fun _ : Nat => (none : Option Nat)
    let fields := [(0,2),(1,2)]
    solve id fields w = some (project id w fields) ∧
      project id w fields 0 = project id w fields 1 := by
  exact ⟨solve_linear _ (by decide) (by simp), by decide⟩

theorem repeated_slot :
    solve (V := Nat) id [(0,1),(0,2)] (fun _ : Nat => none) = none := by
  decide

theorem earlier_value :
    solve (V := Nat) id [(0,1)] (fun _ : Nat => some 2) = none := by
  decide

end Mettapedia.Machines.PatternFields
