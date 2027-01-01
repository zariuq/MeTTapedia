module

public import Mettapedia.GSLT.Compilation.BottomUp.ResidualRows
public import Mettapedia.GSLT.Compilation.BottomUp.ApplicationQuestions

/-!
# Closing an unfolded program

This combines the shape test on earlier calls, the work queue,
allocation of private function numbers, filtering the rules and
replacing the remaining calls. Exact equality of keys decides
sharing. An embedding on a path justifies stopping compilation, even
when the source would have terminated.

The success conclusion is conditional only on the local coverage of
each proposed form and the freshness of the reserved namespace. A
refusal exhibits the earlier request on a path to the later one.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp

open AnswerSearch

universe u v w z b
variable {K : Type u}

namespace Discovery.Paths

/-- A request is accompanied by its actual ancestry, in reverse order. -/
def Linked (calls : K → List K) (roots : List K) (key : K) : List K → Prop
  | [] => key ∈ roots
  | parent :: above => key ∈ calls parent ∧ Linked calls roots parent above

def Pending (calls : K → List K) (roots seen : List K) (todo : List (Request K)) :=
  ∀ x ∈ todo, Linked calls roots x.key x.above ∧ ∀ a ∈ x.above, a ∈ seen

theorem Walk.explanation {stop : K → K → Prop} {calls : K → List K}
    {roots seen : List K} {todo : List (Request K)} {old new : K} {n : ℕ}
    (walk : Walk stop calls seen todo (.refused old new) n)
    (pending : Pending calls roots seen todo) :
    old ≠ new ∧ stop old new ∧ ∃ path, old ∈ path ∧ Linked calls roots new path := by
  generalize eq : Outcome.refused old new = r at walk
  induction walk with
  | done => cases eq
  | hit _ _ ih => exact ih (fun _ h => pending _ (List.mem_cons_of_mem _ h)) eq
  | @reject x a seen todo fresh earlier holds =>
    cases eq
    obtain ⟨chain, recorded⟩ := pending x List.mem_cons_self
    exact ⟨fun same => fresh (same ▸ recorded _ earlier), holds, _, earlier, chain⟩
  | @expand x seen todo _ _ _ _ _ ih =>
    refine ih ?_ eq
    intro y member
    rcases List.mem_append.mp member with before | child
    · obtain ⟨path, old⟩ := pending _ (List.mem_cons_of_mem _ before)
      exact ⟨path, fun a ha => List.mem_cons_of_mem _ (old a ha)⟩
    obtain ⟨k, arrived, rfl⟩ := List.mem_map.mp child
    obtain ⟨path, kept⟩ := pending _ List.mem_cons_self
    refine ⟨⟨arrived, path⟩, ?_⟩
    intro a ha
    exact List.mem_cons.mpr ((List.mem_cons.mp ha).imp_right (kept _))

theorem seeded (calls : K → List K) (roots : List K) :
    Pending calls roots [] (initial roots) := by
  intro x member
  obtain ⟨y, inRoots, rfl⟩ := List.mem_map.mp member
  exact ⟨inRoots, by simp⟩

end Discovery.Paths

namespace Residual

open Discovery Discovery.Paths Dispatch Variadic

variable [DecidableEq K]

/-- Number once at installation. The same key gets the same name at
every call site and the entire reserved interval fits the table. -/
def allocate (base : ℕ) (table : List K) (key : K) := base + table.idxOf key

theorem location (base : ℕ) (table : List K) {key : K} (mem : key ∈ table) :
    base ≤ allocate base table key ∧ allocate base table key < base + table.length ∧
      table[allocate base table key - base]? = some key := by
  have within := List.idxOf_lt_length_iff.mpr mem
  rw [allocate, Nat.add_sub_cancel_left, List.getElem?_eq_getElem within, List.getElem_idxOf]
  exact ⟨Nat.le_add_right _ _, Nat.add_lt_add_left within _, rfl⟩

theorem private_names (base : ℕ) (table : List K) :
    Set.InjOn (allocate base table) {x | x ∈ table} := by
  intro i hi j hj same
  have left := (location base table hi).2.2
  rw [same, (location base table hj).2.2] at left
  exact (Option.some.inj left).symm

variable {Q V : Type u} {J : Type v} {L : Type w} {A : Type z}

/-- No global bound on expansion depth is an input. Given an expansion
for each form, the guard terminates discovery. A successful compilation
preserves the full search at every exported or internally reached call. -/
theorem close [Finite J] [Finite L]
    (head : K → J) (args : K → List (Form L)) (width : ℕ)
    (bounded : ∀ k, (args k).length ≤ width)
    (s : Split Q K A) (rows : List (Row K Q V)) (passes : List (Q → Q → Bool))
    (base : ℕ) (host : ℕ × A → Option (Code (ℕ × A) V))
    (reserved : ∀ i ≥ base, ∀ a, host (i,a) = none)
    (calls : K → List K) (roots : List K)
    (index : ∀ q, Reachable calls roots (s.key q) → Row.Covers s.key rows q)
    (next : ∀ q, Reachable calls roots (s.key q) →
      (family s rows passes (s.key q) (s.hold q)).Within fun t => s.key t ∈ calls (s.key q)) :
    ∃ r n, Walk (Application.Earlier head args) calls [] (initial roots) r n ∧
      match r with
      | .refused a x => a ≠ x ∧ Application.Earlier head args a x ∧
          ∃ path, a ∈ path ∧ Linked calls roots x path
      | .made table =>
          table.Nodup ∧ (∀ k, k ∈ table ↔ Reachable calls roots k) ∧
          n = roots.length + edges calls table ∧
          ∀ q, Reachable calls roots (s.key q) → ∀ o,
            (install s (allocate base table) table (family s rows passes) host).runs o
              (s.call (allocate base table) q) =
            Reported ((Row.raw rows).definition.step o) q := by
  obtain ⟨_, r, n, run, done⟩ := Application.finite head args width bounded calls roots
  refine ⟨r, n, run, ?_⟩
  cases r with
  | refused => exact run.explanation (seeded calls roots)
  | made table =>
    obtain ⟨unique, exactKeys, count⟩ := done table rfl
    have ready : Ready s rows passes (allocate base table) table host calls :=
      ⟨private_names base table,
        fun q h => reserved _ (location base table h).1 _,
        fun q h => index q ((exactKeys _).mp h),
        fun q h => next q ((exactKeys _).mp h)⟩
    exact ⟨unique, exactKeys, count, fun _ h o => ready.reports run.share o h⟩

end Residual
end Mettapedia.GSLT.Compilation.BottomUp
