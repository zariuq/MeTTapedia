module

public import Mettapedia.GSLT.Dynamics.OrderedCandidateRead
public import Mathlib.Algebra.BigOperators.Group.List.Lemmas

/-!
# Grouped occurrence selection with a shared input

Each source position belongs to at most one private group. Shared rows
can be read by several groups. A worker merges its private positions with
the common positions in source order. The test for relevant shared facts
can run on that stream. Its work depends on the number of shared facts,
not on the number of other groups' private inputs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Cursor.GroupedInputs

open Mettapedia.GSLT.Dynamics.OrderedCandidateRead

inductive Role (G : Type)
  | own (group : G)
  | common
  | outside
  deriving DecidableEq

variable {G : Type} [DecidableEq G] {role : Nat → Role G}

/-- A reverse pass links each position to the following position of
its class. The outside class remains with the original input. -/
def build (role : Nat → Role G) : List Nat → Role G → List Nat
  | [], _ => []
  | i :: rest, q =>
    let tail := build role rest q
    if role i = q ∧ q ≠ .outside then i :: tail else tail

theorem build_exact (role : Nat → Role G) (input : List Nat) (q : Role G)
    (visible : q ≠ .outside) :
    build role input q = input.filter (fun i => decide (role i = q)) := by
  induction input with
  | nil => rfl
  | cons i rest ih => by_cases h : role i = q <;> simp [build,visible,h,ih]

/-- The forward grouping used by the ordered GSLT reader retrieves
exactly the same occurrences, including repeated payloads. -/
theorem forward_agrees {A : Type} (value : Nat → A) (role : Nat → Role G)
    (input : List Nat) (q : Role G) (visible : q ≠ .outside) :
    Bucket.get q (Bucket.finish (Bucket.collect role value input [])) =
      (build role input q).map value := by
  rw [Bucket.collect_exact, build_exact role input q visible]
  rfl

def read (index : Role G → List Nat) (g : G) :=
  (index (.own g)).merge (index .common) (· < ·)

def visible (role : Nat → Role G) (g : G) (i : Nat) :=
  decide (role i = .own g ∨ role i = .common)

private theorem follows {input : List Nat} {n : Nat}
    (ordered : ∀ i ∈ input, n < i) (q : Role G) (active : q ≠ .outside)
    (role : Nat → Role G) : ∀ i ∈ build role input q, n < i := by
  rw [build_exact _ _ _ active]
  exact fun i h => ordered i (List.mem_filter.mp h).1

private theorem left {i : Nat} {common : List Nat} (xs : List Nat)
    (earlier : ∀ j ∈ common, i < j) :
    (i::xs).merge common (· < ·) = i :: xs.merge common (· < ·) := by
  cases common with
  | nil => simp
  | cons j ys => simp [earlier j List.mem_cons_self]

private theorem right {i : Nat} {own : List Nat} (ys : List Nat)
    (earlier : ∀ j ∈ own, i < j) :
    own.merge (i::ys) (· < ·) = i :: own.merge ys (· < ·) := by
  cases own with
  | nil => simp
  | cons j xs => simp [Nat.not_lt.mpr (earlier j List.mem_cons_self).le]

/-- Interleaving by position is essential. Appending the reads to a
group would change the first available witness. -/
theorem read_exact (role : Nat → Role G) (g : G) {input : List Nat}
    (ordered : input.Pairwise (· < ·)) :
    read (build role input) g = input.filter (visible role g) := by
  induction input with
  | nil => simp [read,build]
  | cons i rest ih =>
    obtain ⟨less,sorted⟩ := List.pairwise_cons.mp ordered
    have old := ih sorted
    unfold read at old ⊢
    rw [List.filter_cons, ← old]
    cases e : role i with
    | outside => simp [build,visible,e]
    | own h =>
      by_cases this : h = g
      · subst h
        simpa [build,visible,e] using
          left (build role rest (.own g)) (follows less .common (by simp) role)
      · simp [build,visible,e,this]
    | common =>
      simpa [build,visible,e] using
        right (build role rest .common) (follows less (.own g) (by simp) role)

/-- Filtering and reading a group gives the exact answer stream of a
complete visit. A row can emit zero, one or several values. -/
theorem answers {A : Type} (role : Nat → Role G) (g : G)
    (consult : Nat → Bool) (emit : Nat → List A) {input : List Nat}
    (ordered : input.Pairwise (· < ·)) :
    ((read (build role input) g).filter (fun i => role i != .common || consult i)).flatMap emit =
    (input.filter (fun i => decide (role i = .own g) ||
      (decide (role i = .common) && consult i))).flatMap emit := by
  rw [read_exact role g ordered,List.filter_filter]
  congr 1
  apply List.filter_congr
  intro i _
  cases h : role i <;> simp [visible,h]


/-- The accounting is for occurrences delivered to worker input tests.
Repeated worker requests pay again, and the common part is repeated in
each of them. -/
def visits (index : Role G → List Nat) (jobs : List G) :=
  (jobs.map (fun g => (read index g).length)).sum

def copies (jobs : List G) : Role G → Nat
  | .outside => 0
  | .common => jobs.length
  | .own g => jobs.count g

private theorem charged (g : G) (jobs : List G) (r : Role G) :
    copies (g :: jobs) r =
      ((if r = .own g then 1 else 0) + (if r = .common then 1 else 0)) + copies jobs r := by
  cases r with
  | outside => simp [copies]
  | common => simp [copies,Nat.add_comm]
  | own h =>
    by_cases same : h = g
    · subst h
      simp [copies,Nat.add_comm]
    · simp [copies,same,Ne.symm same]

private theorem sum_test (role : Nat → Role G) (q : Role G) (rows : List Nat) :
    (rows.map (fun i => if role i = q then 1 else 0)).sum =
      (rows.filter (fun i => decide (role i = q))).length := by
  induction rows with
  | nil => rfl
  | cons i l ih => by_cases same : role i = q <;> simp [same,ih,Nat.add_comm]

theorem visits_exact (role : Nat → Role G) (jobs : List G) (input : List Nat) :
    visits (build role input) jobs = (input.map fun i => copies jobs (role i)).sum := by
  induction jobs with
  | nil =>
    have zero : ∀ r : Role G, copies [] r = 0 := by intro r; cases r <;> rfl
    simp [visits,zero]
  | cons g jobs ih =>
    change (read (build role input) g).length + visits (build role input) jobs = _
    rw [ih,read,List.length_merge,build_exact _ _ _ (by simp),build_exact _ _ _ (by simp)]
    simp_rw [charged g jobs]
    rw [List.sum_map_add,List.sum_map_add,sum_test,sum_test]

theorem private_once {jobs : List G} (distinct : jobs.Nodup) {g : G} (run : g ∈ jobs) :
    copies jobs (.own g) = 1 :=
  List.count_eq_one_of_mem distinct run

namespace Controls

def topic : Nat → Role Bool
  | 0 | 3 => .own true
  | 2 => .common
  | 4 => .own false
  | _ => .outside

theorem two_workers :
    read (build topic (List.range 5)) true = [0,2,3] ∧
    read (build topic (List.range 5)) false = [2,4] ∧
    visits (build topic (List.range 5)) [true,false] = 5 := by
  rw [visits_exact,read_exact _ _ List.pairwise_lt_range,read_exact _ _ List.pairwise_lt_range]
  decide

/-- Concatenation would place the common input after the second
private occurrence. Trimming equal payloads would lose an occurrence. -/
theorem wrong_first :
    let view := build topic (List.range 5)
    let payload := fun i : Nat => if i = 2 then 7 else 5
    (read view true).map payload = [5,7,5] ∧
    (view (.own true) ++ view .common).map payload = [5,5,7] := by
  dsimp only
  rw [read_exact _ _ List.pairwise_lt_range]
  decide

end Controls

end Mettapedia.Machines.Cursor.GroupedInputs
