module

public import Mettapedia.Machines.PreparedProjection

/-!
# What partial observations can decide about matching

A deferred occurrence can contribute any finite sequence of refinements.
This is the information available to a reader that has neither compared
it nor learned a cardinality bound about it. At each position a completed
probe contributes exactly its own occurrences. Repeated equal values
remain separate. No independence of arguments within a row is used.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

variable {Row A B : Type}

/-- All completions consistent with the observations, in source order. -/
inductive Extends : List (Fit A) → List A → Prop
  | endList : Extends [] []
  | next {h hs xs ys} : Represents h xs → Extends hs ys → Extends (h :: hs) (xs ++ ys)

def known : List (Fit A) → List A
  | [] => []
  | .hit a :: ps => a :: known ps
  | _ :: ps => known ps

def settled : List (Fit A) → Bool
  | [] => true
  | .defer :: _ => false
  | _ :: ps => settled ps

variable {ps : List (Fit A)} {xs : List A}

theorem observations {rows : List Row} {probe : Row → Fit A} {hits : Row → List A}
    (accurate : ∀ i ∈ rows, Represents (probe i) (hits i)) :
    Extends (rows.map probe) (rows.flatMap hits) := by
  induction rows with
  | nil => exact .endList
  | cons i rows rest =>
    obtain ⟨here, later⟩ := List.forall_mem_cons.mp accurate
    exact .next here (rest later)

theorem minimum (ps : List (Fit A)) : Extends ps (known ps) := by
  induction ps with
  | nil => exact .endList
  | cons p ps rest =>
    cases p with
    | miss => exact .next .miss rest
    | hit x => exact .next (.hit x) rest
    | defer => exact .next (.defer []) rest

theorem Extends.length (h : Extends ps xs) : (known ps).length ≤ xs.length := by
  induction h with
  | endList => exact le_rfl
  | next head _ tail =>
    cases head <;> simp only [known, List.length_append, List.length_nil, List.length_cons] <;> omega

theorem Extends.fixed (h : Extends ps xs) (closed : settled ps = true) : xs = known ps := by
  induction h with
  | endList => rfl
  | next head _ tail =>
    cases head with
    | miss => exact tail closed
    | hit a => exact congrArg (a :: ·) (tail closed)
    | defer => contradiction

/-- A single deferred occurrence can account for any additional number
of refinements above the known minimum. -/
theorem fill (x : A) (n : ℕ) (openRow : settled ps = false) :
    ∃ ys, Extends ps ys ∧ ys.length = (known ps).length + n := by
  induction ps with
  | nil => contradiction
  | cons p ps rest =>
    cases p with
    | miss =>
      obtain ⟨ys, done, count⟩ := rest openRow
      exact ⟨ys, .next .miss done, count⟩
    | hit y =>
      obtain ⟨ys, done, count⟩ := rest openRow
      exact ⟨y :: ys, .next (.hit y) done, by simp only [known, List.length_cons]; omega⟩
    | defer =>
      exact ⟨_, .next (.defer (List.replicate n x)) (minimum ps), by simp [known, Nat.add_comm]⟩

/-- An observation is forced if it has this value on every completion.
A successful probe has to justify precisely what the client will use. -/
def Forced (ps : List (Fit A)) (see : List A → B) (b : B) : Prop :=
  ∀ xs, Extends ps xs → see xs = b

theorem Forced.value {see : List A → B} {b : B} (h : Forced ps see b) :
    see (known ps) = b := h _ (minimum ps)

theorem Forced.unique {see : List A → B} {b c : B} (h : Forced ps see b) (g : Forced ps see c) :
    b = c := h.value.symm.trans g.value

theorem Forced.after {see : List A → B} {b : B} {head : Fit A}
    (h : Forced (head :: ps) see b) (row : Represents head xs) :
    Forced ps (fun ys => see (xs ++ ys)) b :=
  fun _ rest => h _ (.next row rest)

end Mettapedia.Machines.PreparedQuery
