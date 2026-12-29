module

public import Mettapedia.Machines.RegisteredArity
public import Mathlib.Data.List.Dedup

/-!
# Document signatures and live equations

Reading a document records the arities of its definitions. A definition
can become executable later and can disappear again. The set of legal
input counts and the ordered family of executable equations serve different
purposes. A missing equation preserves the application on the operand values.
A failing equation can produce zero answers.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.SourceSignatures

open RegisteredArity

/-- Consult all registrations, then check whether the selected call has a
definition. An explicitly registered name can have no arities yet. -/
def reading (registered : Bool) (live source : List ℕ) (n : ℕ) : Kind :=
  match reference registered (live ++ source) n with
  | .call => if n ∈ live then .call else .data
  | k => k

/-- Summary obtained by visiting the stored widths one at a time. -/
def survey (n : ℕ) : List ℕ → Answer
  | [] => ⟨false, false, false, false⟩
  | a :: rest =>
      (Answer.mk true (decide (a = n)) (decide (n < a)) (decide (a < n))).or
        (survey n rest)

theorem survey_eq (n : ℕ) (xs : List ℕ) : survey n xs = answer false xs n := by
  induction xs with
  | nil => simp [survey, answer]
  | cons a xs ih =>
    have one : Answer.mk true (decide (a = n)) (decide (n < a)) (decide (a < n)) =
        answer false [a] n := by simp [answer, eq_comm]
    rw [survey, ih, one, answer_append]
    simp

/-- A signature index can retain each distinct count just once, in any
order. In particular it need not track the counts of live alternatives. -/
theorem index_eq {xs ys : List ℕ} (same : ∀ a, a ∈ xs ↔ a ∈ ys) (n : ℕ) :
    survey n xs = answer false ys n := by
  have emp : xs = [] ↔ ys = [] := by
    rw [List.eq_nil_iff_forall_not_mem, List.eq_nil_iff_forall_not_mem]
    simp only [same]
  rw [survey_eq]
  simp only [answer, same, ne_eq, emp]

/-- Stop at a live exact match. Only a miss needs the document index. -/
def select (executable : Answer) (document : Unit → Answer) : Kind :=
  if executable.exact then .call
  else
    let declared := document ()
    if declared.exact then .data else classify (executable.or declared)

theorem live_shortcut (live : Answer) (exact : live.exact = true)
    (source : Unit → Answer) : select live source = .call := by
  simp [select, exact]

theorem select_refines (r : Bool) (live source index : List ℕ) (n : ℕ)
    (represents : ∀ a, a ∈ index ↔ a ∈ source) :
    select (answer r live n) (fun _ => survey n index) = reading r live source n := by
  unfold select reading
  dsimp only
  rw [index_eq represents, classify_or, Bool.or_false]
  by_cases hl : n ∈ live
  · simp [answer, hl, reference, List.ne_nil_of_mem hl]
  by_cases hs : n ∈ source
  · simp [answer, hl, hs, reference, List.ne_nil_of_mem hs]
  simp [answer, hl, hs, reference]
  split_ifs <;> rfl

theorem dedup_refines (r : Bool) (live source : List ℕ) (n : ℕ) :
    select (answer r live n) (fun _ => survey n source.dedup) = reading r live source n :=
  select_refines r live source _ n (by simp)

/-- A document awaiting installation and a partially installed family both
retain their signatures. A disjoint replacement supplies its own interface. -/
def inForce (live source : List ℕ) : List ℕ :=
  if live = [] ∨ ∃ a ∈ live, a ∈ source then source else []

/-- Intersect by probing the executable index only until a width agrees. -/
def effective (live index : List ℕ) : List ℕ :=
  if index.any (fun n => live.isEmpty || live.contains n) then index else []

theorem effective_membership {live source index : List ℕ}
    (same : ∀ a, a ∈ index ↔ a ∈ source) (n : ℕ) :
    n ∈ effective live index ↔ n ∈ inForce live source := by
  by_cases empty : live = []
  · subst live
    by_cases inside : n ∈ index
    · have h : index.any (fun _ => true) = true := List.any_eq_true.mpr ⟨n, inside, rfl⟩
      simp [effective, inForce, h, same]
    · have outside := mt (same n).mpr inside
      unfold effective inForce
      split_ifs <;> simp [inside, outside]
  simp [inForce, effective, empty, same, and_comm]

theorem current_dispatch (r : Bool) (live source index : List ℕ) (n : ℕ)
    (same : ∀ a, a ∈ index ↔ a ∈ source) :
    select (answer r live n) (fun _ => survey n (effective live index)) =
      reading r live (inForce live source) n :=
  select_refines _ _ _ _ _ (effective_membership same)

theorem replacement :
    reading false [2] (inForce [2] [1, 3]) 1 = .partialApp ∧
    reading false [2] (inForce [2] [1, 3]) 3 = .overapplied ∧
    reading false [2] [1, 3] 1 = .data := by decide

theorem remaining_overload :
    reading false [1, 2] (inForce [1, 2] [1, 3]) 3 = .data := by decide

variable {α β : Type*}

/-- For each operand tuple in order, either run the selected call or give
back its data. Partial applications and errors use their own continuations. -/
def observe (k : Kind) (run : α → List β) (data : α → β)
    (other : Kind → α → List β) (operands : List α) : List β :=
  operands.flatMap fun args =>
    match k with
    | .call => run args
    | .data => [data args]
    | k => other k args

theorem waiting (r : Bool) (live source : List ℕ) (n : ℕ)
    (missing : n ∉ live) (declared : n ∈ source)
    (run : α → List β) (data : α → β) (other : Kind → α → List β) (args : List α) :
    observe (select (answer r live n) (fun _ => survey n source.dedup))
      run data other args = args.map data := by
  rw [dedup_refines]
  have width : reading r live source n = .data := by
    simp [reading, reference, missing, declared, List.ne_nil_of_mem declared]
  rw [width]
  induction args <;> simp_all [observe]

theorem installed (r : Bool) (live : List ℕ) (n : ℕ)
    (present : n ∈ live) (index : Unit → Answer)
    (run : α → List β) (data : α → β) (other : Kind → α → List β) (args : List α) :
    observe (select (answer r live n) index) run data other args = args.flatMap run := by
  rw [live_shortcut _ (by simp [answer, present])]
  rfl

theorem live_only_misclassifies :
    reference false [1] 2 = .overapplied ∧ reading false [1] [1, 2] 2 = .data := by
  decide

theorem gap_is_partial : reading false [1] [1, 3] 2 = .partialApp := by decide

theorem failed_call_is_not_data :
    observe (reading false [1, 2] [2, 2] 2) (fun _ => []) id (fun _ _ => []) [7, 7] = [] ∧
    observe (reading false [1] [2, 2] 2) (fun _ => []) id (fun _ _ => []) [7, 7] = [7, 7] := by
  decide

end Mettapedia.Machines.SourceSignatures
