module

public import Mettapedia.GSLT.Parsing.ParserAttemptFold

/-!
# Parser trials as adaptive observations

All competitors read the same initial input, but may make different
adaptive reads. A parser error has a score. An unavailable operation
does not. No completed shorter parse can settle a contest with such an
operation. The first reason is retained even across bucket boundaries.

The reference gathers every trial before making a decision. Streaming
retains only the winning occurrences or the first outstanding reason.
The entire ordered read sequence agrees, including observations after
the first unavailable operation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ParserAttemptSelection

open Mettapedia.Machines.ReadOnlyQuery

variable {K V I E P : Type}

abbrev Trial (E P : Type) := Except E (Attempt P)
abbrev Batch (E P : Type) := Except E (List (Attempt P))

def collect : List (Trial E P) → Batch E P
  | [] => .ok []
  | .error e :: _ => .error e
  | .ok x :: rest =>
    match collect rest with
    | .error e => .error e
    | .ok xs => .ok (x :: xs)

def choose : Batch E P → Batch E P
  | .error e => .error e
  | .ok xs => .ok (select xs)

def gather (trial : I → Program K V (Trial E P)) : List I → Program K V (List (Trial E P))
  | [] => .pure []
  | i :: is => bind (trial i) fun x => map (x :: ·) (gather trial is)

def reference (trial : I → Program K V (Trial E P)) (items : List I) :
    Program K V (Batch E P) :=
  map (choose ∘ collect) (gather trial items)

def advance : Batch E P → Trial E P → Batch E P
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok best, .ok x => .ok (push best x)

def reverseBatch : Batch E P → Batch E P
  | .error e => .error e
  | .ok xs => .ok xs.reverse

def stream (trial : I → Program K V (Trial E P)) (items : List I) :
    Program K V (Batch E P) :=
  map reverseBatch (foldQueries items (.ok []) fun best i => map (advance best) (trial i))

private def appendBatch : Batch E P → Batch E P → Batch E P
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok xs, .ok ys => .ok (xs ++ ys)

private theorem push_reverse (xs : List (Attempt P)) (x : Attempt P) :
    push (select xs).reverse x = (select (xs ++ [x])).reverse := by
  rw [← scan, ← scan, List.foldl_append]
  rfl

private theorem accumulating (first : Batch E P) (rest : List (Trial E P)) :
    rest.foldl advance (reverseBatch (choose first)) =
      reverseBatch (choose (appendBatch first (collect rest))) := by
  induction rest generalizing first with
  | nil => cases first <;> simp [appendBatch, collect, choose, reverseBatch]
  | cons x xs ih =>
    rw [List.foldl_cons]
    have step : advance (reverseBatch (choose first)) x =
        reverseBatch (choose (appendBatch first (collect [x]))) := by
      cases first <;> cases x <;> simp [reverseBatch, choose, advance, appendBatch, collect,
        push_reverse]
    rw [step, ih]
    cases first <;> cases x <;> simp [appendBatch, collect]
    cases collect xs <;> simp

theorem stream_fold (results : List (Trial E P)) :
    reverseBatch (results.foldl advance (.ok [])) = choose (collect results) := by
  have eq := accumulating (.ok []) results
  change results.foldl advance (.ok []) = _ at eq
  rw [eq]
  cases collect results <;> simp [appendBatch, choose, reverseBatch]

private theorem fold_observations (store : K → V) (trial : I → Program K V (Trial E P))
    (items : List I) (best : Batch E P) :
    run store (foldQueries items best fun top i => map (advance top) (trial i)) =
      let obs := run store (gather trial items)
      ⟨obs.answer.foldl advance best, obs.reads⟩ := by
  induction items generalizing best with
  | nil => rfl
  | cons i is ih =>
    simp only [foldQueries, gather, run_bind, run_map, ih, List.foldl_cons]

theorem stream_exact (store : K → V) (trial : I → Program K V (Trial E P)) (items : List I) :
    run store (stream trial items) = run store (reference trial items) := by
  simp only [stream, reference, run_map, fold_observations, stream_fold, Function.comp_apply]

theorem gather_answer (store : K → V) (trial : I → Program K V (Trial E P)) (items : List I) :
    (run store (gather trial items)).answer = items.map fun i => (run store (trial i)).answer := by
  induction items with
  | nil => rfl
  | cons i is ih => simp only [gather, run_bind, run_map, ih, List.map_cons]

theorem stream_reads (store : K → V) (trial : I → Program K V (Trial E P)) (items : List I) :
    (run store (stream trial items)).reads =
      items.flatMap fun i => (run store (trial i)).reads := by
  rw [stream_exact, reference, run_map]
  dsimp only
  induction items with
  | nil => rfl
  | cons i is ih => simp only [gather, run_bind, run_map, ih, List.flatMap_cons]

theorem stream_answer (store : K → V) (trial : I → Program K V (Trial E P)) (items : List I) :
    (run store (stream trial items)).answer =
      choose (collect (items.map fun i => (run store (trial i)).answer)) := by
  rw [stream_exact, reference, run_map, Function.comp_apply, gather_answer]

theorem collect_available (xs : List (Attempt P)) :
    collect (xs.map (Except.ok (ε := E))) = .ok xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [collect, ih]

theorem first_unavailable (xs : List (Attempt P)) (e : E) (ys : List (Trial E P)) :
    choose (collect (xs.map Except.ok ++ .error e :: ys)) = .error e := by
  have early : collect (xs.map Except.ok ++ .error e :: ys) = .error e := by
    induction xs with
    | nil => rfl
    | cons x xs ih => simp [collect, ih]
  rw [early]
  rfl

end Mettapedia.GSLT.Parsing.ParserAttemptSelection
