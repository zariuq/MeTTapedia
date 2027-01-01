module

public import Mettapedia.GSLT.Parsing.ParserAttemptStream

/-!
# Resolving ties while reading parser attempts

A successful choice can retain syntax and the least precedence seen.
A tied error can merge diagnostics while keeping the first partial
tree. Neither operation has to commute, associate or be idempotent.
A later strictly better score discards the entire partial result.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Parsing.ParserAttemptSelection

open Mettapedia.Machines.ReadOnlyQuery

variable {P A K V I E : Type}

/-- What to do with the first winner, and with each later exact tie. -/
structure Reduction (P A : Type) where
  start : Attempt P → A
  tie : A → Attempt P → A

namespace Reduction

variable (r : Reduction P A)

def add (previous : Option A) (x : Attempt P) : Option A :=
  some (match previous with
    | none => r.start x
    | some a => r.tie a x)

/-- Score-based update. Here the accumulator contains only the best
score and the current value of the reduction. -/
def compete : Option (Score × A) → Attempt P → Option (Score × A)
  | none, x => some (score x, r.start x)
  | some (s, a), x =>
    match compareOfLessAndEq s (score x) with
    | .lt => some (score x, r.start x)
    | .eq => some (score x, r.tie a x)
    | .gt => some (s, a)

private def summary : List (Attempt P) → Option (Score × A)
  | [] => none
  | x :: xs =>
    some (score x, match summary xs with
      | none => r.start x
      | some (_, a) => r.tie a x)

private theorem summary_push (xs : List (Attempt P)) (x : Attempt P) :
    r.summary (push xs x) = r.compete (r.summary xs) x := by
  cases xs with
  | nil => rfl
  | cons y ys =>
    simp only [push, summary, compete]
    cases compareOfLessAndEq (score y) (score x) <;> rfl

private theorem summary_fold (xs best : List (Attempt P)) :
    r.summary (xs.foldl push best) = xs.foldl r.compete (r.summary best) := by
  induction xs generalizing best with
  | nil => rfl
  | cons x xs ih => rw [List.foldl_cons, List.foldl_cons, ih, summary_push]

private theorem summary_order (xs : List (Attempt P)) :
    (r.summary xs).map Prod.snd = xs.reverse.foldl r.add none := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, List.foldl_append, ← ih, summary]
    cases r.summary xs <;> rfl

/-- Resolving every tie on the fly gives the same answer as finding
all maxima by pairwise dominance and then interpreting them in order. -/
theorem compete_exact (xs : List (Attempt P)) :
    (xs.foldl r.compete none).map Prod.snd = (select xs).foldl r.add none := by
  have eq := r.summary_fold xs []
  rw [scan, summary] at eq
  rw [← eq, summary_order, List.reverse_reverse]

def offer : Except E (Option (Score × A)) → Trial E P → Except E (Option (Score × A))
  | .error e, _ => .error e
  | .ok _, .error e => .error e
  | .ok best, .ok x => .ok (r.compete best x)

def readout : Except E (Option (Score × A)) → Except E (Option A)
  | .error e => .error e
  | .ok best => .ok (best.map Prod.snd)

def interpret : Batch E P → Except E (Option A)
  | .error e => .error e
  | .ok xs => .ok (xs.foldl r.add none)

def query (trial : I → Program K V (Trial E P)) (items : List I) :
    Program K V (Except E (Option A)) :=
  map readout (foldQueries items (.ok none) fun best i => map (r.offer best) (trial i))

private def compress : Batch E P → Except E (Option (Score × A))
  | .error e => .error e
  | .ok xs => .ok (r.summary xs)

private theorem compress_advance (xs : Batch E P) (x : Trial E P) :
    r.compress (advance xs x) = r.offer (r.compress xs) x := by
  cases xs <;> cases x <;> simp only [compress, advance, offer, summary_push]

private theorem compress_finish (xs : Batch E P) :
    readout (r.compress xs) = r.interpret (reverseBatch xs) := by
  cases xs <;> simp only [readout, compress, reverseBatch, interpret, summary_order]

private theorem compress_run (store : K → V) (trial : I → Program K V (Trial E P))
    (items : List I) (best : Batch E P) :
    run store (foldQueries items (r.compress best) fun top i => map (r.offer top) (trial i)) =
    run store (map r.compress (foldQueries items best fun top i => map (advance top) (trial i))) := by
  induction items generalizing best with
  | nil => rfl
  | cons i is ih =>
    simp only [foldQueries, run_bind, run_map, ← compress_advance, ih]

/-- End-to-end equality of the answer and every read, including the
reads of losing and unavailable attempts. -/
theorem query_exact (store : K → V) (trial : I → Program K V (Trial E P)) (items : List I) :
    run store (r.query trial items) = run store (map r.interpret (reference trial items)) := by
  have eq := r.compress_run store trial items (.ok [])
  rw [compress, summary] at eq
  rw [query, run_map, eq, run_map, run_map, ← stream_exact, stream, run_map]
  simp only [compress_finish]

end Reduction

end Mettapedia.GSLT.Parsing.ParserAttemptSelection
