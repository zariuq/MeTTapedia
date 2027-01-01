module

public import Mathlib.Data.Finset.Basic

/-!
# Numbered references in a stream of source lines

One number can be split across arbitrarily many input chunks. Retain
only its bounded prefix value and an overflow state, since a reference
to an earlier row must be less than the current line number. An empty
run is distinct from a written zero. Delimiters in this model include
the final end-of-file separator.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.DecimalMentions

abbrev Digit := Fin 10

inductive Symbol where
  | digit (d : Digit)
  | boundary (newline : Bool)

/-- One maximal digit run and its delimiter. Consecutive delimiters
give empty runs. A line break is a delimiter in its own right. -/
structure Run where
  digits : List Digit
  newline : Bool

def Run.symbols (r : Run) :=
  r.digits.map Symbol.digit ++ [.boundary r.newline]

def Run.lineAfter (r : Run) (line : Nat) := if r.newline then line + 1 else line

def Run.number (r : Run) := r.digits.foldl (fun n d => 10*n + d.val) 0

def Run.names (r : Run) (line i : Nat) :=
  r.digits ≠ [] ∧ r.number = i ∧ i < line

def mentions (i cut : Nat) : Nat → List Run → Prop
  | _, [] => False
  | line, r :: rs => (cut < line ∧ r.names line i) ∨ mentions i cut (r.lineAfter line) rs

/-- B + 1 denotes the overflow state. In the successful branch,
multiplication and addition both fit in the original word. -/
def push (B n : Nat) (d : Digit) :=
  if n ≤ (B - d.val) / 10 then 10*n + d.val else B+1

theorem push_exact {B : Nat} (wide : 9 ≤ B) (n : Nat) (d : Digit) :
    push B (min n (B+1)) d = min (10*n + d.val) (B+1) := by
  have := d.isLt
  unfold push
  split <;> omega

theorem push_fits {B n : Nat} (wide : 9 ≤ B) {d : Digit}
    (ok : n ≤ (B - d.val) / 10) :
    10*n ≤ B ∧ 10*n + d.val ≤ B := by
  have := d.isLt
  omega

structure Cursor where
  line : Nat
  prefixValue : Nat
  occupied : Bool
  last : Nat → Nat

def start (line : Nat) (last : Nat → Nat) : Cursor := ⟨line,0,false,last⟩

def step (B : Nat) (s : Cursor) : Symbol → Cursor
  | .digit d => {s with prefixValue := push B s.prefixValue d, occupied := true}
  | .boundary newline =>
    let new := if s.occupied && s.prefixValue < s.line then
        Function.update s.last s.prefixValue s.line
      else s.last
    start (if newline then s.line+1 else s.line) new

def feed (B : Nat) (s : Cursor) (chunk : List Symbol) :=
  chunk.foldl (step B) s

theorem chunks (B : Nat) (s : Cursor) (parts : List (List Symbol)) :
    parts.foldl (feed B) s = feed B s parts.flatten := by
  induction parts generalizing s with
  | nil => rfl
  | cons a rest ih =>
    rw [List.foldl_cons,ih,List.flatten_cons]
    simp only [feed,List.foldl_append]

theorem digits {B : Nat} (wide : 9 ≤ B) (ds : List Digit) (line n : Nat)
    (used : Bool) (last : Nat → Nat) :
    feed B ⟨line,min n (B+1),used,last⟩ (ds.map Symbol.digit) =
      ⟨line,min (ds.foldl (fun a d => 10*a + d.val) n) (B+1),
        if ds = [] then used else true,last⟩ := by
  induction ds generalizing n used with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons,feed,List.foldl_cons,step,push_exact wide,
      List.cons_ne_nil,↓reduceIte]
    simpa only [feed,ite_self] using ih (10*n+d.val) true

def put (line : Nat) (last : Nat → Nat) (r : Run) :=
  if r.digits.isEmpty || line ≤ r.number then last
  else Function.update last r.number line

theorem commit {B : Nat} (wide : 9 ≤ B) {line : Nat} (fits : line ≤ B)
    (last : Nat → Nat) (r : Run) :
    feed B (start line last) r.symbols =
      start (r.lineAfter line) (put line last r) := by
  have data := digits wide r.digits line 0 false last
  rw [Nat.min_eq_left (Nat.zero_le _)] at data
  change feed B (start line last) _ = _ at data
  rw [Run.symbols,feed,List.foldl_append]
  unfold feed at data
  rw [data,List.foldl_cons,List.foldl_nil,step]
  rw [← show r.number = r.digits.foldl (fun a d => 10*a + d.val) 0 from rfl]
  simp only [Run.lineAfter, put]
  by_cases empty : r.digits = []
  · simp [empty]
  · have present : r.digits.isEmpty = false := by simp [empty]
    by_cases small : r.number < line
    · have value : min r.number (B+1) = r.number := Nat.min_eq_left (by omega)
      simp [empty,present,value,small,Nat.not_le.mpr small]
    · have late : ¬ B + 1 < line := by omega
      simp [empty,present,small,late,Nat.le_of_not_gt small]

theorem newer (r : Run) (i line cut : Nat) (last : Nat → Nat)
    (previous : last i ≤ line) :
    cut < put line last r i ↔ (cut < line ∧ r.names line i) ∨ cut < last i := by
  by_cases empty : r.digits = []
  · simp [put,Run.names,empty]
  have present : r.digits.isEmpty = false := by simp [empty]
  by_cases small : r.number < line
  · by_cases eq : r.number = i
    · subst i
      simp [put,present,Nat.not_le.mpr small,Run.names,empty,small]
      omega
    · simp [put,present,Nat.not_le.mpr small,Function.update,Ne.symm eq,Run.names,eq]
  · simp [put,present,Nat.le_of_not_gt small,Run.names]
    intro h eq
    omega

def finish : Nat → List Run → Nat
  | line, [] => line
  | line, r :: rs => finish (r.lineAfter line) rs

theorem line_le (line : Nat) (rs : List Run) : line ≤ finish line rs := by
  induction rs generalizing line with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    exact Nat.le_trans (show line ≤ r.lineAfter line by unfold Run.lineAfter; split <;> omega)
      (ih _)

theorem put_le (line : Nat) (last : Nat → Nat) (r : Run) (i : Nat)
    (previous : last i ≤ line) : put line last r i ≤ r.lineAfter line := by
  have large : line ≤ r.lineAfter line := by unfold Run.lineAfter; split <;> omega
  unfold put
  split
  · exact Nat.le_trans previous large
  · by_cases eq : i = r.number
    · simpa [eq] using large
    · simpa [Function.update,eq] using Nat.le_trans previous large

/-- At each boundary the last-use test agrees exactly with looking
for a qualifying digit run on a later line. The proof does not assume
that the decimal index names only references. -/
theorem later {B line : Nat} (wide : 9 ≤ B) (rs : List Run)
    (last : Nat → Nat) (i cut : Nat) (previous : last i ≤ line)
    (fits : finish line rs ≤ B) :
    cut < (feed B (start line last) (rs.flatMap Run.symbols)).last i ↔
      mentions i cut line rs ∨ cut < last i := by
  induction rs generalizing line last with
  | nil => simp [feed,start,mentions]
  | cons r rs ih =>
    have here := commit wide (Nat.le_trans (line_le line (r :: rs)) fits) last r
    rw [List.flatMap_cons, feed, List.foldl_append]
    unfold feed at here
    rw [here]
    change cut < (feed B (start (r.lineAfter line) (put line last r)) _).last i ↔ _
    rw [ih _ (put_le _ _ _ _ previous) fits, newer _ _ _ _ _ previous, mentions]
    rw [or_assoc,or_left_comm]

def index (B : Nat) (parts : List (List Symbol)) :=
  (parts.foldl (feed B) (start 1 (fun _ => 0))).last

theorem exact_index {B : Nat} (wide : 9 ≤ B) {rs : List Run}
    (fits : finish 1 rs ≤ B) {parts : List (List Symbol)}
    (stream : parts.flatten = rs.flatMap Run.symbols) (i cut : Nat) :
    cut < index B parts i ↔ mentions i cut 1 rs := by
  unfold index
  rw [chunks, stream, later wide rs _ _ _ (by decide) fits]
  simp

end Mettapedia.Machines.DecimalMentions
