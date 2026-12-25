module

public import Mettapedia.Machines.RunContracts.FilesystemObservation

/-!
# Bounded buffered delimited streaming and chunk-split invariance

A flat specification (`stepSpec`) defines bounded delimited reading over an
arbitrary finite byte sequence (`List UInt8`), distinguishing an empty file
(`.ended`) from a 1-byte empty record (`[delim]`), returning an unterminated
final suffix before EOF when within `maxBytes`, and refusing any record that
strictly exceeds `maxBytes` (`.limitExceeded`).

The buffered cursor twin (`Cursor` and `readUntilStep`) models an internal
sliding buffer fed by arbitrarily split provider chunks (such as fixed-size
kernel buffers or trickling POSIX pipes) together with a sticky limit-exceeded
fault. The central algebraic law `takeUntil_append` establishes exact
equivalence between the buffered cursor and the flat specification for every
chunk partition (`readUntilStep_eq_stepSpec`), sticky refusal with no mid-record
resumption (`limit_fault_sticky`), empty-line distinction
(`empty_line_distinct_from_eof`), and exact lossless byte reconstruction across
a full stream (`readAll_flatten_eq`).

These are abstract algorithm laws, not a proof of C syscall adequacy.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.RunContracts.FilesystemDelimited

/-- Result of scanning a byte slice up to a delimiter with remaining byte allowance. -/
inductive TakeResult where
  | found (rec rest : List UInt8)
  | eof (rec : List UInt8)
  | exceeded
  deriving DecidableEq, Repr

/-- Flat scan of a byte slice up to and including `delim`, bounded by `rem` bytes. -/
def takeUntil (delim : UInt8) : Nat → List UInt8 → TakeResult
  | _, [] => .eof []
  | 0, _ :: _ => .exceeded
  | rem + 1, b :: bs =>
      if b == delim then
        .found [b] bs
      else
        match takeUntil delim rem bs with
        | .found rec rest => .found (b :: rec) rest
        | .eof rec => .eof (b :: rec)
        | .exceeded => .exceeded

theorem takeUntil_eof_eq {delim : UInt8} {rem : Nat} {xs rec : List UInt8}
    (h : takeUntil delim rem xs = .eof rec) :
    rec = xs ∧ xs.length ≤ rem := by
  induction xs generalizing rem rec with
  | nil =>
      cases rem <;> simp [takeUntil] at h <;> subst h <;> simp
  | cons b bs ih =>
      cases rem with
      | zero => simp [takeUntil] at h
      | succ rem =>
          simp only [takeUntil] at h
          split at h
          · cases h
          · cases hrec : takeUntil delim rem bs with
            | found r t => simp [hrec] at h
            | exceeded => simp [hrec] at h
            | eof r =>
                simp [hrec] at h
                subst h
                obtain ⟨hr, hlen⟩ := ih hrec
                subst hr
                exact ⟨rfl, Nat.succ_le_succ hlen⟩

theorem takeUntil_found_props {delim : UInt8} {rem : Nat} {xs rec rest : List UInt8}
    (h : takeUntil delim rem xs = .found rec rest) :
    rec ++ rest = xs ∧ 1 ≤ rec.length ∧ rec.length ≤ rem := by
  induction xs generalizing rem rec rest with
  | nil =>
      cases rem <;> simp [takeUntil] at h
  | cons b bs ih =>
      cases rem with
      | zero => simp [takeUntil] at h
      | succ rem =>
          simp only [takeUntil] at h
          split at h
          · cases h
            exact ⟨rfl, Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le rem)⟩
          · cases hrec : takeUntil delim rem bs with
            | eof _ => simp [hrec] at h
            | exceeded => simp [hrec] at h
            | found r t =>
                simp [hrec] at h
                obtain ⟨rfl, rfl⟩ := h
                obtain ⟨happ, _, hlen⟩ := ih hrec
                refine ⟨by simp [happ], Nat.succ_le_succ (Nat.zero_le _), Nat.succ_le_succ hlen⟩

/-- Core algebraic law of sliding-buffer refill: scanning `xs ++ ys` splits
cleanly into scanning the buffered slice `xs` followed, only on buffer exhaustion,
by scanning `ys` with the remaining byte allowance `rem - rec.length`. -/
theorem takeUntil_append (delim : UInt8) (rem : Nat) (xs ys : List UInt8) :
    takeUntil delim rem (xs ++ ys) =
      match takeUntil delim rem xs with
      | .found rec tail => .found rec (tail ++ ys)
      | .eof rec =>
          match takeUntil delim (rem - rec.length) ys with
          | .found rec2 rest => .found (rec ++ rec2) rest
          | .eof rec2 => .eof (rec ++ rec2)
          | .exceeded => .exceeded
      | .exceeded => .exceeded := by
  induction xs generalizing rem with
  | nil =>
      cases rem <;> simp [takeUntil] <;> cases takeUntil delim _ ys <;> rfl
  | cons b bs ih =>
      cases rem with
      | zero => simp [takeUntil]
      | succ rem =>
          simp only [List.cons_append, takeUntil]
          split
          · rfl
          · rw [ih rem]
            cases hrec : takeUntil delim rem bs with
            | found r t => rfl
            | exceeded => rfl
            | eof r =>
                have ⟨hr, _⟩ := takeUntil_eof_eq hrec
                subst hr
                simp only [List.length_cons, Nat.succ_sub_succ_eq_sub]
                cases takeUntil delim (rem - r.length) ys <;> rfl

/-- Observable step outcome of the flat delimited-stream specification. -/
inductive SpecOutcome where
  | record (bytes : List UInt8) (rest : List UInt8)
  | ended
  | limitExceeded
  deriving DecidableEq, Repr

/-- Flat specification of one bounded delimited read over `bytes`. -/
def stepSpec (delim : UInt8) (maxBytes : Nat) : List UInt8 → SpecOutcome
  | [] => .ended
  | b :: bs =>
      match takeUntil delim maxBytes (b :: bs) with
      | .found rec rest => .record rec rest
      | .eof rec => .record rec []
      | .exceeded => .limitExceeded

/-- Buffered cursor model matching `FsCursor`'s sliding buffer and sticky limit fault. -/
structure Cursor where
  buf : List UInt8
  chunks : List (List UInt8)
  limitFault : Bool
  observed : Nat
  deriving DecidableEq, Repr

/-- Underlying flat unread byte stream carried by a cursor. -/
def flatStream (c : Cursor) : List UInt8 :=
  c.buf ++ c.chunks.flatten

/-- Outcome of one `readUntilStep` transition on a buffered cursor. -/
inductive CursorOutcome where
  | record (bytes : List UInt8) (offset : Nat) (next : Cursor)
  | ended (offset : Nat) (next : Cursor)
  | limitExceeded (offset : Nat) (next : Cursor)
  deriving DecidableEq, Repr

/-- Multi-chunk accumulation loop after scanning the current buffer slice. -/
def refillLoop (delim : UInt8) (rem : Nat) (acc : List UInt8)
    (chunks : List (List UInt8)) (observed : Nat) : CursorOutcome :=
  match chunks with
  | [] =>
      .record acc observed ⟨[], [], false, observed + acc.length⟩
  | chunk :: more =>
      match takeUntil delim rem chunk with
      | .found rec tail =>
          let full := acc ++ rec
          .record full observed ⟨tail, more, false, observed + full.length⟩
      | .eof rec =>
          refillLoop delim (rem - rec.length) (acc ++ rec) more observed
      | .exceeded =>
          .limitExceeded observed ⟨chunk, more, true, observed⟩

/-- Drop leading empty chunks so EOF is distinguished from empty reads. -/
def dropEmpty : List (List UInt8) → List (List UInt8)
  | [] => []
  | [] :: rest => dropEmpty rest
  | (b :: bs) :: rest => (b :: bs) :: rest

theorem dropEmpty_flatten (cs : List (List UInt8)) :
    (dropEmpty cs).flatten = cs.flatten := by
  induction cs with
  | nil => rfl
  | cons c rest ih =>
      cases c with
      | nil => simpa [dropEmpty] using ih
      | cons b bs => rfl

/-- One bounded delimited read through the cursor's sliding buffer. -/
def readUntilStep (delim : UInt8) (maxBytes : Nat) (c : Cursor) : CursorOutcome :=
  if c.limitFault then
    .limitExceeded c.observed c
  else
    match c.buf with
    | [] =>
        match dropEmpty c.chunks with
        | [] => .ended c.observed ⟨[], [], false, c.observed⟩
        | chunk :: more =>
            match takeUntil delim maxBytes chunk with
            | .found rec tail =>
                .record rec c.observed ⟨tail, more, false, c.observed + rec.length⟩
            | .eof rec =>
                refillLoop delim (maxBytes - rec.length) rec more c.observed
            | .exceeded =>
                .limitExceeded c.observed ⟨chunk, more, true, c.observed⟩
    | b :: bs =>
        match takeUntil delim maxBytes (b :: bs) with
        | .found rec tail =>
            .record rec c.observed ⟨tail, c.chunks, false, c.observed + rec.length⟩
        | .eof rec =>
            refillLoop delim (maxBytes - rec.length) rec c.chunks c.observed
        | .exceeded =>
            .limitExceeded c.observed ⟨b :: bs, c.chunks, true, c.observed⟩

/-- Equivalence relation comparing a cursor step outcome against the flat spec. -/
def outcomeMatches (c : Cursor) : CursorOutcome → SpecOutcome → Prop
  | .record rec offset next, .record specRec specRest =>
      rec = specRec ∧ offset = c.observed ∧
      flatStream next = specRest ∧
      next.observed = c.observed + rec.length ∧
      next.limitFault = false
  | .ended offset next, .ended =>
      offset = c.observed ∧ flatStream next = [] ∧
      next.observed = c.observed ∧ next.limitFault = false
  | .limitExceeded offset next, .limitExceeded =>
      offset = c.observed ∧ next.limitFault = true ∧ next.observed = c.observed
  | _, _ => False

private theorem refillLoop_spec (delim : UInt8) (rem : Nat) (acc : List UInt8)
    (chunks : List (List UInt8)) (observed : Nat) :
    match takeUntil delim rem chunks.flatten with
    | .found rec2 rest =>
        match refillLoop delim rem acc chunks observed with
        | .record full off next =>
            full = acc ++ rec2 ∧ off = observed ∧
            flatStream next = rest ∧
            next.observed = observed + full.length ∧
            next.limitFault = false
        | _ => False
    | .eof rec2 =>
        match refillLoop delim rem acc chunks observed with
        | .record full off next =>
            full = acc ++ rec2 ∧ off = observed ∧
            flatStream next = [] ∧
            next.observed = observed + full.length ∧
            next.limitFault = false
        | _ => False
    | .exceeded =>
        match refillLoop delim rem acc chunks observed with
        | .limitExceeded off next =>
            off = observed ∧ next.limitFault = true ∧ next.observed = observed
        | _ => False := by
  induction chunks generalizing rem acc with
  | nil =>
      cases rem <;> simp [takeUntil, refillLoop, flatStream]
  | cons chunk more ih =>
      simp only [List.flatten_cons]
      rw [takeUntil_append delim rem chunk more.flatten]
      simp only [refillLoop]
      cases hchunk : takeUntil delim rem chunk with
      | found rec tail =>
          simp [flatStream]
      | exceeded =>
          simp
      | eof rec =>
          have ih' := ih (rem - rec.length) (acc ++ rec)
          cases hmore : takeUntil delim (rem - rec.length) more.flatten with
          | found rec2 rest =>
              simp only [hmore] at ih' ⊢
              cases href : refillLoop delim (rem - rec.length) (acc ++ rec) more observed with
              | record full off next =>
                  simp only [href] at ih' ⊢
                  obtain ⟨hfull, hoff, hflat, hobs, hlf⟩ := ih'
                  exact ⟨by rw [hfull, List.append_assoc], hoff, hflat, hobs, hlf⟩
              | ended _ _ => simp [href] at ih'
              | limitExceeded _ _ => simp [href] at ih'
          | eof rec2 =>
              simp only [hmore] at ih' ⊢
              cases href : refillLoop delim (rem - rec.length) (acc ++ rec) more observed with
              | record full off next =>
                  simp only [href] at ih' ⊢
                  obtain ⟨hfull, hoff, hflat, hobs, hlf⟩ := ih'
                  exact ⟨by rw [hfull, List.append_assoc], hoff, hflat, hobs, hlf⟩
              | ended _ _ => simp [href] at ih'
              | limitExceeded _ _ => simp [href] at ih'
          | exceeded =>
              simp only [hmore] at ih' ⊢
              exact ih'

/-- Chunk-split invariance: for any buffer slice and arbitrary provider chunk
partition, a non-faulted buffered cursor agrees identically with the flat
delimited-stream specification. -/
theorem readUntilStep_eq_stepSpec (delim : UInt8) (maxBytes : Nat) (c : Cursor)
    (hclean : c.limitFault = false) :
    outcomeMatches c (readUntilStep delim maxBytes c) (stepSpec delim maxBytes (flatStream c)) := by
  simp only [readUntilStep, hclean, Bool.false_eq_true, ↓reduceIte, flatStream]
  cases hbuf : c.buf with
  | nil =>
      simp only [List.nil_append]
      rw [← dropEmpty_flatten c.chunks]
      cases hdrop : dropEmpty c.chunks with
      | nil =>
          simp [stepSpec, outcomeMatches, flatStream]
      | cons chunk more =>
          cases chunk with
          | nil =>
              have : dropEmpty c.chunks ≠ [] :: more := by
                clear hdrop
                induction c.chunks with
                | nil => simp [dropEmpty]
                | cons x xs ih =>
                    cases x with
                    | nil => simpa [dropEmpty] using ih
                    | cons b bs => simp [dropEmpty]
              exact absurd hdrop this
          | cons b bs =>
              simp only [List.flatten_cons, List.cons_append, stepSpec]
              have happ := takeUntil_append delim maxBytes (b :: bs) more.flatten
              simp only [List.cons_append] at happ
              rw [happ]
              cases hfirst : takeUntil delim maxBytes (b :: bs) with
              | found rec tail =>
                  simp [outcomeMatches, flatStream]
              | exceeded =>
                  simp [outcomeMatches]
              | eof rec =>
                  have href := refillLoop_spec delim (maxBytes - rec.length) rec more c.observed
                  cases hmore : takeUntil delim (maxBytes - rec.length) more.flatten with
                  | found rec2 rest =>
                      simp only [hmore] at href ⊢
                      cases hrun : refillLoop delim (maxBytes - rec.length) rec more c.observed with
                      | record full off next =>
                          simp only [hrun] at href ⊢
                          simpa [outcomeMatches] using href
                      | ended _ _ => simp [hrun] at href
                      | limitExceeded _ _ => simp [hrun] at href
                  | eof rec2 =>
                      simp only [hmore] at href ⊢
                      cases hrun : refillLoop delim (maxBytes - rec.length) rec more c.observed with
                      | record full off next =>
                          simp only [hrun] at href ⊢
                          simpa [outcomeMatches] using href
                      | ended _ _ => simp [hrun] at href
                      | limitExceeded _ _ => simp [hrun] at href
                  | exceeded =>
                      simp only [hmore] at href ⊢
                      cases hrun : refillLoop delim (maxBytes - rec.length) rec more c.observed with
                      | limitExceeded off next =>
                          simp only [hrun] at href ⊢
                          simpa [outcomeMatches] using href
                      | record _ _ _ => simp [hrun] at href
                      | ended _ _ => simp [hrun] at href
  | cons b bs =>
      simp only [List.cons_append, stepSpec]
      have happ := takeUntil_append delim maxBytes (b :: bs) c.chunks.flatten
      simp only [List.cons_append] at happ
      rw [happ]
      cases hfirst : takeUntil delim maxBytes (b :: bs) with
      | found rec tail =>
          simp [outcomeMatches, flatStream]
      | exceeded =>
          simp [outcomeMatches]
      | eof rec =>
          have href := refillLoop_spec delim (maxBytes - rec.length) rec c.chunks c.observed
          cases hmore : takeUntil delim (maxBytes - rec.length) c.chunks.flatten with
          | found rec2 rest =>
              simp only [hmore] at href ⊢
              cases hrun : refillLoop delim (maxBytes - rec.length) rec c.chunks c.observed with
              | record full off next =>
                  simp only [hrun] at href ⊢
                  simpa [outcomeMatches] using href
              | ended _ _ => simp [hrun] at href
              | limitExceeded _ _ => simp [hrun] at href
          | eof rec2 =>
              simp only [hmore] at href ⊢
              cases hrun : refillLoop delim (maxBytes - rec.length) rec c.chunks c.observed with
              | record full off next =>
                  simp only [hrun] at href ⊢
                  simpa [outcomeMatches] using href
              | ended _ _ => simp [hrun] at href
              | limitExceeded _ _ => simp [hrun] at href
          | exceeded =>
              simp only [hmore] at href ⊢
              cases hrun : refillLoop delim (maxBytes - rec.length) rec c.chunks c.observed with
              | limitExceeded off next =>
                  simp only [hrun] at href ⊢
                  simpa [outcomeMatches] using href
              | record _ _ _ => simp [hrun] at href
              | ended _ _ => simp [hrun] at href

/-- Sticky limit-exceeded fault: once tripped, no later read can resume mid-record. -/
theorem limit_fault_sticky (delim : UInt8) (maxBytes : Nat) (c : Cursor)
    (hfault : c.limitFault = true) :
    readUntilStep delim maxBytes c = .limitExceeded c.observed c := by
  simp [readUntilStep, hfault]

/-- An empty line containing only `delim` yields a 1-byte record, never `.ended`. -/
theorem empty_line_distinct_from_eof (delim : UInt8) (maxBytes : Nat) (c : Cursor)
    (rest : List UInt8) (hclean : c.limitFault = false) (hmax : 1 ≤ maxBytes)
    (hstream : flatStream c = delim :: rest) :
    ∃ next, readUntilStep delim maxBytes c = .record [delim] c.observed next ∧
      flatStream next = rest ∧ next.observed = c.observed + 1 := by
  have hspec := readUntilStep_eq_stepSpec delim maxBytes c hclean
  rw [hstream] at hspec
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hmax
  simp only [stepSpec, takeUntil, beq_self_eq_true, ↓reduceIte] at hspec
  cases hstep : readUntilStep delim (k + 1) c with
  | record rec off next =>
      simp only [hstep, outcomeMatches] at hspec
      obtain ⟨rfl, rfl, hflat, hobs, _⟩ := hspec
      exact ⟨next, rfl, hflat, hobs⟩
  | ended _ _ => simp [hstep, outcomeMatches] at hspec
  | limitExceeded _ _ => simp [hstep, outcomeMatches] at hspec

/-- Drain all records up to `fuel` steps, returning `(records, endedFlag, finalCursor)`. -/
def readAll (delim : UInt8) (maxBytes : Nat) : Nat → Cursor → List (List UInt8) × Bool × Cursor
  | 0, c => ([], false, c)
  | fuel + 1, c =>
      match readUntilStep delim maxBytes c with
      | .record rec _ next =>
          let (more, done, last) := readAll delim maxBytes fuel next
          (rec :: more, done, last)
      | .ended _ next => ([], true, next)
      | .limitExceeded _ next => ([], false, next)

/-- Lossless byte reconstruction: draining a clean stream to `.ended` concatenates
every emitted record back to the exact original `flatStream` and advances `observed`
by its exact byte length. -/
theorem readAll_flatten_eq (delim : UInt8) (maxBytes fuel : Nat) (c : Cursor)
    (hclean : c.limitFault = false)
    (hdone : (readAll delim maxBytes fuel c).2.1 = true) :
    (readAll delim maxBytes fuel c).1.flatten = flatStream c ∧
    (readAll delim maxBytes fuel c).2.2.observed = c.observed + (flatStream c).length := by
  induction fuel generalizing c with
  | zero => simp [readAll] at hdone
  | succ fuel ih =>
      have hspec := readUntilStep_eq_stepSpec delim maxBytes c hclean
      simp only [readAll] at hdone ⊢
      cases hstep : readUntilStep delim maxBytes c with
      | limitExceeded _ next =>
          simp [hstep] at hdone
      | ended off next =>
          simp only [hstep] at hspec ⊢
          cases hflat : flatStream c with
          | nil =>
              simp only [hflat, stepSpec, outcomeMatches] at hspec
              obtain ⟨_, _, hobs, _⟩ := hspec
              exact ⟨rfl, by simp [hobs]⟩
          | cons b bs =>
              simp only [hflat, stepSpec] at hspec
              cases htu : takeUntil delim maxBytes (b :: bs) <;>
                simp [htu, outcomeMatches] at hspec
      | record rec off next =>
          simp only [hstep] at hspec hdone ⊢
          cases hflat : flatStream c with
          | nil =>
              simp [hflat, stepSpec, outcomeMatches] at hspec
          | cons b bs =>
              simp only [hflat, stepSpec] at hspec
              cases htu : takeUntil delim maxBytes (b :: bs) with
              | exceeded => simp [htu, outcomeMatches] at hspec
              | found specRec specRest =>
                  simp only [htu, outcomeMatches] at hspec
                  obtain ⟨rfl, _, hnext_flat, hnext_obs, hnext_clean⟩ := hspec
                  obtain ⟨happ, _, _⟩ := takeUntil_found_props htu
                  obtain ⟨hrec_flat, hrec_obs⟩ := ih next hnext_clean hdone
                  refine ⟨?_, ?_⟩
                  · simp [hrec_flat, hnext_flat, happ]
                  · rw [hrec_obs, hnext_obs, hnext_flat, Nat.add_assoc,
                        ← List.length_append, happ]
              | eof specRec =>
                  simp only [htu, outcomeMatches] at hspec
                  obtain ⟨rfl, _, hnext_flat, hnext_obs, hnext_clean⟩ := hspec
                  obtain ⟨heq, _⟩ := takeUntil_eof_eq htu
                  obtain ⟨hrec_flat, hrec_obs⟩ := ih next hnext_clean hdone
                  refine ⟨?_, ?_⟩
                  · simp [hrec_flat, hnext_flat, heq]
                  · rw [hrec_obs, hnext_obs, hnext_flat, heq]
                    simp

-- Positive and negative executable controls checked in the kernel.

def nl : UInt8 := 10
def bA : UInt8 := 97
def bB : UInt8 := 98
def bC : UInt8 := 99

/-- Positive: empty file yields immediate `.ended`. -/
theorem example_empty_file :
    readUntilStep nl 64 ⟨[], [], false, 0⟩ = .ended 0 ⟨[], [], false, 0⟩ := rfl

/-- Positive: `"a\n\n"` split across 1-byte pipe chunks yields `"a\n"`, `"\n"`, then EOF. -/
theorem example_pipe_empty_last_line :
    let c0 : Cursor := ⟨[], [[bA], [], [nl], [nl]], false, 0⟩
    (readAll nl 64 5 c0).1 = [[bA, nl], [nl]] ∧
    (readAll nl 64 5 c0).2.1 = true ∧
    (readAll nl 64 5 c0).2.2.observed = 3 := by
  decide

/-- Positive: unterminated final line `"a\nb"` at exact bound 2 succeeds cleanly. -/
theorem example_no_final_newline :
    let c0 : Cursor := ⟨[bA], [[nl, bB]], false, 0⟩
    (readAll nl 2 5 c0).1 = [[bA, nl], [bB]] ∧
    (readAll nl 2 5 c0).2.1 = true := by
  decide

/-- Negative: `"abc\n"` with `maxBytes = 3` refuses with sticky `.limitExceeded`. -/
theorem example_limit_exceeded_sticky :
    let c0 : Cursor := ⟨[bA, bB], [[bC, nl]], false, 0⟩
    let c1 : Cursor := ⟨[bC, nl], [], true, 0⟩
    readUntilStep nl 3 c0 = .limitExceeded 0 c1 ∧
    c1.limitFault = true ∧
    readUntilStep nl 64 c1 = .limitExceeded 0 c1 := by
  decide

end Mettapedia.Machines.RunContracts.FilesystemDelimited
