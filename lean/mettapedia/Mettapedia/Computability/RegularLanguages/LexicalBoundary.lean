module

public import Mettapedia.Computability.RegularLanguages.LexicalFusion
public import Mathlib.Data.Fintype.Card

/-!
# Commitment, liveness and resumable lexical cursors

A token decision is stable across a particular cut precisely when no
positive acceptance from this token start crosses the cut. For a live
stream, stability against every possible continuation has a language
criterion: the supplied text is not a proper prefix of any word.
Whether a word already ended before the cut is independent of this test.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Computability.RegularLanguages.Lexical

section Cut

universe u v
variable {α : Type u} {κ : Type v}

variable {rules : List (LexerRule α)} {xs ys : List α} {m : LexerMatch}

/-- A positive prefix straddles the proposed cut or starts at it
when the first block is empty. -/
def Crosses (rules : List (LexerRule α)) (xs ys : List α) :=
  ∃ m, LexerCandidate rules (xs ++ ys) m ∧ xs.length < m.length

def CanGrow (rules : List (LexerRule α)) (xs : List α) :=
  ∃ a rest i, Accepted rules (xs ++ a :: rest) i

theorem candidate_append (h : LexerCandidate rules xs m) (ys : List α) :
    LexerCandidate rules (xs ++ ys) m := by
  obtain ⟨pos,le,member⟩ := Recognizer.exact_candidate.mp h
  refine Recognizer.exact_candidate.mpr ⟨pos,by simp; omega,?_⟩
  rwa [List.take_append_of_le_length le]

theorem candidate_before (h : LexerCandidate rules (xs ++ ys) m) (le : m.length ≤ xs.length) :
    LexerCandidate rules xs m := by
  obtain ⟨pos,_,member⟩ := Recognizer.exact_candidate.mp h
  rw [List.take_append_of_le_length le] at member
  exact Recognizer.exact_candidate.mpr ⟨pos,le,member⟩

theorem decision_iff :
    lexOne rules (xs ++ ys) = lexOne rules xs ↔ ¬ Crosses rules xs ys := by
  constructor
  · rintro same ⟨u,hit,lt⟩
    obtain ⟨z,e,d⟩ := lexOne_complete _ _ _ hit
    rw [same] at e
    exact (Nat.not_lt_of_ge (d.1.trans (lexOne_bound e))) lt
  · intro no
    have old {a} (h : LexerCandidate rules (xs ++ ys) a) : LexerCandidate rules xs a :=
      candidate_before h (le_of_not_gt fun lt => no ⟨a,h,lt⟩)
    cases e : lexOne rules xs with
    | none =>
      exact (lexOne_none_iff _ _).mpr fun a h => (lexOne_none_iff _ _).mp e a (old h)
    | some m =>
      have win := (lexOne_some_iff _ _ _).mp e
      exact (lexOne_some_iff _ _ _).mpr
        ⟨candidate_append win.1 _,fun a h => win.2 _ (old h)⟩

theorem crosses_iff :
    Crosses rules xs ys ↔ ∃ a rest suffix i, ys = a :: rest ++ suffix ∧ Accepted rules (xs ++ a :: rest) i := by
  constructor
  · rintro ⟨m,hit,lt⟩
    obtain ⟨_,bound,accepted⟩ := Recognizer.exact_candidate.mp hit
    rw [List.length_append] at bound
    let j := m.length - xs.length
    have e : m.length = xs.length + j := by unfold j; omega
    rw [e,List.take_length_add_append] at accepted
    have len : (ys.take j).length = j := by rw [List.length_take]; unfold j; omega
    have eq := List.take_append_drop j ys
    cases taken : ys.take j with
    | nil =>
      rw [taken,List.length_nil] at len
      omega
    | cons a rest =>
      rw [taken] at accepted eq
      exact ⟨a,rest,ys.drop j,_,eq.symm,accepted⟩
  · rintro ⟨a,rest,suffix,i,rfl,yes⟩
    let m : LexerMatch := ⟨i,(xs ++ a :: rest).length⟩
    have after : xs.length < m.length := by simp [m]
    have atEnd : LexerCandidate rules (xs ++ a :: rest) m := by
      exact Recognizer.exact_candidate.mpr ⟨by omega,le_rfl,by simpa only [m,List.take_length] using yes⟩
    exact ⟨m,by simpa only [List.append_assoc] using candidate_append atEnd suffix,after⟩

theorem grows_iff : CanGrow rules xs ↔ ∃ ys, Crosses rules xs ys := by
  constructor
  · rintro ⟨a,t,i,mem⟩
    exact ⟨a :: t,crosses_iff.mpr ⟨a,t,[],i,(List.append_nil _).symm,mem⟩⟩
  · rintro ⟨ys,edge⟩
    obtain ⟨a,t,_,i,_,mem⟩ := crosses_iff.mp edge
    exact ⟨a,t,i,mem⟩

theorem stable_iff :
    (∀ ys, lexOne rules (xs ++ ys) = lexOne rules xs) ↔ ¬ CanGrow rules xs := by
  simp only [decision_iff,grows_iff,not_exists]

theorem Recognizer.Recognizes.boundary {R : Recognizer α} (ok : R.Recognizes rules) :
    R.history (R.run R.initial xs) xs.length ys = [] ↔
      lexOne rules (xs ++ ys) = lexOne rules xs := by
  rw [decision_iff]
  constructor
  · rintro empty ⟨x,h,lt⟩
    have mem := (ok.history_iff xs ys x).mpr ⟨h,lt⟩
    simp [empty] at mem
  · intro no
    cases e : R.history (R.run R.initial xs) xs.length ys with
    | nil => rfl
    | cons u us =>
      have witness := (ok.history_iff xs ys u).mp (by rw [e]; exact .head _)
      exact (no ⟨u,witness⟩).elim

/-- All definition choices are stable together exactly when the primary
decision is stable. This can fail for a projection hiding some definitions. -/
theorem Recognizer.Recognizes.all_stable_iff {R : Recognizer α} (ok : R.Recognizes rules)
    [DecidableEq κ] (kind : ℕ → κ) :
    (R.report (code kind) Recognizer.singleton (xs ++ ys)).choices =
        (R.report (code kind) Recognizer.singleton xs).choices ↔ ¬ Crosses rules xs ys := by
  constructor
  · intro eq
    rw [← decision_iff,← ok.chosen kind,← ok.chosen kind,eq]
  · intro no
    rw [Recognizer.report_eq,Recognizer.report_eq,Recognizer.history_append,Nat.zero_add,
      ok.boundary.mpr (decision_iff.mpr no),List.nil_append]

end Cut

/-!
## Exact liveness at an unfinished lexical boundary

The edge of the supplied text is not necessarily the end of a word.
A state is live if a positive continuation could still reach an accepting
state. It is not enough to test whether a transition is available.
For a finite-state machine and one representative per letter class, a
bounded search decides liveness. A shortest path to acceptance cannot
visit a state twice.
-/

section LiveStates

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
variable (R : Recognizer α)

def finalState (s : R.State) := !(R.indices s).isEmpty

theorem finalState_iff (s : R.State) :
    R.finalState s = true ↔ ∃ i, i ∈ R.indices s := by
  unfold finalState
  cases R.indices s <;> simp

def Live (s : R.State) := ∃ a rest, R.finalState (R.run (R.advance s a) rest) = true

/-- This is a property of the residual languages, even for an infinite
state representation. -/
theorem Recognizes.canGrow {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) (xs : List α) :
    R.Live (R.run R.initial xs) ↔ CanGrow rules xs := by
  unfold Live CanGrow
  simp only [finalState_iff,← ok _ _,run_append,run_cons]

theorem dead : ¬ R.Live none := by
  rintro ⟨a,rest,h⟩
  change R.finalState (R.run none rest) = true at h
  simp [finalState,run_none] at h

/-- All possible continuations are covered by representative letters,
with no finiteness assumption on the actual alphabet. -/
def Covers (letters : List α) : Prop :=
  ∀ c, ∃ d ∈ letters, R.machine.classOf d = R.machine.classOf c

def within (letters : List α) : ℕ → R.State → Bool
  | 0,s => R.finalState s
  | n+1,s => R.finalState s || letters.any (fun a => within letters n (R.advance s a))

theorem within_iff {letters : List α} (enough : R.Covers letters) (n : ℕ) (s : R.State) :
    R.within letters n s = true ↔
      ∃ xs, xs.length ≤ n ∧ R.finalState (R.run s xs) = true := by
  induction n generalizing s with
  | zero => simp [within]
  | succ n ih =>
    rw [within,Bool.or_eq_true,List.any_eq_true]
    constructor
    · rintro (done|⟨c,_,more⟩)
      · exact ⟨[],Nat.zero_le _,done⟩
      obtain ⟨xs,le,yes⟩ := (ih _).mp more
      exact ⟨c :: xs,Nat.succ_le_succ le,yes⟩
    · rintro ⟨_|⟨c,xs⟩,le,yes⟩
      · exact .inl yes
      obtain ⟨d,h,same⟩ := enough c
      refine .inr ⟨d,h,(ih _).mpr ⟨xs,Nat.le_of_succ_le_succ le,?_⟩⟩
      rw [run_cons] at yes
      simpa only [advance,same] using! yes

/-- Removing the segment between equal states leaves the same terminal
state. This is the pumping argument for the concrete partial transition
function, including its absorbing absent state. -/
theorem bypass {s : R.State} {xs : List α} {i j : ℕ}
    (repeatState : R.run s (xs.take i) = R.run s (xs.take j)) :
    R.run s (xs.take i ++ xs.drop j) = R.run s xs := by
  rw [run_append,repeatState,← run_append,List.take_append_drop]

theorem short_path [Fintype R.State] (s : R.State)
    (reachable : ∃ xs, R.finalState (R.run s xs) = true) :
    ∃ ys, ys.length < Fintype.card R.State ∧ R.finalState (R.run s ys) = true := by
  classical
  have bound : ∃ n, ∃ ys, ys.length = n ∧ R.finalState (R.run s ys) = true := by
    obtain ⟨xs,h⟩ := reachable
    exact ⟨_,xs,rfl,h⟩
  obtain ⟨ys,len,h⟩ := Nat.find_spec bound
  let path : Fin (ys.length+1) → R.State := fun i => R.run s (ys.take i.val)
  have different (i j : Fin (ys.length+1)) (lt : i.val < j.val) (e : path i = path j) : False := by
    have same := R.bypass (s := s) (xs := ys) (i := i.val) (j := j.val) e
    have smaller : (ys.take i.val ++ ys.drop j.val).length < Nat.find bound := by
      simp only [List.length_append,List.length_take,List.length_drop]
      omega
    exact Nat.find_min bound smaller ⟨_,rfl,by rw [same]; exact h⟩
  have inj : Function.Injective path := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (different i j h e).elim
    · exact Fin.ext h
    · exact (different j i h e.symm).elim
  have le := Fintype.card_le_of_injective path inj
  rw [Fintype.card_fin] at le
  exact ⟨ys,le,h⟩

structure Liveness where
  test : R.State → Bool
  exact : ∀ s, test s = true ↔ R.Live s

/-- One step must be taken before searching for an accepting state.
Thus a terminal accepting state does not by itself delay emission. -/
def finiteLiveness [Fintype R.State] {letters : List α} (enough : R.Covers letters) :
    R.Liveness where
  test s := letters.any fun a => R.within letters (Fintype.card R.State - 1) (R.advance s a)
  exact s := by
    rw [List.any_eq_true]
    constructor
    · rintro ⟨c,_,ok⟩
      obtain ⟨word,_,hit⟩ := (R.within_iff enough _ _).mp ok
      exact ⟨c,word,hit⟩
    · rintro ⟨c,word,h⟩
      obtain ⟨d,mem,e⟩ := enough c
      obtain ⟨w,lt,hit⟩ := R.short_path (R.advance s c) ⟨word,h⟩
      refine ⟨d,mem,(R.within_iff enough _ _).mpr ⟨w,by omega,?_⟩⟩
      simpa only [advance,e] using! hit

end Recognizer

end LiveStates

/-!
## Resuming lexical recognition

The cursor stores a residual automaton state, an offset and a compressed
report.  Feeding a chunk needs no history or rescanning.  The status
queries distinguish EOF, input starvation, an incomplete positive prefix,
a provisional winner, permanent failure and a stable winner.  Stability
is universal over *all* continuations, without an a priori lookahead bound.
-/

section Cursors

universe u v
variable {α : Type u} {κ : Type v}

namespace Recognizer
open LexerAutomaton

open Report
universe w
variable {β : Type w} (R : Recognizer α)

structure Cursor (β : Type w) where
  state : R.State
  consumed : ℕ
  seen : Report β

def start : R.Cursor β := ⟨R.initial,0,empty⟩

section
variable [DecidableEq κ] (key : β → κ) (decode : LexerMatch → List β)

def tick (c : R.Cursor β) (a : α) : R.Cursor β :=
  let t := R.advance c.state a
  let n := c.consumed + 1
  ⟨t,n,combine key (ranked key decode (R.batch t n)) c.seen⟩

def feed (c : R.Cursor β) (xs : List α) := xs.foldl (R.tick key decode) c

theorem feed_append (c : R.Cursor β) (xs ys : List α) :
    R.feed key decode c (xs ++ ys) =
      R.feed key decode (R.feed key decode c xs) ys := List.foldl_append

theorem feed_chunks (c : R.Cursor β) (chunks : List (List α)) :
    chunks.foldl (R.feed key decode) c = R.feed key decode c chunks.flatten := by
  induction chunks generalizing c with
  | nil => rfl
  | cons xs tail ih => rw [List.foldl_cons,ih,List.flatten_cons,feed_append]

theorem snapshot (c : R.Cursor β) (xs : List α) :
    R.feed key decode c xs = ⟨R.run c.state xs, c.consumed + xs.length,
      R.fused key decode c.state c.consumed c.seen xs⟩ := by
  induction xs generalizing c with
  | nil => rfl
  | cons a xs ih =>
    change R.feed key decode (R.tick key decode c a) xs = _
    rw [ih]
    simp only [tick,run_cons,List.length_cons,fusion,history,ranked_append,combine_assoc]
    congr 1
    omega

theorem snapshot_start (xs : List α) :
    R.feed key decode R.start xs =
      ⟨R.run R.initial xs, xs.length, R.report key decode xs⟩ := by
  rw [snapshot]
  simp [start,report]

end

inductive Status
  | eof
  | idle
  | incomplete
  | provisional (m : LexerMatch)
  | refused
  | ready (m : LexerMatch)

def inspect (live : R.Liveness) (final : Bool) (c : R.Cursor LexerMatch) : Status :=
  if c.consumed = 0 then if final then .eof else .idle
  else
    let undecided := !final && live.test c.state
    match c.seen.choices.head? with
    | none => if undecided then .incomplete else .refused
    | some m => if undecided then .provisional m else .ready m

def scanStatus (live : R.Liveness) (final : Bool) (xs : List α) : Status :=
  R.inspect live final (R.feed (fun _ => ()) singleton R.start xs)

section
variable {R : Recognizer α} {rules : List (LexerRule α)}
    (ok : R.Recognizes rules) (live : R.Liveness) {xs : List α} {m : LexerMatch}

theorem growth_witness :
    CanGrow rules xs ↔
      ∃ ys n, lexOne rules (xs ++ ys) = some n ∧ xs.length < n.length := by
  rw [grows_iff]
  constructor
  · rintro ⟨ys,m,member,lt⟩
    obtain ⟨n,selected,dominates⟩ := lexOne_complete _ _ _ member
    exact ⟨ys,n,selected,lt.trans_le dominates.1⟩
  · rintro ⟨ys,n,selected,lt⟩
    exact ⟨ys,n,((lexOne_some_iff _ _ _).mp selected).1,lt⟩

theorem stable_choice {winner : Option LexerMatch} :
    (∀ ys, lexOne rules (xs ++ ys) = winner) ↔
      lexOne rules xs = winner ∧ ¬ CanGrow rules xs := by
  constructor
  · intro h
    have now : lexOne rules xs = winner := by simpa using h []
    exact ⟨now,stable_iff.mp fun ys => (h ys).trans now.symm⟩
  · rintro ⟨now,stable⟩ ys
    exact (stable_iff.mpr stable ys).trans now

theorem empty_status (final : Bool) :
    R.scanStatus live final [] = if final then .eof else .idle := rfl

include ok in
theorem test_grows (xs : List α) :
    live.test (R.run R.initial xs) = true ↔ CanGrow rules xs :=
  (live.exact _).trans (ok.canGrow xs)

include ok in
theorem status_of_nonempty (ne : xs ≠ []) (final : Bool) :
    R.scanStatus live final xs =
      match lexOne rules xs with
      | none => if !final && live.test (R.run R.initial xs) then .incomplete else .refused
      | some n => if !final && live.test (R.run R.initial xs) then .provisional n else .ready n := by
  have head : (R.report (fun _ => ()) singleton xs).choices.head? = lexOne rules xs :=
    ok.chosen (fun _ => ()) _
  simp [scanStatus,inspect,snapshot_start,head,ne]

include ok in
theorem final_status (ne : xs ≠ []) :
    R.scanStatus live true xs =
      match lexOne rules xs with | none => .refused | some n => .ready n := by
  rw [status_of_nonempty ok live ne]
  cases lexOne rules xs <;> rfl

include ok in
theorem refused_iff (ne : xs ≠ []) :
    R.scanStatus live false xs = .refused ↔ ∀ ys, lexOne rules (xs ++ ys) = none := by
  rw [status_of_nonempty ok live ne,stable_choice,← test_grows ok live]
  cases lexOne rules xs <;> cases live.test (R.run R.initial xs) <;> simp

include ok in
theorem ready_iff (ne : xs ≠ []) :
    R.scanStatus live false xs = .ready m ↔ ∀ ys, lexOne rules (xs ++ ys) = some m := by
  rw [status_of_nonempty ok live ne,stable_choice,← test_grows ok live]
  cases lexOne rules xs <;> cases live.test (R.run R.initial xs) <;> simp

include ok in
theorem incomplete_iff (ne : xs ≠ []) :
    R.scanStatus live false xs = .incomplete ↔
      lexOne rules xs = none ∧ ∃ ys n, lexOne rules (xs ++ ys) = some n := by
  have grow : lexOne rules xs = none → (CanGrow rules xs ↔
      ∃ ys n, lexOne rules (xs ++ ys) = some n) := by
    intro now
    constructor
    · intro h
      obtain ⟨ys,n,f,_⟩ := growth_witness.mp h
      exact ⟨ys,n,f⟩
    · rintro ⟨ys,n,f⟩
      by_contra no
      have impossible := (stable_iff.mpr no ys).trans now
      simp [f] at impossible
  rw [status_of_nonempty ok live ne]
  cases eq : lexOne rules xs with
  | none => rw [← grow eq,← test_grows ok live]; cases live.test (R.run R.initial xs) <;> simp
  | some n => cases live.test (R.run R.initial xs) <;> simp

include ok in
theorem provisional_iff (ne : xs ≠ []) :
    R.scanStatus live false xs = .provisional m ↔
      lexOne rules xs = some m ∧
        ∃ ys n, lexOne rules (xs ++ ys) = some n ∧ m.length < n.length := by
  have grow : lexOne rules xs = some m → (CanGrow rules xs ↔
      ∃ ys n, lexOne rules (xs ++ ys) = some n ∧ m.length < n.length) := by
    intro now
    constructor
    · intro h
      obtain ⟨ys,n,f,lt⟩ := growth_witness.mp h
      exact ⟨ys,n,f,(lexOne_bound now).trans_lt lt⟩
    · rintro ⟨ys,n,f,lt⟩
      by_contra no
      have forced := (stable_iff.mpr no ys).trans now
      rw [f] at forced
      cases forced
      exact (lt_irrefl _ lt)
  have both : (lexOne rules xs = some m ∧
        ∃ ys n, lexOne rules (xs ++ ys) = some n ∧ m.length < n.length) ↔
      lexOne rules xs = some m ∧ CanGrow rules xs :=
    ⟨fun h => ⟨h.1,(grow h.1).mpr h.2⟩,fun h => ⟨h.1,(grow h.1).mp h.2⟩⟩
  rw [both,status_of_nonempty ok live ne,← test_grows ok live]
  cases lexOne rules xs <;> cases live.test (R.run R.initial xs) <;> simp

end

end Recognizer

end Cursors

end Mettapedia.Computability.RegularLanguages.Lexical
