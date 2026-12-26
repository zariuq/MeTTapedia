module

public import Mettapedia.GSLT.Timing.TimeoutUnknown
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Set.Insert
public import Mathlib.Tactic.FinCases

/-!
# What must be on record before the world is touched

A program has something done outside of itself: a message sent, a payment made, a model asked. It
can crash between any two of its steps, and after a restart it knows only what it has on record.
What must the record hold, so that the thing is done at most once and the program learns of it
whatever can be known?

## Model

* A **history** is the list of steps a program had made when it crashed: durable writes, and calls,
  each with a token. The world performs a call or it does not; the program is not told by the call
  itself, only by what it writes down afterwards.
* `record`: what the durable writes of a history leave. Everything else is lost.
* `resume`: what the program does after the restart. It can only depend on the record, and it may be any
  steps at all. `settled` counts how often the thing has been done in the end.
* A `Program` is a set of histories that contains with each history all that came before in it: a crash
  can come anywhere.

## Two histories that look the same

* `record_called`: the crash just before the call and the crash just after it, `h` and
  `h ++ [call]`, leave the same record. Nothing that is written before the call can tell them apart,
  and what would be written after it was not.
* `no_exactly_once`: so no rule whatever gives exactly one effect after both. `repeats_or_gives_up`:
  every rule repeats the effect after the one, or gives up a call that was never made after the other.
* `only_unknown`: and no verdict that is honest about both says anything but "unknown". An outcome
  with two values, done and failed, is false about one of them.

## The mark before the call

* `separates`, `mark_necessary`: a program that never has the effect twice, and still makes the call
  after a crash in which nothing had been done, has changed its record **before** the call.
  `unmarked_gives_up`: without that change, the only way never to repeat is to give up every request,
  begun or not.
* `marked_at_most_once`, `marked_exactly_once`: with a mark it is enough. The rule "call again unless
  the mark is there without an outcome" has the effect at most once after every history, and exactly
  once after every history but those with a mark and no outcome.
* `lives_at_most_once`: also when the program crashes and restarts any number of times.

## Three outcomes

* `verdict_honest`, `verdict_best`: of a marked request the record tells whether it was answered, was
  refused or not begun, or that this is unknown; and no honest rule ever says more.
* `three_values`: these three values are needed to say it. `fail_is_not_enough`: a record that calls
  both "refused" and "no answer" a failure leads every rule to repeat an effect or to give up after a
  plain refusal.

## The token

* `tokens_tell_iff`: the program can tell from the tokens of the answers that come in which requests
  were answered, exactly when different requests have different tokens and nobody else can use one of
  them.

## A world that helps

* `same_token_once`, `keyed_exactly_once`: if the world performs each token once, then calling again
  under the same token gives exactly one effect after every history, with no mark. All that must
  survive is the token: by `once_iff_same_token` the token after the restart has to be the one before
  it, so it is on record before the call or computed from the request.
* `asked_exactly_once`: if the world can be asked whether it has performed the token, and nothing is
  still on its way to it, exactly one effect is possible as well.

## Neighbours

`Timing.TimeoutUnknown` has the other half: there the caller lives on and waits, and the callee may
have stopped; here it is the caller that stops. `Coordination.Deduplication` runs many activities
under the rule that what is unknown is never done again. That the last message of an exchange leaves
its sender in doubt is the coordinated attack (`Coordination.CoordinatedAttack`). Writing the
intention down before acting is write-ahead logging. For remote calls Birrell and Nelson
(*Implementing remote procedure calls*, 1984) chose the same two outcomes: the call returned, and then
it was made precisely once, or it did not, and then it was made once or not at all and the caller is
not told which; Erlang's `erpc` says of a lost connection that the function may or may not be
applied. Sending a key with a request, so that a repeated one is recognised, is the `Idempotency-Key`
header field of the IETF draft of that name.

## Scope

One request at a time in one program, durable writes that are atomic and survive, and a world that
performs a call or not. Torn writes are in `Protocols.Mail.Custody`.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Coordination.CrashAmbiguity

open Mettapedia.GSLT.Timing.TimeoutUnknown (Verdict)

universe u v w x

/-- One step of a program: a durable write, or a call that carries a token and that the world performs
or does not. -/
inductive Step (D : Type u) (T : Type v) where
  | write (change : D → D)
  | call (token : T) (performed : Bool)

section Histories

variable {D : Type u} {T : Type v}

/-- What the durable writes of a history leave of a record. -/
def record : D → List (Step D T) → D
  | d, [] => d
  | d, .write change :: rest => record (change d) rest
  | d, .call _ _ :: rest => record d rest

/-- The tokens of the calls that the world has performed, in order. -/
def performed : List (Step D T) → List T
  | [] => []
  | .write _ :: rest => performed rest
  | .call token true :: rest => token :: performed rest
  | .call _ false :: rest => performed rest

/-- How often the world has done it. -/
def effects (h : List (Step D T)) : ℕ := (performed h).length

theorem record_append (d : D) (h k : List (Step D T)) :
    record d (h ++ k) = record (record d h) k := by
  induction h generalizing d with
  | nil => rfl
  | cons step h ih => cases step <;> exact ih _

theorem performed_append (h k : List (Step D T)) :
    performed (h ++ k) = performed h ++ performed k := by
  induction h with
  | nil => rfl
  | cons step h ih =>
      cases step with
      | write change => exact ih
      | call token done => cases done <;> simp [performed, ih]

theorem effects_append (h k : List (Step D T)) : effects (h ++ k) = effects h + effects k := by
  simp [effects, performed_append]

/-- How often the world has done it in the end, if the program crashed after `h` and then did what
`resume` makes of the record that it found. -/
def settled (start : D) (resume : D → List (Step D T)) (h : List (Step D T)) : ℕ :=
  effects (h ++ resume (record start h))

/-! ## Two histories that look the same -/

/-- **The crash just before a call and the crash just after it leave the same record.** -/
theorem record_called (start : D) (h : List (Step D T)) (token : T) (done : Bool) :
    record start (h ++ [.call token done]) = record start h := by
  rw [record_append]; rfl

variable (start : D) (resume : D → List (Step D T)) (h : List (Step D T)) (token : T)

theorem settled_called :
    settled start resume (h ++ [.call token true]) = settled start resume h + 1 := by
  simp only [settled, record_called, effects_append]
  simp only [effects, performed, List.length_cons, List.length_nil]
  omega

/-- **No rule is right after both**: whatever the program does after a restart, it is not the case that
the thing has been done exactly once both when the crash came just before the call and when it came
just after. -/
theorem no_exactly_once :
    ¬ (settled start resume h = 1 ∧ settled start resume (h ++ [.call token true]) = 1) := by
  rw [settled_called]
  omega

/-- **Every rule repeats or gives up**: after the crash behind the call the thing is done at least
twice, or after the crash before the call it is never done. -/
theorem repeats_or_gives_up :
    2 ≤ settled start resume (h ++ [.call token true]) ∨ settled start resume h = 0 := by
  rw [settled_called]
  omega

/-- A verdict on whether the thing was done is honest about a history. -/
def Honest (verdict : Verdict) (h : List (Step D T)) : Prop :=
  (verdict = .done → effects h ≠ 0) ∧ (verdict = .notDone → effects h = 0)

/-- **Only "unknown" is honest about both.** -/
theorem only_unknown {verdict : D → Verdict} (fresh : effects h = 0)
    (before : Honest (verdict (record start h)) h)
    (after : Honest (verdict (record start (h ++ [.call token true]))) (h ++ [.call token true])) :
    verdict (record start h) = .unknown := by
  rw [record_called] at after
  cases said : verdict (record start h) with
  | done => exact absurd fresh (before.1 said)
  | notDone =>
      have impossible := after.2 said
      simp [effects, performed_append, performed] at impossible
  | unknown => rfl

/-! ## The mark before the call -/

end Histories

/-- A program that has something done outside: its record before the first step, and what it can have
done when it crashes. A crash can come anywhere. -/
structure Program (D : Type u) (T : Type v) where
  start : D
  histories : Set (List (Step D T))
  anywhere : ∀ h k, h ++ k ∈ histories → h ∈ histories

namespace Program

variable {D : Type u} {T : Type v} (P : Program D T) {resume : D → List (Step D T)}
  {before : List (Step D T)} {token : T}

/-- **What must be told apart.** If the thing is never done twice, then the record just before the call
differs from every record at which the program calls again. -/
theorem separates (once : ∀ h ∈ P.histories, settled P.start resume h ≤ 1)
    (reaches : before ++ [.call token true] ∈ P.histories) {idle : List (Step D T)}
    (resumes : effects (resume (record P.start idle)) ≠ 0) :
    record P.start before ≠ record P.start idle := by
  intro same
  have twice := once _ reaches
  rw [settled_called, settled, effects_append, same] at twice
  omega

/-- **The mark is necessary.** A program that never has the thing done twice, and has it done after a
crash before its first step, has changed its record before the call. -/
theorem mark_necessary (once : ∀ h ∈ P.histories, settled P.start resume h ≤ 1)
    (reaches : before ++ [.call token true] ∈ P.histories)
    (resumes : settled P.start resume [] ≠ 0) : record P.start before ≠ P.start :=
  P.separates once reaches (idle := []) resumes

/-- **Without a mark, never to repeat is to give up**: a request of which nothing had been done is then
never made after a restart. -/
theorem unmarked_gives_up (once : ∀ h ∈ P.histories, settled P.start resume h ≤ 1)
    (reaches : before ++ [.call token true] ∈ P.histories)
    (unmarked : record P.start before = P.start) : settled P.start resume [] = 0 := by
  by_contra resumes
  exact P.mark_necessary once reaches resumes unmarked

end Program

/-! ## A mark, a call, and an outcome in the place of the mark -/

section Marked

variable {T : Type v} {A : Type w}

/-- What the record holds of a request. -/
inductive Entry (A : Type w) where
  | absent
  | begun
  | answered (answer : A)
  | refused

/-- Write down an entry in the place of the one that is there. -/
def note (entry : Entry A) : Step (Entry A) T := .write fun _ => entry

/-- The histories of the program that writes a mark, calls, and writes the outcome in its place. The
world performs the call and answers, or refuses it and says so; or it says nothing. -/
inductive Marked (token : T) : List (Step (Entry A) T) → Prop
  | nothing : Marked token []
  | begun : Marked token [note .begun]
  | called (done : Bool) : Marked token [note .begun, .call token done]
  | answered (answer : A) :
      Marked token [note .begun, .call token true, note (.answered answer)]
  | refused : Marked token [note .begun, .call token false, note .refused]

theorem Marked.anywhere {token : T} : ∀ h k : List (Step (Entry A) T), Marked token (h ++ k) →
    Marked token h := by
  intro h k marked
  generalize whole : h ++ k = l at marked
  rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨_, _⟩⟩⟩⟩ <;> cases marked <;>
    simp only [List.nil_append, List.cons_append, List.cons.injEq, reduceCtorEq, and_false] at whole
  all_goals first
    | exact .nothing
    | (obtain ⟨rfl, -⟩ := whole; exact .begun)
    | (obtain ⟨rfl, rfl, -⟩ := whole; exact .called _)
    | (obtain ⟨rfl, rfl, rfl, -⟩ := whole; first | exact .answered _ | exact .refused)

/-- The program with the mark. -/
def marked (token : T) : Program (Entry A) T := ⟨.absent, {h | Marked token h}, Marked.anywhere⟩

/-- What it does after a restart: all of it, if nothing was begun or the world refused; nothing, if an
answer is there; and nothing either if there is a mark without an outcome. -/
def resumeMarked (token : T) (answer : A) : Entry A → List (Step (Entry A) T)
  | .absent | .refused => [note .begun, .call token true, note (.answered answer)]
  | .begun | .answered _ => []

/-- **At most once**, after every history of the program with the mark. -/
theorem marked_at_most_once (token : T) (answer : A) {h : List (Step (Entry A) T)}
    (marked : Marked token h) : settled .absent (resumeMarked token answer) h ≤ 1 := by
  cases marked with
  | called done => cases done <;> simp [settled, record, resumeMarked, effects, performed, note]
  | _ => simp [settled, record, resumeMarked, effects, performed, note]

/-- **Exactly once**, after every history but those with a mark and no outcome. -/
theorem marked_exactly_once (token : T) (answer : A) {h : List (Step (Entry A) T)}
    (marked : Marked token h) (settledEntry : record .absent h ≠ .begun) :
    settled .absent (resumeMarked token answer) h = 1 := by
  cases marked with
  | begun => exact absurd rfl settledEntry
  | called done => exact absurd rfl settledEntry
  | _ => simp [settled, record, resumeMarked, effects, performed, note]

/-- The lives of a program, one after the other. Each does what the program does from the record that
the one before has left, up to its own crash. -/
inductive Lives (token : T) : Entry A → List (Step (Entry A) T) → Prop
  | none (entry : Entry A) : Lives token entry []
  | fresh {h later : List (Step (Entry A) T)} : Marked token h →
      Lives token (record .absent h) later → Lives token .absent (h ++ later)
  | again {h later : List (Step (Entry A) T)} : Marked token h → h ≠ [] →
      Lives token (record .refused h) later → Lives token .refused (h ++ later)

theorem lives_effects {token : T} {entry : Entry A} {h : List (Step (Entry A) T)}
    (lives : Lives token entry h) :
    effects h ≤ match entry with | .absent | .refused => 1 | .begun | .answered _ => 0 := by
  induction lives with
  | none entry => cases entry <;> simp [effects, performed]
  | fresh marked _ ih =>
      rw [effects_append]
      cases marked with
      | called done => cases done <;> simp_all [record, effects, performed, note]
      | _ => simp_all [record, effects, performed, note]
  | again marked _ _ ih =>
      rw [effects_append]
      cases marked with
      | called done => cases done <;> simp_all [record, effects, performed, note]
      | _ => simp_all [record, effects, performed, note]

/-- **At most once, however often the program crashes and restarts.** -/
theorem lives_at_most_once {token : T} {entry : Entry A} {h : List (Step (Entry A) T)}
    (lives : Lives token entry h) : effects h ≤ 1 :=
  (lives_effects lives).trans (by cases entry <;> simp)

/-! ## Three outcomes -/

/-- What the record says of a marked request. -/
def verdict : Entry A → Verdict
  | .absent | .refused => .notDone
  | .begun => .unknown
  | .answered _ => .done

/-- **It is honest.** -/
theorem verdict_honest {token : T} {h : List (Step (Entry A) T)} (marked : Marked token h) :
    Honest (verdict (record .absent h)) h := by
  cases marked <;> simp [Honest, verdict, record, effects, performed, note]

/-- **It says all that can be said**: every honest rule says the same or "unknown". -/
theorem verdict_best {token : T} {rule : Entry A → Verdict}
    (honest : ∀ h, Marked token h → Honest (rule (record .absent h)) h)
    {h : List (Step (Entry A) T)} (marked : Marked token h) :
    rule (record .absent h) = .unknown ∨ rule (record .absent h) = verdict (record .absent h) := by
  have atMark : rule .begun = .unknown :=
    only_unknown (verdict := rule) .absent [note .begun] token (by simp [effects, performed, note])
      (honest _ .begun) (honest _ (.called true))
  cases marked with
  | begun => exact .inl atMark
  | called done => exact .inl atMark
  | nothing =>
      have := honest [] .nothing
      revert this
      cases said : rule (record .absent ([] : List (Step (Entry A) T))) <;>
        simp_all [Honest, verdict, record, effects, performed]
  | answered answer =>
      have := honest _ (.answered (token := token) answer)
      revert this
      cases said : rule (record .absent [note .begun, .call token true, note (.answered answer)]) <;>
        simp_all [Honest, verdict, record, effects, performed, note]
  | refused =>
      have := honest _ (.refused (A := A) (token := token))
      revert this
      cases said : rule (record .absent [note .begun, .call token false, note .refused]) <;>
        simp_all [Honest, verdict, record, effects, performed, note]

/-- **Three values are needed.** Whatever is kept of the outcome, if the best verdict can be read from
it after every history, it takes three different values. -/
theorem three_values [Nonempty A] {O : Type x} (token : T) (out : Entry A → O) (read : O → Verdict)
    (best : ∀ h : List (Step (Entry A) T), Marked token h →
      read (out (record .absent h)) = verdict (record .absent h)) :
    ∃ value : Verdict → O, Function.Injective value := by
  obtain ⟨answer⟩ := ‹Nonempty A›
  have notDone := best [] .nothing
  have unknown := best _ .begun
  have done := best _ (.answered answer)
  simp only [record, note, verdict] at notDone unknown done
  refine ⟨fun
    | .done => out (.answered answer)
    | .notDone => out .absent
    | .unknown => out .begun, fun first second same => ?_⟩
  have readSame := congrArg read same
  cases first <;> cases second <;> simp_all

/-- **"Failed" is not enough.** If a refusal and a missing answer are kept as the same outcome, then
every rule has the thing done twice after a call that was performed and not answered, or gives it up
after a plain refusal. -/
theorem fail_is_not_enough {O : Type x} (token : T) {out : Entry A → O}
    (lumped : out .begun = out .refused) (next : O → List (Step (Entry A) T)) :
    2 ≤ settled .absent (next ∘ out) [note .begun, .call token true] ∨
      settled .absent (next ∘ out) [note .begun, .call token false, note .refused] = 0 := by
  simp only [settled, record, note, Function.comp_apply, lumped, effects, List.cons_append,
    List.nil_append, performed, List.length_cons]
  omega

end Marked

/-! ## The token -/

/-- **Which requests were answered can be told from the tokens of the answers**, whatever others send,
exactly when different requests have different tokens and no token of a request can be used by
others. -/
theorem tokens_tell_iff {R : Type u} {T : Type v} (token : R → T) (others : Set T) :
    (∃ read : Set T → Set R, ∀ (answered : Set R) (foreign : Set T), foreign ⊆ others →
        read (token '' answered ∪ foreign) = answered) ↔
      Function.Injective token ∧ ∀ r, token r ∉ others := by
  constructor
  · rintro ⟨read, tells⟩
    constructor
    · intro r r' same
      have one := tells {r} ∅ (Set.empty_subset _)
      have other := tells {r'} ∅ (Set.empty_subset _)
      rw [Set.image_singleton] at one other
      rw [same, other] at one
      exact (Set.singleton_eq_singleton_iff.mp one).symm
    · intro r usable
      have mine := tells {r} ∅ (Set.empty_subset _)
      have theirs := tells ∅ {token r} (Set.singleton_subset_iff.mpr usable)
      rw [Set.image_singleton, Set.union_empty] at mine
      rw [Set.image_empty, Set.empty_union, mine] at theirs
      exact Set.singleton_ne_empty r theirs
  · rintro ⟨injective, unusable⟩
    refine ⟨fun seen => {r | token r ∈ seen}, fun answered foreign within => ?_⟩
    ext r
    constructor
    · rintro (⟨r', member, same⟩ | member)
      · exact injective same ▸ member
      · exact absurd (within member) (unusable r)
    · exact fun member => Or.inl ⟨r, member, rfl⟩

/-! ## A world that helps -/

section Help

variable {D : Type u} {T : Type v} [DecidableEq T]

/-- How often it is done by a world that performs each token once. -/
def effectsOnce (h : List (Step D T)) : ℕ := (performed h).toFinset.card

/-- **Again under the same token**: whatever was performed before was performed under this token, so
after one more call it has been done exactly once. -/
theorem same_token_once {h : List (Step D T)} {token : T} (uses : ∀ t ∈ performed h, t = token) :
    effectsOnce (h ++ [.call token true]) = 1 := by
  rw [effectsOnce, performed_append]
  refine Finset.card_eq_one.mpr ⟨token, ?_⟩
  ext t
  simp only [performed, List.mem_toFinset, List.mem_append, List.mem_singleton, Finset.mem_singleton]
  exact ⟨fun member => member.elim (uses t) id, Or.inr⟩

/-- **The token alone is enough.** If all calls of a program carry one token, and `tokenOf` finds it in
every record that the program can leave, then calling again after every restart has the thing done
exactly once, after every history. The record need not have changed at all: `tokenOf` may compute the
token from the request. -/
theorem keyed_exactly_once (P : Program D T) {token : T}
    (uses : ∀ h ∈ P.histories, ∀ t ∈ performed h, t = token) {tokenOf : D → T}
    (finds : ∀ h ∈ P.histories, tokenOf (record P.start h) = token) {h : List (Step D T)}
    (possible : h ∈ P.histories) :
    effectsOnce (h ++ [.call (tokenOf (record P.start h)) true]) = 1 := by
  rw [finds h possible]
  exact same_token_once (uses h possible)

/-- **It must be the same token.** After a call that was performed, calling again under a token leaves
one effect exactly when it is the token of the first call. -/
theorem once_iff_same_token {h : List (Step D T)} (fresh : performed h = []) (first second : T) :
    effectsOnce (h ++ [.call first true] ++ [.call second true]) = 1 ↔ second = first := by
  have both : performed (h ++ [.call first true] ++ [.call second true]) = [first, second] := by
    simp [performed_append, fresh, performed]
  rw [effectsOnce, both, List.toFinset_cons, List.toFinset_cons, List.toFinset_nil,
    Finset.card_eq_one]
  constructor
  · rintro ⟨only, same⟩
    have one : first ∈ ({only} : Finset T) := by rw [← same]; simp
    have two : second ∈ ({only} : Finset T) := by rw [← same]; simp
    rw [Finset.mem_singleton] at one two
    rw [one, two]
  · rintro rfl
    exact ⟨second, by simp⟩

/-- **A world that can be asked**: if it says truly whether it has performed the token, and no call is
still on its way, then calling again exactly when it has not leaves one effect after every history in
which there was at most one. -/
theorem asked_exactly_once {h : List (Step D T)} {token : T} (uses : ∀ t ∈ performed h, t = token)
    (atMost : effects h ≤ 1) :
    effects (h ++ if token ∈ performed h then [] else [.call token true]) = 1 := by
  rw [effects_append]
  split_ifs with there
  · have some : 0 < effects h := List.length_pos_of_mem there
    simp only [effects, performed, List.length_nil] at some atMost ⊢
    omega
  · have none : performed h = [] := by
      rcases listed : performed h with _ | ⟨t, rest⟩
      · rfl
      · have inside : t ∈ performed h := by rw [listed]; exact List.mem_cons_self
        exact absurd (uses t inside ▸ inside) there
    simp [effects, none, performed]

end Help

/-! ## Controls -/

namespace Controls

/-- A program without a mark: it calls and then writes the answer down. -/
def unmarked : Program (Option ℕ) Unit where
  start := none
  histories := {[], [.call () true], [.call () true, .write fun _ => some 7]}
  anywhere := by
    intro h k whole
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at whole ⊢
    rcases h with _ | ⟨x, _ | ⟨y, _ | ⟨_, _⟩⟩⟩
    · exact .inl rfl
    · simp only [List.cons_append, List.nil_append, List.cons.injEq, reduceCtorEq, false_or] at whole
      rcases whole with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> exact .inr (.inl rfl)
    · simp_all
    · simp_all

/-- Calling again whenever no answer is on record does it twice after a crash behind the call. -/
theorem unmarked_repeats :
    settled unmarked.start (fun d => if d.isNone then [.call () true] else []) [.call () true] = 2 := by
  decide

/-- Never calling again gives up the request that nobody began. -/
theorem unmarked_gives_up :
    settled unmarked.start (fun _ => []) ([] : List (Step (Option ℕ) Unit)) = 0 := by decide

/-- **A mark written after the call is no mark**: the crash between the two is the crash without a
record. -/
theorem mark_after_call_repeats :
    settled false (fun d => if d then [] else [.call () true]) [.call () true] = 2 ∧
      settled false (fun d => if d then [] else [.call () true])
        [.call () true, .write fun _ => true] = 1 := by
  decide

/-- **The outcome replaces the mark in one write.** If the mark is taken away first and the outcome
written next, a crash between the two leaves the record of a request that nobody began, and it is made
again. -/
theorem unmark_first_repeats :
    settled (Entry.absent : Entry ℕ) (resumeMarked () 7)
      [note .begun, .call () true, note .absent] = 2 := by
  simp [settled, record, resumeMarked, effects, performed, note]

/-- With the mark: after a crash between the mark and the call the thing is given up, and the record says
"unknown" and not "failed". -/
theorem marked_window :
    settled (Entry.absent : Entry ℕ) (resumeMarked () 7) [note .begun] = 0 ∧
      verdict (record (Entry.absent : Entry ℕ) ([note .begun] : List (Step (Entry ℕ) Unit))) =
        .unknown := by
  constructor
  · simp [settled, record, resumeMarked, effects, performed, note]
  · rfl

/-- A fresh token after the restart: a world that performs each token once does it twice. -/
theorem fresh_token_twice :
    effectsOnce ([.call 0 true] ++ [.call 1 true] : List (Step Unit ℕ)) = 2 := by decide

/-- The same token after the restart: once. -/
theorem same_token : effectsOnce ([.call 0 true] ++ [.call 0 true] : List (Step Unit ℕ)) = 1 := by
  decide

/-- Asked too early: the first call is still on its way when the world says that it has performed
nothing, and arrives after the second. -/
theorem asked_too_early :
    let answered : Bool := decide (() ∈ performed ([] : List (Step Unit Unit)))
    effects ((if answered then [] else [.call () true]) ++ [.call () true] : List (Step Unit Unit)) =
      2 := by
  decide

/-- Two requests with one token: the answer to one of them is taken for the answer to the other. -/
theorem shared_token : ¬ ∃ read : Set Unit → Set Bool, ∀ (answered : Set Bool) (foreign : Set Unit),
    foreign ⊆ ∅ → read ((fun _ => ()) '' answered ∪ foreign) = answered := by
  intro tells
  exact absurd ((tokens_tell_iff _ _).mp tells).1 fun injective =>
    Bool.false_ne_true (injective rfl)

/-- A token that others can use: an answer that nobody gave is believed. -/
theorem forgeable_token : ¬ ∃ read : Set ℕ → Set ℕ, ∀ (answered : Set ℕ) (foreign : Set ℕ),
    foreign ⊆ {0} → read (id '' answered ∪ foreign) = answered := by
  intro tells
  exact ((tokens_tell_iff _ _).mp tells).2 0 rfl

end Controls

end Mettapedia.GSLT.Coordination.CrashAmbiguity
