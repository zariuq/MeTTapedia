module

public import Mettapedia.Languages.MeTTa.Relay.Handler

/-!
# Recording and checking a path through a dependent program

An ordinary server can have several answer occurrences. A tape records
branch choices and the dependent verdict actually obtained for each
request. The pure replay procedure has no server argument. Successful
replay checks coherence with the program, not authenticity of the tape.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Journal

open Mettapedia.Languages.MeTTa.Relay.Handler

inductive Event {Q : Type} (R : Q → Type) where
  | left
  | right
  | saw (q : Q) (v : Verdict (R q))

variable {Q A : Type} {R : Q → Type}

abbrev Tape (R : Q → Type) := List (Event R)
abbrev Outcome (A : Type) := Option (Verdict A)
abbrev Path (R : Q → Type) (A : Type) := Tape R × Outcome A

def mark (e : Event R) (row : Path R A) : Path R A := (e :: row.1, row.2)

def finish (v : Outcome A) : Tape R → Option (Outcome A)
  | [] => some v
  | _ :: _ => none

/-- None is malformed or incomplete replay. Some none is a program
branch that actually ran to failure. -/
def replay [DecidableEq Q] : Program Q R A → Tape R → Option (Outcome A)
  | .ret x, es => finish (some (.ok x)) es
  | .fail, es => finish none es
  | .choose p _, .left :: es => replay p es
  | .choose _ p, .right :: es => replay p es
  | .ask q k, .saw a v :: es =>
    if h : a = q then
      match (h ▸ v : Verdict (R q)) with
      | .ok r => replay (k r) es
      | .bad => finish (some .bad) es
      | .waiting => finish (some .waiting) es
    else none
  | _, _ => none

def paths (s : Server R) : Program Q R A → Multiset (Path R A)
  | .ret x => {([], some (.ok x))}
  | .fail => {([], none)}
  | .choose p q => (paths s p).map (mark .left) + (paths s q).map (mark .right)
  | .ask q k => (s q).bind fun v =>
      (match v with
       | .ok r => paths s (k r)
       | .bad => {([], some (Verdict.bad : Verdict A))}
       | .waiting => {([], some (Verdict.waiting : Verdict A))}).map (mark (.saw q v))

def hides : Path R A → Multiset (Verdict A)
  | (_, none) => 0
  | (_, some v) => {v}

theorem hide_mark (e : Event R) (rows : Multiset (Path R A)) :
    (rows.map (mark e)).bind hides = rows.bind hides := by
  rw [Multiset.bind_map]
  apply Multiset.bind_congr
  rintro ⟨es, _ | v⟩ _
  · rfl
  · rfl

/-- Journalling does not change the unordered multiset of verdicts,
including repeated identical answers. Failed branches contribute no verdict. -/
theorem forget (s : Server R) (p : Program Q R A) :
    (paths s p).bind hides = observe s p := by
  induction p with
  | ret | fail => simp [paths, observe, hides]
  | choose p q ip iq =>
    rw [paths, Multiset.add_bind, hide_mark, hide_mark, ip, iq, observe]
  | ask q k ih =>
    rw [paths, Multiset.bind_assoc, observe]
    apply Multiset.bind_congr
    intro v _
    rw [hide_mark]
    cases v with
    | ok x => exact ih x
    | bad | waiting => simp [dispatch, hides]

def supported (s : Server R) : Event R → Prop
  | .left | .right => True
  | .saw q v => v ∈ s q

theorem mem_mark (e : Event R) (rows : Multiset (Path R A)) (es : Tape R)
    (out : Outcome A) :
    (es, out) ∈ rows.map (mark e) ↔ ∃ tail, es = e :: tail ∧ (tail, out) ∈ rows := by
  rw [Multiset.mem_map]
  constructor
  · rintro ⟨⟨xs, v⟩, h, hh⟩
    change (e :: xs, v) = (es, out) at hh
    cases hh
    exact ⟨xs, rfl, h⟩
  · rintro ⟨xs, rfl, h⟩
    exact ⟨_, h, rfl⟩

theorem exact_replay [DecidableEq Q] (s : Server R) (p : Program Q R A)
    (es : Tape R) (out : Outcome A) :
    (es, out) ∈ paths s p ↔ replay p es = some out ∧ ∀ e ∈ es, supported s e := by
  induction p generalizing es with
  | ret | fail => cases es <;> simp [paths, replay, finish, eq_comm]
  | choose p q ip iq =>
    rw [paths, Multiset.mem_add, mem_mark, mem_mark]
    cases es with
    | nil => simp [replay]
    | cons e tail =>
      cases e <;> simp [replay, supported, ip, iq]
  | ask q k ih =>
    simp only [paths, Multiset.mem_bind, mem_mark]
    cases es with
    | nil => simp [replay]
    | cons e tail =>
      cases e with
      | left | right => simp [replay]
      | saw a v =>
        by_cases same : a = q
        · subst a
          cases v with
          | ok x => simp [replay, supported, ih, and_left_comm, and_comm, and_assoc]
          | bad | waiting =>
            cases tail <;> simp [replay, finish, supported, and_comm, eq_comm]
        · simp [replay, same]

theorem prefix_free [DecidableEq Q] (p : Program Q R A) (es more : Tape R)
    (out : Outcome A) (success : replay p es = some out) (extra : more ≠ []) :
    replay p (es ++ more) = none := by
  induction p generalizing es with
  | ret | fail => cases es <;> cases more <;> simp_all [replay, finish]
  | choose p q ip iq =>
    cases es with
    | nil => simp [replay] at success
    | cons e tail =>
      cases e <;> simp only [replay, List.cons_append] at *
      · exact ip _ success
      · exact iq _ success
  | ask q k ih =>
    cases es with
    | nil => simp [replay] at success
    | cons e tail =>
      cases e with
      | left | right => simp [replay] at success
      | saw a v =>
        by_cases same : a = q
        · subst a
          cases v with
          | ok x =>
            simp only [replay, List.cons_append, ↓reduceDIte] at success ⊢
            exact ih x _ success
          | bad | waiting => cases tail <;> cases more <;> simp_all [replay, finish]
        · simp [replay, same] at success

/-- A well-typed reply can be simulated without having been offered. -/
theorem synthetic :
    let p : Program ℕ Evidence (Evidence 1) := .ask 1 .ret
    let es : Tape Evidence := [.saw 1 (.ok ⟨1, Nat.lt_succ_self _⟩)]
    let out : Outcome (Evidence 1) := some (.ok ⟨1, Nat.lt_succ_self _⟩)
    replay p es = some out ∧ (es, out) ∉ paths earliest p := by
  dsimp only
  constructor
  · rfl
  · rw [exact_replay]
    simp [supported, earliest]
    intro _ eq
    exact Nat.one_ne_zero (congrArg (fun x : Evidence 1 => Fin.val x) (Verdict.ok.inj eq))

end Mettapedia.Languages.MeTTa.Relay.Journal
