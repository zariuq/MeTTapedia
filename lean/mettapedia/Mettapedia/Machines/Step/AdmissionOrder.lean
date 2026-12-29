module

public import Mettapedia.Machines.SpeculativePublication

/-!
# A smaller first attempt before an expensive diagnostic

Two searches on the same initial world can supply evidence. The first
may return a candidate or a checked refusal. The other can only explain
failure. It may be arbitrarily more expensive to separate two terms than
to check the submitted conversion. A successful small trial is final.
Only after a cut can the other search precede the full trial.

An absent candidate, a checked refusal and an unfinished search give
different observations. In particular we make no completeness assumption
on either search. The publication operation is shared with the coordinator
of speculative work. Interruptions retain their original priority.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.Step.AdmissionOrder

open ReadOnlyQuery
open SpeculativePublication (Accept Job Issue invoke)

variable {K V A C R S Q O : Type}

def attempt (memory : K → V) (budget : Nat) (program : Program K V A) : Option A :=
  match (pausePrefix memory budget program).2 with
  | .pure a => some a
  | .read .. => none

/-- Cost is counted in elementary reads, including absent reads. -/
theorem attempt_eq (m : K → V) (n : Nat) (p : Program K V A) :
    attempt m n p = if (run m p).reads.length ≤ n then some (run m p).answer else none := by
  induction n generalizing p with
  | zero => cases p <;> simp [attempt, pausePrefix, run]
  | succ n ih =>
    cases p with
    | pure => simp [attempt, pausePrefix, run]
    | read k next =>
      change attempt m n (next (m k)) = _
      simpa only [run, List.length_cons, Nat.succ_le_succ_iff] using ih (next (m k))

theorem attempt_sound {m : K → V} {n : Nat} {p : Program K V A} {a : A}
    (found : attempt m n p = some a) : (run m p).answer = a := by
  rw [attempt_eq] at found
  split at found
  · exact Option.some.inj found
  · contradiction

theorem attempt_stable {m : K → V} {n b : Nat} {p : Program K V A} {a : A}
    (found : attempt m n p = some a) (more : n ≤ b) : attempt m b p = some a := by
  rw [attempt_eq] at found ⊢
  split at found
  · rename_i enough
    rwa [ite_eq_left (Nat.le_trans enough more)]
  · contradiction

/-- A published answer from a frozen world can be reused only with
the old reads preserved under the same query. -/
theorem attempt_reuse {m t : K → V} {n : Nat} {p : Program K V A} {a : A}
    (found : attempt m n p = some a) (same : Agrees t (pausePrefix m n p).1) :
    (run t p).answer = a := by
  have h := (resumed_eq_fresh_of_prefix_agrees m t n p same).1
  unfold attempt at found
  cases e : (pausePrefix m n p).2 with
  | pure v =>
    rw [e] at h found
    exact h.symm.trans (Option.some.inj found)
  | read k tail => rw [e] at found; contradiction

inductive Verdict (C R : Type) where
  | established (evidence : Except R C)
  | undecided
  | exhausted

inductive Phase where
  | trial
  | diagnostic
  | full
  deriving DecidableEq

structure Record (C R : Type) where
  outcome : Verdict C R
  order : List Phase

abbrev Search (K V C R : Type) := Program K V (Option (Except R C))
abbrev Explain (K V R : Type) := Program K V (Option R)

/-- An exhausted search is never a proof of failure. -/
def resolve (answer : Option (Option (Except R C))) (why : Option (Option R)) : Verdict C R :=
  match answer, why with
  | some (some proof), _ => .established proof
  | _, some (some reason) => .established (.error reason)
  | some none, some none => .undecided
  | _, _ => .exhausted

def schedule (m : K → V) (cap budget : Nat) (p : Search K V C R) (q : Explain K V R) : Record C R :=
  match attempt m (min cap budget) p with
  | some (some proof) => ⟨.established proof, [.trial]⟩
  | some none => ⟨resolve (some none) (attempt m budget q), [.trial,.diagnostic]⟩
  | none =>
    match attempt m budget q with
    | some (some why) => ⟨.established (.error why), [.trial,.diagnostic]⟩
    | other => ⟨resolve (attempt m budget p) other, [.trial,.diagnostic,.full]⟩

variable {m : K → V} {cap budget : Nat} {p : Search K V C R} {q : Explain K V R}

/-- The command that succeeds on its first attempt neither consults
a diagnostic nor repeats the successful work. -/
theorem first_only {e : Except R C} (h : attempt m (min cap budget) p = some (some e)) :
    schedule m cap budget p q = ⟨.established e, [.trial]⟩ := by
  simp [schedule, h]

theorem repeats_only_after_cut (later : Phase.full ∈ (schedule m cap budget p q).order) :
    min cap budget < (run m p).reads.length ∧
      ¬ ∃ r, attempt m budget q = some (some r) := by
  unfold schedule at later
  split at later
  · simp at later
  · simp at later
  · rename_i short
    rw [attempt_eq] at short
    have lack : min cap budget < (run m p).reads.length := by
      split at short
      · contradiction
      · omega
    refine ⟨lack, ?_⟩
    rintro ⟨r, hr⟩
    simp [hr] at later

private theorem from_primary {ticket : C} {a : Option (Option (Except R C))} {b : Option (Option R)}
    (ok : resolve a b = .established (.ok ticket)) : a = some (some (.ok ticket)) := by
  unfold resolve at ok
  split at ok <;> cases ok
  rfl

/-- No prediction or failed comparison alone can create a candidate. -/
theorem primary {ticket : C} (ok : (schedule m cap budget p q).outcome = .established (.ok ticket)) :
    attempt m budget p = some (some (.ok ticket)) := by
  unfold schedule at ok
  split at ok
  · rename_i read
    cases ok
    exact attempt_stable read (Nat.min_le_right _ _)
  · exact nomatch from_primary ok
  · split at ok
    · cases ok
    · exact from_primary ok

private theorem from_either {r : R} {a : Option (Option (Except R C))} {b : Option (Option R)}
    (no : resolve a b = .established (.error r)) :
    a = some (some (.error r)) ∨ b = some (some r) := by
  unfold resolve at no
  split at no <;> cases no <;> simp

/-- Every rejection retains its independent justification. -/
theorem refusal {r : R} (no : (schedule m cap budget p q).outcome = .established (.error r)) :
    (run m p).answer = some (.error r) ∨ (run m q).answer = some r := by
  unfold schedule at no
  split at no
  · rename_i read
    cases no
    exact .inl (attempt_sound read)
  · exact .inr (attempt_sound ((from_either no).resolve_left (by simp)))
  · split at no
    · rename_i found
      cases no
      exact .inr (attempt_sound found)
    · exact (from_either no).imp attempt_sound attempt_sound

/-- Answer order cannot change a completed result when the two
observations are compatible. Compatibility includes the reason when
the reason itself is part of the advertised answer. -/
theorem same_answer (compatible : ∀ a r, (run m p).answer = some a → (run m q).answer = some r →
      a = .error r) :
    (schedule m cap budget p q).outcome = resolve (attempt m budget p) (attempt m budget q) := by
  unfold schedule
  split
  · rename_i yes
    rw [attempt_stable yes (Nat.min_le_right _ _)]
    rfl
  · rename_i no
    rw [attempt_stable no (Nat.min_le_right _ _)]
  · split
    · rename_i why
      rw [why]
      cases hit : attempt m budget p with
      | none => rfl
      | some found =>
        cases found with
        | none => rfl
        | some a =>
          rw [compatible a _ (attempt_sound hit) (attempt_sound why)]
          rfl
    · rfl

/-- With an interrupt there is no publication. With a candidate there
is one application of the coordinator's publication operation. -/
def commit (publish : Accept S Q C O R) (s : S) (job : Job Q) (v : Verdict C R) :
    Option (Except (Issue R) (S × O)) :=
  match job.stopped with
  | some cause => some (.error (.unavailable cause))
  | none =>
    match v with
    | .established result => some (invoke publish s job result)
    | .exhausted => some (.error (.unavailable .exhausted))
    | .undecided => none

theorem published {publish : Accept S Q C O R} {s s' : S} {out : O} {job : Job Q}
    (done : commit publish s job (schedule m cap budget p q).outcome = some (.ok (s',out))) :
    job.stopped = none ∧ ∃ c, (run m p).answer = some (.ok c) ∧ publish s job.query c = .ok (s',out) := by
  unfold commit at done
  split at done
  · cases done
  · rename_i active
    split at done
    · rename_i result chosen
      cases result with
      | error => simp [invoke, active] at done
      | ok c => exact ⟨active,c,attempt_sound (primary chosen),by simpa [invoke,active] using done⟩
    · cases done
    · cases done

/-- Exact elementary reads on each attempt, including the final one. -/
theorem spent (m : K → V) (budget : Nat) (p : Program K V A) :
    (pausePrefix m budget p).1.length = min budget (run m p).reads.length := by
  induction budget generalizing p with
  | zero => simp [pausePrefix]
  | succ n ih =>
    cases p with
    | pure => simp [run, pausePrefix]
    | read k next =>
      simp only [run, pausePrefix, List.length_cons, ih]
      omega

def work (m : K → V) (cap budget : Nat) (p : Search K V C R) (q : Explain K V R) : Nat :=
  ((schedule m cap budget p q).order.map fun phase => match phase with
    | .trial => (pausePrefix m (min cap budget) p).1.length
    | .diagnostic => (pausePrefix m budget q).1.length
    | .full => (pausePrefix m budget p).1.length).sum

theorem bounded :
    work m cap budget p q ≤ min cap budget + budget + budget := by
  unfold work schedule
  split
  · simp [spent]
  · simp [spent]; omega
  · split <;> simp [spent] <;> omega

theorem cost_of_first {e : Except R C} (h : attempt m (min cap budget) p = some (some e)) :
    work m cap budget p q = (run m p).reads.length := by
  unfold work
  rw [first_only h]
  rw [attempt_eq] at h
  split at h
  · simp [spent, min_eq_right (by assumption : (run m p).reads.length ≤ min cap budget)]
  · contradiction

/-- Compile a cut into the program. A read beyond the allowance is
absent from the resulting path rather than executed speculatively. -/
def limited : Nat → Program K V A → Program K V (Option A)
  | _, .pure result => .pure (some result)
  | 0, .read .. => .pure none
  | n + 1, .read k next => .read k (fun v => limited n (next v))

theorem limited_exact (m : K → V) (budget : Nat) (p : Program K V A) :
    run m (limited budget p) =
      ⟨attempt m budget p, (pausePrefix m budget p).1⟩ := by
  induction budget generalizing p with
  | zero => cases p <;> rfl
  | succ n ih =>
    cases p with
    | pure => rfl
    | read k next =>
      rw [limited, run, ih]
      rfl

/-- A single adaptive program for all three phases. It records negative
answers from a diagnostic only when that diagnostic was actually used. -/
def planning (cap budget : Nat) (p : Search K V C R) (q : Explain K V R) :
    Program K V (Record C R) :=
  bind (limited (min cap budget) p) fun
  | some (some proof) => .pure ⟨.established proof, [.trial]⟩
  | some none => bind (limited budget q) fun why =>
      .pure ⟨resolve (some none) why, [.trial,.diagnostic]⟩
  | none => bind (limited budget q) fun
    | some (some why) => .pure ⟨.established (.error why), [.trial,.diagnostic]⟩
    | other => bind (limited budget p) fun answer =>
        .pure ⟨resolve answer other, [.trial,.diagnostic,.full]⟩

theorem planning_exact :
    (run m (planning cap budget p q)).answer = schedule m cap budget p q ∧
    (run m (planning cap budget p q)).reads.length = work m cap budget p q := by
  rcases early : attempt m (min cap budget) p with _ | (_ | proof) <;>
    rcases diagnostic : attempt m budget q with _ | (_ | reason) <;>
    simp [planning, run_bind, limited_exact, early, diagnostic, work, schedule, run]

theorem same_path (old now : K → V)
    (agree : Agrees now (run old (planning cap budget p q)).reads) :
    schedule now cap budget p q = schedule old cap budget p q ∧
    work now cap budget p q = work old cap budget p q := by
  rw [← planning_exact.1, ← planning_exact.1, ← planning_exact.2, ← planning_exact.2,
    run_eq_of_agrees _ _ _ agree]
  exact ⟨rfl,rfl⟩

/-- A stop from the surrounding executor takes precedence over evidence
which may already have arrived. -/
theorem stopped (publish : Accept S Q C O R) (s : S) (job : Job Q) (cause : SpeculativePublication.Halt)
    (ended : job.stopped = some cause) (verdict : Verdict C R) :
    commit publish s job verdict = some (.error (.unavailable cause)) := by
  simp [commit, ended]

namespace Examples

def lookup : Search Nat (Option Nat) Nat String :=
  .read 1 fun
    | none => .pure none
    | some key => .read key (fun payload => .pure (payload.map Except.ok))

def evidence : Explain Nat (Option Nat) String :=
  .read 1 fun
    | none => .pure (some "unknown key")
    | some _ => .pure none

def initial (key : Nat) : Option Nat := if key = 1 then some 2 else some 17

theorem ready :
    (schedule initial 2 9 lookup evidence).outcome = .established (.ok 17) ∧
    (schedule initial 2 9 lookup evidence).order = [.trial] ∧ work initial 2 9 lookup evidence = 2 := by
  exact ⟨rfl,rfl,rfl⟩

theorem incomplete_then_ready :
    (schedule initial 1 9 lookup evidence).outcome = .established (.ok 17) ∧
    (schedule initial 1 9 lookup evidence).order = [.trial,.diagnostic,.full] ∧
    work initial 1 9 lookup evidence = 4 := by
  exact ⟨rfl,rfl,rfl⟩

theorem stale_absence :
    let absent := fun _ : Nat => (none : Option Nat)
    (schedule absent 1 9 lookup evidence).outcome = .established (.error "unknown key") ∧
    ¬ Agrees initial (pausePrefix absent 1 lookup).1 := by
  intro absent
  refine ⟨rfl, ?_⟩
  intro h
  have wrong := h (1,none) (by simp [absent, pausePrefix, lookup])
  contradiction

theorem exhausted_is_inconclusive :
    (schedule initial 1 1 lookup evidence).outcome = .exhausted ∧
    (schedule (fun k => if k = 1 then some 2 else none) 1 9 lookup evidence).outcome = .undecided :=
  ⟨rfl,rfl⟩

/-- Removing compatibility changes even the sign, not just the order of work. -/
theorem inconsistent :
    let falseAlarm : Explain Nat (Option Nat) String := .pure (some "conflict")
    (schedule initial 1 9 lookup falseAlarm).outcome = .established (.error "conflict") ∧
    (schedule initial 2 9 lookup falseAlarm).outcome = .established (.ok 17) :=
  ⟨rfl,rfl⟩

/-- The extra dependency belongs to the branch that consulted the
diagnostic. A later negative-to-positive change matters precisely there. -/
theorem diagnostic_footprint :
    let why : Explain Nat (Option Nat) String := .read 3 fun v =>
      .pure (if v.isSome then some "changed" else none)
    let old := fun k => if k = 3 then none else initial k
    (run old (planning 2 9 lookup why)).reads = [(1,some 2),(2,some 17)] ∧
    (run old (planning 1 9 lookup why)).reads =
      [(1,some 2),(3,none),(1,some 2),(2,some 17)] ∧
    Agrees initial (run old (planning 2 9 lookup why)).reads ∧
    ¬ Agrees initial (run old (planning 1 9 lookup why)).reads := by
  intro why old
  have two : (run old (planning 2 9 lookup why)).reads = [(1,some 2),(2,some 17)] := rfl
  have one : (run old (planning 1 9 lookup why)).reads =
      [(1,some 2),(3,none),(1,some 2),(2,some 17)] := rfl
  rw [two,one]
  simp [Agrees,initial]

end Examples

end Mettapedia.Machines.Step.AdmissionOrder
