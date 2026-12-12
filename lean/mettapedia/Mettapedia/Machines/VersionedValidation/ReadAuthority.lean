module

public import Mathlib.Data.List.Basic

/-!
# Read authority of a retained call

The cut fixes a stamp for each source. Reply delivery checks the sources
that participated, including reads that returned no value. A newly
demanded source is checked against the same cut. A failed validation
persists when the continuation is offered more work.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.VersionedValidation.ReadAuthority

inductive Failure where
  | stale
  | unavailable
  deriving DecidableEq

variable {Source Stamp : Type}

def compare [DecidableEq Stamp] (saved active : Option Stamp) : Except Failure Unit :=
  match saved, active with
  | some a, some b => if a = b then .ok () else .error .stale
  | _, _ => .error .unavailable

theorem compare_ok_iff [DecidableEq Stamp] {saved active : Option Stamp} :
    compare saved active = .ok () ↔ ∃ stamp, saved = some stamp ∧ active = some stamp := by
  cases saved with
  | none => cases active <;> simp [compare]
  | some saved =>
    cases active with
    | none => simp [compare]
    | some active =>
      by_cases same : saved = active
      · subst active
        simp [compare]
      · simp [compare, same, Ne.symm same]

def check [DecidableEq Stamp] (cut live : Source → Option Stamp) :
    List Source → Except Failure Unit
  | [] => .ok ()
  | source :: used =>
    match compare (cut source) (live source) with
    | .ok _ => check cut live used
    | .error reason => .error reason

theorem check_ok_iff [DecidableEq Stamp] (cut live : Source → Option Stamp) (used : List Source) :
    check cut live used = .ok () ↔ ∀ source ∈ used, ∃ stamp,
      cut source = some stamp ∧ live source = some stamp := by
  induction used with
  | nil => simp [check]
  | cons source used ih =>
    cases verdict : compare (cut source) (live source) with
    | ok accepted =>
      cases accepted
      have stamped := compare_ok_iff.mp verdict
      simp [check, verdict, ih, stamped]
    | error reason =>
      have missing : ¬ ∃ stamp, cut source = some stamp ∧ live source = some stamp := by
        intro same
        have accepted := compare_ok_iff.mpr same
        simp [verdict] at accepted
      simp [check, verdict, missing]

theorem check_append_ok [DecidableEq Stamp] (cut live : Source → Option Stamp) (earlier later : List Source) :
    check cut live (earlier ++ later) = .ok () ↔
      check cut live earlier = .ok () ∧ check cut live later = .ok () := by
  simp only [check_ok_iff, List.mem_append]
  constructor
  · intro admits
    exact ⟨fun s h => admits s (.inl h), fun s h => admits s (.inr h)⟩
  · intro admits s present
    exact present.elim (admits.1 s) (admits.2 s)

def resume [DecidableEq Stamp] (previous : Except Failure Unit)
    (cut live : Source → Option Stamp) (used : List Source) : Except Failure Unit :=
  previous.bind fun _ => check cut live used

theorem resume_failure [DecidableEq Stamp] (reason : Failure)
    (cut live : Source → Option Stamp) (used : List Source) :
    resume (.error reason) cut live used = .error reason := rfl

inductive Query (Source Value Reply : Type) where
  | done (reply : Reply)
  | read (source : Source) (next : Value → Query Source Value Reply)

variable {Value Reply : Type}

def Query.observe (read : Source → Value) : Query Source Value Reply → Reply × List Source
  | .done reply => (reply, [])
  | .read source next =>
    let tail := (next (read source)).observe read
    (tail.1, source :: tail.2)

theorem Query.observe_congr_used (program : Query Source Value Reply) (before after : Source → Value) :
    (∀ source ∈ (program.observe before).2, after source = before source) →
      program.observe after = program.observe before := by
  induction program with
  | done reply => intro _; rfl
  | read source next ih =>
    intro same
    have head : after source = before source := same source (by simp [Query.observe])
    have tail := ih (before source) (fun s present => same s (by simp [Query.observe, present]))
    simp only [Query.observe, head, tail]

/-- It suffices to validate the footprint actually observed by the run.
This covers adaptive reads where the first value determines the next
source. The source interface supplies the law for its own stamps. -/
theorem observation_of_capture [DecidableEq Stamp] {World : Type} (program : Query Source Value Reply)
    (stamp : World → Source → Option Stamp) (read : World → Source → Value)
    (identifies : ∀ w v source token, stamp w source = some token → stamp v source = some token →
      read w source = read v source)
    (captured live : World)
    (qualified : check (stamp captured) (stamp live) (program.observe (read live)).2 = .ok ()) :
    program.observe (read live) = program.observe (read captured) := by
  symm
  apply program.observe_congr_used
  intro source used
  obtain ⟨token, saved, current⟩ :=
    (check_ok_iff (stamp captured) (stamp live) (program.observe (read live)).2).mp qualified source used
  exact identifies captured live source token saved current

inductive Sampled (readAt : Nat → Source → Value) :
    Query Source Value Reply → List (Nat × Source) → Reply → Prop where
  | done (reply : Reply) : Sampled readAt (.done reply) [] reply
  | read (time : Nat) (source : Source) (next : Value → Query Source Value Reply)
      {events : List (Nat × Source)} {reply : Reply} :
      Sampled readAt (next (readAt time source)) events reply →
      Sampled readAt (.read source next) ((time,source) :: events) reply

theorem Sampled.replay {readAt : Nat → Source → Value} {program : Query Source Value Reply}
    {events : List (Nat × Source)} {reply : Reply} (run : Sampled readAt program events reply)
    (input : Source → Value) :
    (∀ time source, (time,source) ∈ events → readAt time source = input source) →
      program.observe input = (reply, events.map Prod.snd) := by
  induction run with
  | done _ => intro _; rfl
  | read time source next _ ih =>
    intro same
    have head : readAt time source = input source := same time source (by simp)
    have tail := ih (fun t s present => same t s (by simp [present]))
    simp only [Query.observe, ← head, tail, List.map_cons]

/-- Providers can be stamped and revalidated at different times. If a stamp
is valid at both endpoints, the non-reuse law keeps it valid throughout
the interval. Every observed value then reads back at the common cut. -/
theorem Sampled.delivered_from_cut [DecidableEq Stamp]
    {readAt : Nat → Source → Value} {program : Query Source Value Reply}
    {events : List (Nat × Source)} {reply : Reply} (run : Sampled readAt program events reply)
    (stampAt : Nat → Source → Option Stamp) (capturedAt checkedAt : Source → Nat) (cut : Nat)
    (identifies : ∀ a b source token, stampAt a source = some token → stampAt b source = some token →
      readAt a source = readAt b source)
    (continuous : ∀ source a b c token, a ≤ b → b ≤ c →
      stampAt a source = some token → stampAt c source = some token → stampAt b source = some token)
    (inSpan : ∀ time source, (time,source) ∈ events →
      capturedAt source ≤ cut ∧ cut ≤ time ∧ time ≤ checkedAt source)
    (qualified : check (fun s => stampAt (capturedAt s) s) (fun s => stampAt (checkedAt s) s)
      (events.map Prod.snd) = .ok ()) :
    program.observe (readAt cut) = (reply, events.map Prod.snd) := by
  apply run.replay
  intro time source observed
  obtain ⟨token, saved, current⟩ := (check_ok_iff _ _ _).mp qualified source
    (List.mem_map.mpr ⟨(time,source), observed, rfl⟩)
  obtain ⟨start, afterCut, beforeCheck⟩ := inSpan time source observed
  exact identifies time cut source token
    (continuous source _ _ _ token (Nat.le_trans start afterCut) beforeCheck saved current)
    (continuous source _ _ _ token start (Nat.le_trans afterCut beforeCheck) saved current)

namespace Controls

inductive Port where
  | colour
  | swatch
  deriving DecidableEq

def cut : Port → Option Nat := fun _ => some 1
def revised : Port → Option Nat
  | .colour => some 1
  | .swatch => some 2

example : check cut revised [.colour] = .ok () := rfl

example : check cut revised [.colour, .swatch] = .error .stale := rfl

example : resume (.error .stale) cut cut [.swatch] = .error .stale := rfl

example : check cut (fun _ => none) [.colour] = .error .unavailable := rfl

def optionalColour : Query Port (Option Nat) Nat :=
  .read .swatch (fun seen => .done (seen.getD 0))

example :
    optionalColour.observe (fun _ => none) = (0, [.swatch]) ∧
      check cut revised (optionalColour.observe (fun _ => none)).2 = .error .stale := ⟨rfl,rfl⟩

def revisionAt (time : Nat) : Port → Nat
  | .colour => 7
  | .swatch => time

def twoReads : Query Port Nat Nat :=
  .read .colour (fun first => .read .colour (fun second => .done (first + second)))

example : twoReads.observe (revisionAt 2) = (14, [.colour,.colour]) := by
  have ran : Sampled revisionAt twoReads [(2,.colour),(5,.colour)] 14 :=
    .read 2 Port.colour (fun a => .read Port.colour (fun b => .done (a + b)))
      (.read 5 Port.colour (fun b => .done (7 + b)) (.done 14))
  apply ran.delivered_from_cut (fun t s => some (revisionAt t s)) (fun _ => 1) (fun _ => 7) 2
  · intro _ _ _ _ a b
    exact Option.some.inj (a.trans b.symm)
  · intro source a b c _ ab bc first last
    cases source with
    | colour => exact first
    | swatch =>
      have same : a = c := Option.some.inj (first.trans last.symm)
      have also : a = b := by omega
      subst b
      exact first
  · intro time source member
    simp at member
    rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> decide
  · rfl

end Controls

end Mettapedia.Machines.VersionedValidation.ReadAuthority
