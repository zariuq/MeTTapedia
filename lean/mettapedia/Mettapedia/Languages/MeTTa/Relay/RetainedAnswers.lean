module

public import Mettapedia.Languages.MeTTa.Relay.AllResults

/-!
# An unfinished request is not a failed answer

Execute until each branch either returns, fails, or reaches its first
unanswered question. Store the continuation at that question, not the
original query. The law for asking again is about whole multisets:
a finished branch is not rerun and two identical pending branches both
wake. No decidable equality or enumeration of questions or replies is
required.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.RetainedAnswers

open Handler AllResults

variable {Q A : Type} {R : Q → Type}

/-- The continuation is indexed by the very question that blocked. -/
inductive Branch (Q : Type) (R : Q → Type) (A : Type) where
  | answer : A → Branch Q R A
  | wait : (q : Q) → (R q → Program Q R A) → Branch Q R A

def run (known : Known R) : Program Q R A → Multiset (Branch Q R A)
  | .ret a => {.answer a}
  | .fail => 0
  | .choose p q => run known p + run known q
  | .ask q k => match known q with
    | none => {.wait q k}
    | some r => run known (k r)

def wake (more : Known R) : Branch Q R A → Multiset (Branch Q R A)
  | .answer a => {.answer a}
  | .wait q k => run more (.ask q k)

def Refines (old more : Known R) : Prop :=
  ∀ q r, old q = some r → more q = some r

variable {old more : Known R}

/-- The dynamic read set: only replies actually consumed must be kept.
A blocked request has not consumed a reply yet. -/
def Preserves (old more : Known R) : Program Q R A → Prop
  | .ret _ | .fail => True
  | .choose p q => Preserves old more p ∧ Preserves old more q
  | .ask q k => ∀ r, old q = some r → more q = some r ∧ Preserves old more (k r)

theorem Refines.preserves (h : Refines old more) (p : Program Q R A) :
    Preserves old more p := by
  induction p with
  | ret | fail => trivial
  | choose p q ip iq => exact ⟨ip, iq⟩
  | ask q k ih => exact fun r hr => ⟨h q r hr, ih r⟩

theorem resume (p : Program Q R A) (safe : Preserves old more p) :
    (run old p).bind (wake more) = run more p := by
  induction p with
  | ret | fail => simp [run, wake]
  | choose p q ip iq =>
    rw [run, run, Multiset.add_bind, ip safe.1, iq safe.2]
  | ask q k ih =>
    cases h : old q with
    | none => simp only [run, h, Multiset.singleton_bind, wake]
    | some r =>
      obtain ⟨he, next⟩ := safe r h
      simpa only [run, h, he] using ih r next

/-- Answers without the as yet unrun alternatives. -/
def ready (rows : Multiset (Branch Q R A)) : Multiset A :=
  rows.bind fun
    | .answer a => {a}
    | .wait _ _ => 0

/-- A one-question observer is enough to detect every lost or overwritten
reply, even when it only sees the completed values. -/
theorem refines_iff :
    Refines old more ↔ ∀ (A : Type) (p : Program Q R A),
      ready ((run old p).bind (wake more)) = ready (run more p) := by
  constructor
  · intro h A p
    rw [resume p (h.preserves p)]
  · intro h q r hr
    specialize h (R q) (.ask q .ret)
    cases e : more q with
    | none => simp [ready, run, hr, e, wake] at h
    | some s =>
      have : r = s := by simpa [ready, run, hr, e, wake] using h
      rw [this]

/-- Complete the pending requests in a given world. Each completed
occurrence counts once, irrespective of how often the world was refined. -/
def complete (w : ∀ q, R q) (rows : Multiset (Branch Q R A)) : Multiset A :=
  ready (rows.bind (wake fun q => some (w q)))

theorem complete_eq_play (w : ∀ q, R q) (h : Extends old w) (p : Program Q R A) :
    complete w (run old p) = play (fun _ => w) p [] := by
  have ref : Refines old (fun q => some (w q)) :=
    fun q r hr => congrArg some (h q r hr)
  unfold complete
  rw [resume p (ref.preserves p)]
  suffices ∀ past, ready (run (fun q => some (w q)) p) =
      play (fun _ => w) p past from this []
  induction p with
  | ret | fail => simp [ready, run, play]
  | choose p q ip iq =>
    intro past
    rw [play, ← ip past, ← iq past, run, ready, Multiset.add_bind]
    rfl
  | ask q k ih =>
    intro past
    exact ih (w q) (⟨q, w q⟩ :: past)

/-- There must be a successful occurrence, not merely agreement among
all the successful occurrences there happen to be. -/
def Decided (law : Set (∀ q, R q)) (known : Known R) (p : Program Q R A) (a : A) : Prop :=
  {b | ∃ w ∈ law, Extends known w ∧ b ∈ complete w (run known p)} = {a}

theorem mem_complete (w : ∀ q, R q) (h : Extends old w) (p : Program Q R A) (a : A) :
    a ∈ complete w (run old p) ↔ Verdict.ok a ∈ observe (fixed w) p := by
  rw [complete_eq_play w h, ← play_fixed w p []]
  simp

theorem decided_by_need [DecidableEq Q] (law : Set (∀ q, R q))
    (p : Program Q R A) (a : A) :
    Decided law old p a ↔ Possible law old ∧
      (∃ after, ByNeed law p old a after) ∧
      ∀ b after, ByNeed law p old b after → b = a := by
  constructor
  · intro eq
    have mem : ∀ b, (∃ w ∈ law, Extends old w ∧ b ∈ complete w (run old p)) ↔ b = a :=
      fun b => Set.ext_iff.mp eq b
    obtain ⟨w, hw, h, ha⟩ := (mem a).mpr rfl
    have start : Possible law old := ⟨w, hw, h⟩
    refine ⟨start, (byNeed_iff start).mpr ⟨w, hw, h, (mem_complete w h p a).mp ha⟩, ?_⟩
    intro b after hb
    obtain ⟨v, hv, e, hit⟩ := (byNeed_iff start).mp ⟨after, hb⟩
    exact (mem b).mp ⟨v, hv, e, (mem_complete v e p b).mpr hit⟩
  · rintro ⟨start, witness, agreement⟩
    ext b
    constructor
    · rintro ⟨w, hw, h, hit⟩
      exact (decided_iff start).mp agreement w hw h b ((mem_complete w h p b).mp hit)
    · rintro (rfl : b = a)
      obtain ⟨w, hw, h, hit⟩ := (byNeed_iff start).mp witness
      exact ⟨w, hw, h, (mem_complete w h p _).mpr hit⟩

/-- A page has already delivered its ready answers. Only these waits
belong to the next page, even if a later answer equals an earlier one. -/
def pending (rows : Multiset (Branch Q R A)) : Multiset (Branch Q R A) :=
  rows.bind fun
    | .answer _ => 0
    | b@(.wait _ _) => {b}

theorem split (rows : Multiset (Branch Q R A)) :
    rows = (ready rows).map Branch.answer + pending rows := by
  induction rows using Multiset.induction_on with
  | empty => simp [ready, pending]
  | cons row rest ih =>
    unfold ready pending at ih
    cases row <;> simp [ready, pending, Multiset.cons_bind, ← ih]

theorem next_page (p : Program Q R A) (safe : Preserves old more p) :
    run more p = (ready (run old p)).map Branch.answer +
      (pending (run old p)).bind (wake more) := by
  rw [← resume p safe]
  conv_lhs => arg 1; rw [split (run old p)]
  rw [Multiset.add_bind]
  congr 1
  generalize ready (run old p) = results
  induction results using Multiset.induction_on with
  | empty => simp
  | cons a rest ih => simp [Multiset.cons_bind, wake, ih]

theorem failure_not_decided (law : Set (∀ q, R q)) (a : A) :
    ¬ Decided law old .fail a := by
  intro eq
  have wrong := (Set.ext_iff.mp eq a).mpr (Set.mem_singleton a)
  obtain ⟨_, _, _, hit⟩ := wrong
  simp [complete, ready, run] at hit

theorem two_occurrences (a : A) :
    ready (run old (.choose (.ret a) (.ret a))) = {a, a} := by
  simp [ready, run]

section Controls

abbrev Coin (_ : Unit) := Bool

def readCoin : Program Unit Coin Bool := .ask () .ret

/-- A formerly read bit is withdrawn. Keeping only yesterday's answer
cannot reconstruct today's unresolved question. -/
theorem withdrawal :
    (run (fun _ => some true) readCoin).bind (wake fun _ => none) ≠
      run (fun _ => none) readCoin := by
  simp [readCoin, run, wake]

/-- A waiting branch that returns the very same answer as the first
branch still delivers one new occurrence, not two or zero. -/
theorem duplicate_on_wake :
    let p : Program Unit Coin Bool := .choose (.ret true) readCoin
    (pending (run (fun _ => none) p)).bind (wake fun _ => some true) =
      {Branch.answer true} := by
  simp [readCoin, run, pending, wake]

end Controls

section Recursive

open Mettapedia.GSLT.Dynamics
variable {B S : Type}

/-- Sequencing must pass through the suspended continuation. A missing
reply must not be treated as an empty collection of answers. -/
def sequence (known : Known R) (k : A → Program Q R B) :
    Branch Q R A → Multiset (Branch Q R B)
  | .answer a => run known (k a)
  | .wait q next => {.wait q fun r => continueWith k (next r)}

theorem run_continue (known : Known R) (k : A → Program Q R B) (p : Program Q R A) :
    run known (continueWith k p) = (run known p).bind (sequence known k) := by
  induction p with
  | ret | fail => simp [continueWith, run, sequence]
  | choose p q ip iq => rw [continueWith, run, run, Multiset.add_bind, ip, iq]
  | ask q f ih =>
    cases h : known q with
    | none => simp [continueWith, run, h, sequence]
    | some a => simpa [continueWith, run, h] using ih a

variable (step : S → ResumptionAlgebra.View (Op Q) (ports R) A S)

/-- A recursive source need not terminate. The depth cut is per path,
not a bound on total work. An answer, a depth cut and a missing input
are `.answer (.inl a)`, `.answer (.inr s)` and `.wait q k` respectively. -/
def prefixProgram (n : ℕ) (s : S) : Program Q R (A ⊕ S) :=
  rebuild (ResumptionAlgebra.unfold step n s)

def extra (n : ℕ) (leaf : A ⊕ S) : Program Q R (A ⊕ S) :=
  rebuild (ResumptionAlgebra.resume step n leaf)

theorem prefix_add (n m : ℕ) (s : S) :
    prefixProgram step (n + m) s =
      continueWith (extra step m) (prefixProgram step n s) := by
  apply (representation R (A ⊕ S)).injective
  change lower _ = lower _
  rw [lower_bind]
  simp only [prefixProgram, extra, lower_rebuild, ResumptionAlgebra.unfold_add]

/-- Additional information and additional depth can be supplied together.
Only consumed replies at the original depth need revalidation. There is no
termination hypothesis and no need to replay an earlier prefix. -/
theorem refine_and_advance (n m : ℕ) (s : S)
    (safe : Preserves old more (prefixProgram step n s)) :
    run more (prefixProgram step (n + m) s) =
      ((run old (prefixProgram step n s)).bind (wake more)).bind
        (sequence more (extra step m)) := by
  rw [prefix_add, run_continue, resume _ safe]

end Recursive

end Mettapedia.Languages.MeTTa.Relay.RetainedAnswers
