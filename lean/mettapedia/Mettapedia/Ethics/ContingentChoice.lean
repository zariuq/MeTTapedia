module

public import Mettapedia.Ethics.FoundationalMeaningChoicePoint

/-! # Finite, budgeted inquiry before a commitment

Each question costs one unit. A reply is an actual transition and can change
the world, for example by delivering a recipient's decision. An inquiry must
be available and have at least one modeled response at every possible world.
The decision procedure computes all immediately warranted commitments and
all questions from which every possible response admits a successful
continuation. A successful plan depends only on the replies it receives.
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Ethics.ContingentChoice
variable {W A Q B : Type*}

structure Problem (W A Q B : Type*) where
  actions : List A
  inquiries : List Q
  acceptable : W → A → Bool
  mayAsk : W → Q → Bool
  respond : W → Q → List (B × W)

inductive Plan (A Q B : Type*) : ℕ → Type _ where
  | suspend {n} : Plan A Q B n
  | commit {n} (action : A) : Plan A Q B n
  | ask {n} (query : Q) (next : B → Plan A Q B n) : Plan A Q B (n+1)

namespace Problem
variable (p : Problem W A Q B)

def usable (w : W) (q : Q) : Bool := p.mayAsk w q && !(p.respond w q).isEmpty

def works : {n : ℕ} → Plan A Q B n → W → Prop
  | _, .suspend, _ => False
  | _, .commit a, w => a ∈ p.actions ∧ p.acceptable w a = true
  | _, .ask q k, w => q ∈ p.inquiries ∧ p.usable w q = true ∧
      ∀ pair ∈ p.respond w q, works (k pair.1) pair.2

def commitments (c : List W) : List A :=
  if c.isEmpty then [] else p.actions.filter fun a => c.all (p.acceptable · a)

theorem mem_commitments {c : List W} {a : A} (inhabited : ∃ w, w ∈ c) :
    a ∈ p.commitments c ↔ a ∈ p.actions ∧ a ∈ FoundationalMeaningChoicePoint.common
      (fun w a => p.acceptable w a = true) {w | w ∈ c} := by
  cases c with
  | nil => simp at inhabited
  | cons w rest => simp only [commitments,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,List.mem_filter,
      List.all_eq_true,FoundationalMeaningChoicePoint.common,Set.mem_ofPred_eq]

def outcomes (c : List W) (q : Q) := c.flatMap (p.respond · q)

variable [DecidableEq B]

/-- Each observed reply has one continuation, even if several worlds produce it. -/
def replies (c : List W) (q : Q) := ((p.outcomes c q).map Prod.fst).eraseDups

def posterior (c : List W) (q : Q) (b : B) : List W :=
  ((p.outcomes c q).filter (fun pair => pair.1 == b)).map Prod.snd

theorem mem_posterior {c : List W} {q : Q} {b : B} {v : W} :
    v ∈ p.posterior c q b ↔ ∃ w ∈ c, (b,v) ∈ p.respond w q := by
  simp only [posterior, List.mem_map, List.mem_filter, beq_iff_eq, outcomes, List.mem_flatMap]
  constructor
  · rintro ⟨⟨b',v'⟩,⟨h, rfl⟩,rfl⟩
    exact h
  · intro h
    exact ⟨(b,v),⟨h,rfl⟩,rfl⟩

theorem mem_replies {c : List W} {q : Q} {b : B} :
    b ∈ p.replies c q ↔ ∃ v, v ∈ p.posterior c q b := by
  simp only [replies,List.mem_eraseDups,outcomes,List.mem_map,List.mem_flatMap,mem_posterior]
  constructor
  · rintro ⟨⟨b',v⟩,h,rfl⟩
    exact ⟨v,h⟩
  · rintro ⟨v,h⟩
    exact ⟨(b,v),h,rfl⟩

def goodQuestions (later : List W → Bool) (c : List W) : List Q :=
  if c.isEmpty then [] else p.inquiries.filter fun q =>
    c.all (p.usable · q) && (p.replies c q).all (fun b => later (p.posterior c q b))

def solvable : ℕ → List W → Bool
  | 0, c => !(p.commitments c).isEmpty
  | n+1, c => !(p.commitments c).isEmpty || !(p.goodQuestions (solvable n) c).isEmpty

private theorem nonempty_iff {X : Type*} (l : List X) : (!l.isEmpty) = true ↔ ∃ x, x ∈ l := by
  cases l <;> simp

theorem mem_goodQuestions {later : List W → Bool} {c : List W} {q : Q} (inhabited : ∃ w, w ∈ c) :
    q ∈ p.goodQuestions later c ↔ q ∈ p.inquiries ∧ (∀ w ∈ c, p.usable w q = true) ∧
      ∀ b ∈ p.replies c q, later (p.posterior c q b) = true := by
  cases c with
  | nil => simp at inhabited
  | cons w rest => simp only [goodQuestions,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,
      List.mem_filter,Bool.and_eq_true,List.all_eq_true]

omit [DecidableEq B] in
private theorem common_commit_iff {a : A} {c : List W} (inhabited : ∃ w, w ∈ c) :
    a ∈ p.commitments c ↔ ∀ w ∈ c, a ∈ p.actions ∧ p.acceptable w a = true := by
  rw [mem_commitments _ inhabited]
  obtain ⟨w,hw⟩ := inhabited
  exact ⟨fun ⟨listed,all⟩ v hv => ⟨listed,all v hv⟩,
    fun h => ⟨(h w hw).1,fun v hv => (h v hv).2⟩⟩

/-- Search over successive observations is equivalent to existence of one
contingent plan working from every possible initial world. Empty posteriors
are never offered as evidence of success. -/
theorem solvable_iff (n : ℕ) (c : List W) (inhabited : ∃ w, w ∈ c) :
    p.solvable n c = true ↔ ∃ plan : Plan A Q B n, ∀ w ∈ c, p.works plan w := by
  induction n generalizing c with
  | zero =>
    rw [solvable,nonempty_iff]
    constructor
    · rintro ⟨a,ok⟩
      exact ⟨.commit a,(p.common_commit_iff inhabited).mp ok⟩
    · rintro ⟨plan,ok⟩
      cases plan with
      | suspend => obtain ⟨w,hw⟩ := inhabited; exact (ok w hw).elim
      | commit a => exact ⟨a,(p.common_commit_iff inhabited).mpr ok⟩
  | succ n ih =>
    rw [solvable,Bool.or_eq_true,nonempty_iff,nonempty_iff]
    constructor
    · rintro (⟨a,ok⟩ | ⟨q,ok⟩)
      · exact ⟨.commit a,(p.common_commit_iff inhabited).mp ok⟩
      · obtain ⟨listed,available,continuation⟩ := (p.mem_goodQuestions inhabited).mp ok
        classical
        have branch (b : B) (h : b ∈ p.replies c q) :
            ∃ plan : Plan A Q B n, ∀ w ∈ p.posterior c q b, p.works plan w :=
          (ih _ (p.mem_replies.mp h)).mp (continuation b h)
        let next := fun b => if h : b ∈ p.replies c q then (branch b h).choose else .suspend
        refine ⟨.ask q next,fun w hw => ⟨listed,available w hw,?_⟩⟩
        rintro ⟨b,v⟩ step
        have hv : v ∈ p.posterior c q b := p.mem_posterior.mpr ⟨w,hw,step⟩
        have hb := p.mem_replies.mpr ⟨v,hv⟩
        simpa [next,hb] using (branch b hb).choose_spec v hv
    · rintro ⟨plan,ok⟩
      cases plan with
      | suspend => obtain ⟨w,hw⟩ := inhabited; exact (ok w hw).elim
      | commit a => exact .inl ⟨a,(p.common_commit_iff inhabited).mpr ok⟩
      | ask q k =>
        obtain ⟨w,hw⟩ := inhabited
        refine .inr ⟨q,(p.mem_goodQuestions ⟨w,hw⟩).mpr ⟨(ok w hw).1,fun v hv => (ok v hv).2.1,?_⟩⟩
        intro b hb
        apply (ih _ (p.mem_replies.mp hb)).mpr
        refine ⟨k b,?_⟩
        intro v hv
        obtain ⟨source,inCell,step⟩ := p.mem_posterior.mp hv
        exact (ok source inCell).2.2 (b,v) step

/-- Successful execution records the questions actually asked, the replies
received, and the final world at commitment. An execution can be observed
even when its plan fails the sure-success contract elsewhere. -/
inductive Execution : {n : ℕ} → Plan A Q B n → W → List (Q × B) → A → W → Prop where
  | commit {n : ℕ} (a : A) (w : W) : Execution (n := n) (.commit a) w [] a w
  | ask {n : ℕ} {q : Q} {k : B → Plan A Q B n} {w v last : W} {b : B}
      {log : List (Q × B)} {a : A}
      (reply : (b,v) ∈ p.respond w q) (tail : Execution (k b) v log a last) :
      Execution (.ask q k) w ((q,b) :: log) a last

omit [DecidableEq B] in
theorem execution_certified {n : ℕ} {plan : Plan A Q B n} {w last : W} {a : A} {log}
    (run : p.Execution plan w log a last) (safe : p.works plan w) :
    a ∈ p.actions ∧ p.acceptable last a = true ∧ log.length ≤ n := by
  induction run with
  | commit => exact ⟨safe.1,safe.2,Nat.zero_le _⟩
  | ask reply _ ih =>
    obtain ⟨listed,accepted,bound⟩ := ih (safe.2.2 _ reply)
    exact ⟨listed,accepted,Nat.succ_le_succ bound⟩

omit [DecidableEq B] in
theorem works_has_execution {n : ℕ} (plan : Plan A Q B n) (w : W) (safe : p.works plan w) :
    ∃ log a last, p.Execution plan w log a last := by
  induction plan generalizing w with
  | suspend => exact safe.elim
  | commit a => exact ⟨[],a,w,.commit a w⟩
  | ask q k ih =>
    have hasReply : (!(p.respond w q).isEmpty) = true := (Bool.and_eq_true_iff.mp safe.2.1).2
    obtain ⟨⟨b,v⟩,reply⟩ := (nonempty_iff (p.respond w q)).mp hasReply
    obtain ⟨log,a,last,run⟩ := ih b v (safe.2.2 _ reply)
    exact ⟨_,a,last,.ask reply run⟩


omit [DecidableEq B] in
/-- If no commitment qualifies in a region and every usable inquiry has
a possible reply staying in the region, no bounded plan guarantees success
there. There may still be other, favorable replies. -/
theorem no_plan_in_trap (region : Set W)
    (closedAction : ∀ w ∈ region, ∀ a ∈ p.actions, p.acceptable w a ≠ true)
    (stays : ∀ w ∈ region, ∀ q ∈ p.inquiries, p.usable w q = true →
      ∃ pair ∈ p.respond w q, pair.2 ∈ region)
    {n : ℕ} (plan : Plan A Q B n) {w : W} (inside : w ∈ region) : ¬ p.works plan w := by
  induction plan generalizing w with
  | suspend => exact id
  | commit a => exact fun valid => closedAction w inside a valid.1 valid.2
  | ask q k ih =>
    intro safe
    obtain ⟨pair,reply,again⟩ := stays w inside q safe.1 safe.2.1
    exact ih pair.1 again (safe.2.2 pair reply)

/-- Replaying the actual pairs retains the full posterior, including worlds
that remain indistinguishable after the final commitment. -/
def replay : List W → List (Q × B) → List W
  | c, [] => c
  | c, (q,b) :: rest => replay (p.posterior c q b) rest

/-- Syntactic agreement of a transcript and a policy. It says nothing about
the possibility of the replies or the legitimacy of the terminal action. -/
inductive Follows : {n : ℕ} → Plan A Q B n → List (Q × B) → A → Prop where
  | commit {n : ℕ} (a : A) : Follows (n := n) (.commit a) [] a
  | ask {n : ℕ} {q : Q} {k : B → Plan A Q B n} {b : B} {rest : List (Q × B)} {a : A}
      (tail : Follows (k b) rest a) : Follows (.ask q k) ((q,b) :: rest) a

theorem mem_replay_iff {n : ℕ} {plan : Plan A Q B n} {log : List (Q × B)} {a : A}
    (policyLog : Follows plan log a) (c : List W) (last : W) :
    last ∈ p.replay c log ↔ ∃ w ∈ c, p.Execution plan w log a last := by
  induction policyLog generalizing c with
  | commit =>
    constructor
    · exact fun h => ⟨last,h,.commit _ _⟩
    · rintro ⟨w,hw,run⟩
      cases run
      exact hw
  | @ask n q k b rest a tail ih =>
    rw [replay,ih]
    constructor
    · rintro ⟨v,hv,run⟩
      obtain ⟨w,hw,reply⟩ := p.mem_posterior.mp hv
      exact ⟨w,hw,.ask reply run⟩
    · rintro ⟨w,hw,run⟩
      cases run with
      | ask reply cont => exact ⟨_,p.mem_posterior.mpr ⟨w,hw,reply⟩,cont⟩

theorem receipt_warranted {n : ℕ} {plan : Plan A Q B n} {c : List W} {log : List (Q × B)} {a : A}
    (policyLog : Follows plan log a) (safe : ∀ w ∈ c, p.works plan w)
    (real : ∃ last, last ∈ p.replay c log) :
    a ∈ p.commitments (p.replay c log) := by
  apply (p.common_commit_iff real).mpr
  intro last member
  obtain ⟨w,hw,run⟩ := (p.mem_replay_iff policyLog c last).mp member
  have certified := p.execution_certified run (safe w hw)
  exact ⟨certified.1,certified.2.1⟩

theorem inconsistent_cell_unresolved (n : ℕ) : p.solvable n [] = false := by cases n <;> rfl

end Problem
end Mettapedia.Ethics.ContingentChoice
