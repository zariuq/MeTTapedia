module

public import Mettapedia.Logic.Metaphysics.UltrainfiniteAnswerCost
public import Mettapedia.Logic.TheoryModel.AnswerContinuation
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-!
# Choosing a justified witness after an observation

An existential query, a disjunctive answer and an individual witness
supply different information to a caller. The selection programs are
terms of the existing typed read interface. Neither an external oracle
for validity nor a prover implementation is inferred from a proof of
existence.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.WitnessChoice

open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT Observer
open Mettapedia.Logic.TheoryModel DisjunctiveAnswers
open DisjunctiveReports Messages
open ObserverPrograms ObserverRealizability

variable {X : Type*} (m : X → Report) (sat : X → ℕ → Prop)

/-- Each request is a finite set of alternatives that covers the
currently possible worlds. The term may inspect more reports. -/
def selectable :=
  ∀ (n : ℕ) (x : X) (S : Set ℕ), S.Finite → covers sat (context m n x) S →
    ∃ p : Client, ∀ w ∈ context m n x, ∃ a ∈ S, Answers p (m w) a ∧ sat w a

theorem programs : selectable m sat ↔ extracts m sat := by
  constructor
  · intro ability n x S fin hit
    obtain ⟨p,h⟩ := ability n x S fin hit
    refine ⟨compile p,?_⟩
    intro w hw
    obtain ⟨a,ma,answer,yes⟩ := h w hw
    have eq := (run_compile p (m w)).trans ((answers_iff ..).mp answer)
    rw [eq]
    exact ⟨ma,yes⟩
  intro selection n x S fin hit
  obtain ⟨d,h⟩ := selection n x S fin hit
  exact ⟨reify d,fun w hw => ⟨_,(h w hw).1,(synthesis ..).mpr rfl,(h w hw).2⟩⟩

variable [TopologicalSpace X]

def stable :=
  ∀ u : X → Report, Continuous u → (∀ x y, u x = u y → m x = m y) → selectable u sat

theorem all_views : stable m sat ↔ robust m sat := by
  simp only [stable,robust,programs]

theorem cost [CompactSpace X] (hm : Continuous m) (test : ∀ a, IsClopen {w | sat w a})
    (pieces : ∀ s, IsOpen {w | CommitmentFrontier.profile sat w = s}) (d : ℕ) :
    (∃ send : X → Bits d, Continuous send ∧ stable (publish m send) sat) ↔
      fits m sat d := by
  simp only [all_views]
  exact capacity_of_open_profiles hm test pieces

namespace Instances

open AnswerContinuation.Unary

/-- 0 names b; 1 names f(f(f(a))). -/
def name (k : ℕ) := if k = 1 then direct else derived

def solves (p : Client) (report : Model → Report) :=
  ∀ w ∈ disjunctive, ∃ k, Answers p (report w) k ∧ accepts w (name k)

theorem no_report (tape : Report) : ¬ ∃ p, solves p (fun _ => tape) := by
  rintro ⟨p,h⟩
  have yes : name (meaning p tape) ∈ theoryOf accepts disjunctive := by
    intro w hw
    obtain ⟨a,r,ok⟩ := h w hw
    rw [(answers_iff ..).mp r]
    exact ok
  rw [no_ground_answer] at yes
  exact yes

/-- The extra instrument must report the truth in this model, not
whether a proof of the first disjunct has been found yet. -/
theorem one_read (report : Model → Report)
    (decides : ∀ w ∈ disjunctive, report w 0 = true ↔ accepts w direct) :
    solves (probe (numeral 0)) report := by
  intro w hw
  refine ⟨(report w 0).toNat,?_,?_⟩
  · rw [answers_iff,meaning,← run_compile,compile_probe]
    cases e : report w 0 <;> simp [DecisionTree.run,e]
  cases e : report w 0
  · exact hw.1.resolve_left (fun h => Bool.false_ne_true (e.symm.trans ((decides w hw).mpr h)))
  exact (decides w hw).mp e

/-- Existence as a set-function; not an effective way of finding
a validity test in an arbitrary theory. -/
theorem semantic_readout :
    ∃ report, solves (probe (numeral 0)) report := by
  let U := {w | accepts w direct}
  exact ⟨fun w _ => U.boolIndicator w,one_read _ (fun w _ => (U.mem_iff_boolIndicator w).symm)⟩

end Instances

namespace Signal

open Mettapedia.GSLT.Dynamics.ObserverPolicies (listen listen_iff)
open DisjunctiveReports.Messages.Late

/-- At each finite horizon use the existing first-signal search;
a negative reply says only that no odd first signal has yet been seen. -/
def scan (deadline : ℕ) : DecisionTree Bool := (listen deadline).bind fun
  | none => .answer false
  | some i => .answer (decide (i % 2 = 1))

def watcher (n : ℕ) := ObserverRealizability.encode (scan n)

theorem read (n : ℕ) (x : Report) : (scan n).run x = flag x n := by
  rw [Bool.eq_iff_iff,flag_true,scan,DecisionTree.run_bind]
  cases h : (listen n).run x with
  | none =>
    refine ⟨fun no => Bool.false_ne_true no |>.elim,?_⟩
    rintro ⟨i,lt,hit,_⟩
    have e := (listen_iff n x i).mpr ⟨hit,lt⟩
    rw [h] at e
    contradiction
  | some i =>
    obtain ⟨first,lt⟩ := (listen_iff n x i).mp h
    rw [DecisionTree.run,decide_eq_true_eq]
    refine ⟨fun e => ⟨i,lt,first,e⟩,?_⟩
    rintro ⟨j,_,hj,e⟩
    rwa [JointObservation.unique_first (i := i) (x := x) first hj]

/-- Every finite horizon has a typed implementation. This does not
assert that one term internally computes an arbitrary horizon. -/
theorem implementation (n : ℕ) (x : Report) :
    Answers (watcher n) x 1 ↔ flag x n = true := by
  rw [← asks_iff,watcher,asks_encode,read]

def report (x : Report) (n : ℕ) := (asks (watcher n)).run x

theorem report_eq : report = flag := by
  funext x n
  rw [report,watcher,asks_encode,read]

theorem steady : robust report accepts := by
  rw [report_eq]
  exact progressive

/-- Number the available claims in any way. Once the progressive
reports are accessible, each covered finite request is selectable
by a typed term, even after further continuous revelations. -/
theorem callers (claims : ℕ → Claim) :
    stable report (fun w a => accepts w (claims a)) := by
  rw [report_eq,all_views,robust_iff flag_continuous (fun a => checked (claims a))]
  intro x y hy z hz
  have family := (robust_iff flag_continuous checked).mp progressive
  exact (family x y hy z hz).imp (fun le _ h => le h) (fun le _ h => le h)

end Signal

end Mettapedia.Languages.MeTTa.PrimeComparisons.WitnessChoice
