module

public import Mettapedia.Logic.Metaphysics.ObserverAttractors
public import Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverRealizability

/-!
# Internal reduction versus publication order

Each participant is a typed term over the read interface. It can reduce
by admitted occurrence firings, read back a residual and ask the resulting
questions of a fixed snapshot. The schedule controls publication and the
versions visible in that snapshot. The two choices have different laws.
This is a semantics of interacting observers, not a default scheduling
choice for arbitrary MeTTa terms.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverUpdates

open Mettapedia.Logic.Metaphysics.Ultrainfinite
open Mettapedia.TypeTheory.Calculi.SingleBaseSTLC.IntrinsicSTT Observer
open ObserverPrograms ObserverRealizability
open Feedback Schedule Attractors

/-- Publish the yes/no answer by reading out a resident after any finite
sequence of admitted internal firings, then invoking its dialogue. -/
def publishes (p : Client) (input : Stream) (b : Bool) :=
  ∃ r : machine.Run (initial p), ∃ out : Client, Carries out r.last ∧
    decide ((compile out).run input = 1) = b

theorem independent (p : Client) (input : Stream) (b : Bool) :
    publishes p input b ↔ (asks p).run input = b := by
  rw [asks,DecisionTree.run_bind,DecisionTree.run]
  constructor
  · rintro ⟨r,out,h,eq⟩
    rwa [residual_preserved r h] at eq
  intro eq
  obtain ⟨r,_,out⟩ := (carries_initial p).completes
  exact ⟨r,_,out,by rwa [residual_preserved r out]⟩

def runs (agents : ℕ → Client) (s : Schedule) (x seed : Stream)
    (history : ℕ → Stream) :=
  history 0 = seed ∧ ∀ n i,
    if s.active n i then
      publishes (agents i) (pair x (fun j => history (s.read n i j) j)) (history (n+1) i)
    else history (n+1) i = history n i

variable {agents : ℕ → Client} {s : Schedule} {x seed y z : Stream} {h : ℕ → Stream}

/-- A fixed publication schedule determines the entire history. Every
history predicted by the equation model has actual resident witnesses. -/
theorem runs_iff : runs agents s x seed h ↔ h = s.run (asks ∘ agents) x seed := by
  rw [run,← s.follows_iff]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro n
  apply forall_congr'
  intro i
  split
  · rw [independent]
    exact eq_comm
  exact Iff.rfl

/-- A finite typed question of both the external tape and the participants
eventually has the same answer and the same replay verdict as at the limit. -/
theorem stabilized (toward : Tends h y) (q : Client) (input : Stream) :
    ∃ t, ∀ n ≥ t, ∀ a,
      (Answers q (pair input (h n)) a ↔ Answers q (pair input y) a) ∧
      ((h n,a) ∈ replay (pair input) (record q) ↔ Answers q (pair input y) a) := by
  obtain ⟨t,same⟩ := together (P := fun i n => h n i = y i)
    (compile q).reach (fun i _ => toward i)
  refine ⟨t,?_⟩
  intro n le a
  have paired : depth (2 * (compile q).reach) (pair input (h n)) =
      depth (2 * (compile q).reach) (pair input y) :=
    (Reports.pool_prefix_iff Prod.fst Prod.snd (input,h n) (input,y) _).mpr
      ⟨rfl,depth_eq_depth_iff.mpr (same n le)⟩
  have eq := (compile q).run_eq_of_agree (f := pair input (h n)) (g := pair input y)
    (fun k hk => depth_eq_depth_iff.mp paired k (by omega))
  have answers : Answers q (pair input (h n)) a ↔ Answers q (pair input y) a := by
    rw [answers_iff,answers_iff]
    rw [run_compile,run_compile] at eq
    exact iff_of_eq (congrArg (· = a) eq)
  exact ⟨answers,(routes (pair input) q (h n) a).1.trans answers⟩

def settled (p : ℕ → Client) (input start : Stream) (history : ℕ → Stream) :=
  (∃ s : Schedule, s.Fair ∧ s.Fresh ∧ runs p s input start history) ∧
  ∃ result, Tends history result

def interchangeable (r : ℕ → ℕ → Prop) :=
  ∀ p : ℕ → Client, Respects r (asks ∘ p) → ∀ input start h k,
    settled p input start h → settled p input start k → ∀ q : Client,
      ∃ t, ∀ n ≥ t, ∀ a,
        Answers q (pair input (h n)) a ↔ Answers q (pair input (k n)) a

/-- Agreement is tested by the actual programs, not by inspecting internal
states. The threshold may depend on the question and both histories. -/
theorem outcome_iff (r : ℕ → ℕ → Prop) :
    interchangeable r ↔ WellFounded (between r) ∧ isolated r := by
  rw [← criterion]
  constructor
  · intro all T allowed input init a b u v ha hb
    let p : ℕ → Client := encode ∘ T
    have same : asks ∘ p = T := funext fun _ => asks_encode _
    have view (w : Schedule) (c : Stream) (hw : settles w T input init c) :
        settled p input init (w.run T input init) :=
      ⟨⟨w,hw.1,hw.2.1,runs_iff.mpr (by rw [same])⟩,c,hw.2.2⟩
    have matchAnswers := all p (by rw [same]; exact allowed) input init _ _
      (view u a ha) (view v b hb)
    have reportsEq : pair input a = pair input b := by
      apply (distinguish_iff id _ _).mp
      intro q n
      obtain ⟨d,left⟩ := stabilized ha.2.2 q input
      obtain ⟨e,right⟩ := stabilized hb.2.2 q input
      obtain ⟨f,comp⟩ := matchAnswers q
      let k := d + e + f
      exact (left k (by unfold k; omega) n).1.symm.trans
        ((comp k (by unfold k; omega) n).trans (right k (by unfold k; omega) n).1)
    simpa using congrArg Feedback.inner reportsEq
  intro unique p ok input start h k lhs rhs q
  obtain ⟨⟨u,uf,ug,run₁⟩,a,ta⟩ := lhs
  obtain ⟨⟨v,vf,vg,run₂⟩,b,tb⟩ := rhs
  have eq := unique _ ok input start a b u v
    ⟨uf,ug,(runs_iff.mp run₁) ▸ ta⟩ ⟨vf,vg,(runs_iff.mp run₂) ▸ tb⟩
  subst b
  obtain ⟨d,left⟩ := stabilized ta q input
  obtain ⟨e,right⟩ := stabilized tb q input
  exact ⟨max d e, fun n le i =>
    (left n (by omega) i).1.trans (right n (by omega) i).1.symm⟩

namespace TwoCopies

def team : ℕ → Client := encode ∘ Copy.system

theorem network : asks ∘ team = Copy.system := funext fun _ => asks_encode _

theorem attainable (input answer : Stream) :
    (∃ h, settled team input Copy.initial h ∧ Tends h answer) ↔
      Solves Copy.system input answer := by
  rw [← Copy.reachable_limits]
  constructor
  · rintro ⟨hist,⟨⟨policy,live,fresh,run⟩,_⟩,converges⟩
    rw [runs_iff,network] at run
    exact ⟨policy,live,fresh,run ▸ converges⟩
  rintro ⟨policy,live,fresh,h⟩
  exact ⟨_,⟨⟨policy,live,fresh,runs_iff.mpr (by rw [network])⟩,_,h⟩,h⟩

/-- For this program and this fixed start, independence of every
attainable limiting answer is equivalent to successful compilation
of this particular question to the external evidence alone. -/
theorem question_iff (q : Client) :
    (∀ input h k y z, settled team input Copy.initial h → Tends h y →
      settled team input Copy.initial k → Tends k z →
      (Answers q (pair input y) 1 ↔ Answers q (pair input z) 1)) ↔
    ∃ n, Presentations.resolved (law Copy.system) port (asks q) n = true := by
  rw [discovery_iff]
  constructor
  · intro test input a b ha hb
    obtain ⟨h,hs,hy⟩ := (attainable input a).mpr ha
    obtain ⟨k,ks,kz⟩ := (attainable input b).mpr hb
    exact Bool.eq_iff_iff.mpr (by rw [asks_iff,asks_iff]; exact test input h k a b hs hy ks kz)
  intro stable input h k a b hs hy ks kz
  rw [← asks_iff,← asks_iff,stable input a b ((attainable input a).mp ⟨h,hs,hy⟩)
    ((attainable input b).mp ⟨k,ks,kz⟩)]

def same : Client :=
  encode (BooleanReading.agreement (encode (peer 0)) (encode (peer 1)))

theorem reads_same (x y : Stream) : (asks same).run (pair x y) = (y 0 == y 1) := by
  simp [same,asks_encode,BooleanReading.agreement,DecisionTree.run,peer_correct]

theorem agrees : Presentations.resolved (law Copy.system) port (asks same) 1 = true := by
  rw [same,asks_encode,BooleanReading.agreement,asks_encode,asks_encode]
  decide

theorem winner (n : ℕ) :
    Presentations.resolved (law Copy.system) port (asks (encode (peer 0))) n = false := by
  rw [asks_encode]
  refine Bool.eq_false_iff.mpr fun h => ?_
  have eq := (discovery_iff ..).mp ⟨n,h⟩ (fun _ => false) _ _
    ((Copy.solutions ..).mpr (Or.inl rfl)) ((Copy.solutions ..).mpr (Or.inr rfl))
  rw [peer_correct,peer_correct,inner_pair,inner_pair] at eq
  exact Bool.false_ne_true eq

end TwoCopies

end Mettapedia.Languages.MeTTa.PrimeComparisons.ObserverUpdates
