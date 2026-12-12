module

public import Mettapedia.Logic.Arithmetic.BuchiAutomaton
public import Mathlib.Data.Finset.Powerset

/-! # Future linear temporal logic on infinite words

The finite truth-set tableau uses one state bit for each subformula
and one Büchi recurrence condition for each strong until. Acceptance
reads the initial letter at position zero. The construction is the
subformula method of Vardi and Wolper (LICS 1986).
-/


@[expose] public section

set_option autoImplicit false
namespace Mettapedia.Logic.FutureLTL

inductive Formula (P : Type) where
  | top
  | atom (p : P)
  | neg (p : Formula P)
  | conj (p q : Formula P)
  | next (p : Formula P)
  | untilF (p q : Formula P)
  deriving DecidableEq,Repr

variable {P A : Type}

namespace Formula
def bot : Formula P := .neg .top
def disj (p q : Formula P) : Formula P := .neg (.conj (.neg p) (.neg q))
def implies (p q : Formula P) : Formula P := disj (.neg p) q
def equiv (p q : Formula P) : Formula P := .conj (implies p q) (implies q p)
def eventually (p : Formula P) : Formula P := .untilF .top p
def always (p : Formula P) : Formula P := .neg (eventually (.neg p))
def release (p q : Formula P) : Formula P := .neg (.untilF (.neg p) (.neg q))
def weakUntil (p q : Formula P) : Formula P := disj (.untilF p q) (always p)
end Formula

def Until (p q : Nat → Prop) (t : Nat) : Prop := ∃ d, q (t+d) ∧ ∀ i < d, p (t+i)

def Holds (read : A → P → Bool) (w : Nat → A) : Formula P → Nat → Prop
  | .top,_ => True
  | .atom p,t => read (w t) p = true
  | .neg p,t => ¬ Holds read w p t
  | .conj p q,t => Holds read w p t ∧ Holds read w q t
  | .next p,t => Holds read w p (t+1)
  | .untilF p q,t => Until (Holds read w p) (Holds read w q) t

variable (read : A → P → Bool) (w : Nat → A)

@[simp] theorem bot_iff (t : Nat) : ¬ Holds read w (.bot : Formula P) t := by simp [Formula.bot,Holds]
@[simp] theorem disj_iff (p q : Formula P) (t : Nat) :
    Holds read w (.disj p q) t ↔ Holds read w p t ∨ Holds read w q t := by
  classical
  change ¬ (¬ _ ∧ ¬ _) ↔ _
  tauto
@[simp] theorem implies_iff (p q : Formula P) (t : Nat) :
    Holds read w (.implies p q) t ↔ (Holds read w p t → Holds read w q t) := by
  classical
  rw [Formula.implies,disj_iff]
  change (¬ _ ∨ _) ↔ _
  tauto
@[simp] theorem equiv_iff (p q : Formula P) (t : Nat) :
    Holds read w (.equiv p q) t ↔ (Holds read w p t ↔ Holds read w q t) := by
  change (Holds read w (.implies p q) t ∧ Holds read w (.implies q p) t) ↔ _
  rw [implies_iff,implies_iff]; tauto
@[simp] theorem eventually_iff (p : Formula P) (t : Nat) :
    Holds read w (.eventually p) t ↔ ∃ d, Holds read w p (t+d) := by simp [Formula.eventually,Holds,Until]
@[simp] theorem always_iff (p : Formula P) (t : Nat) :
    Holds read w (.always p) t ↔ ∀ d, Holds read w p (t+d) := by
  classical
  change (¬ Holds read w (Formula.eventually (.neg p)) t) ↔ _
  simp [Holds]
@[simp] theorem release_iff (p q : Formula P) (t : Nat) :
    Holds read w (.release p q) t ↔ ∀ d, (∀ i < d, ¬ Holds read w p (t+i)) → Holds read w q (t+d) := by
  classical
  change (¬ ∃ d, ¬ Holds read w q (t+d) ∧ ∀ i < d, ¬ Holds read w p (t+i)) ↔ _
  constructor
  · intro good d noRelease
    exact Classical.byContradiction fun failure => good ⟨d,failure,noRelease⟩
  · rintro good ⟨d,fail,before⟩
    exact fail (good d before)
@[simp] theorem weakUntil_iff (p q : Formula P) (t : Nat) :
    Holds read w (.weakUntil p q) t ↔ Holds read w (.untilF p q) t ∨ ∀ d, Holds read w p (t+d) := by
  rw [Formula.weakUntil,disj_iff,always_iff]

theorem until_unfold (p q : Nat → Prop) (t : Nat) : Until p q t ↔ q t ∨ p t ∧ Until p q (t+1) := by
  constructor
  · rintro ⟨_ | d,hit,wait⟩
    · exact Or.inl hit
    · exact Or.inr ⟨wait 0 (by omega),d,by simpa [Nat.add_right_comm,Nat.add_assoc] using hit,
        fun i hi => by simpa [Nat.add_right_comm,Nat.add_assoc] using wait (i+1) (by omega)⟩
  · rintro (hit | ⟨now,d,hit,wait⟩)
    · exact ⟨0,hit,fun i hi => by omega⟩
    · exact ⟨d+1,by simpa [Nat.add_right_comm,Nat.add_assoc] using hit,fun i hi => by
        cases i with
        | zero => exact now
        | succ i => simpa [Nat.add_right_comm,Nat.add_assoc] using wait i (by omega)⟩

/-- A recurrent discharge makes the local until equation denote its least
solution. The proof bounds the forward unfolding by the promised visit. -/
theorem until_of_recurrence {p q u : Nat → Prop} (rule : ∀ t, u t ↔ q t ∨ p t ∧ u (t+1))
    (fair : ∀ t, ∃ k ≥ t, ¬ u k ∨ q k) (t : Nat) : u t ↔ Until p q t := by
  constructor
  · intro active
    obtain ⟨k,later,discharge⟩ := fair t
    have bounded (d s : Nat) (on : u s) (endAt : ¬ u (s+d) ∨ q (s+d)) : Until p q s := by
      induction d generalizing s with
      | zero => exact (until_unfold ..).mpr (.inl (endAt.resolve_left (fun no => no on)))
      | succ d ih =>
        apply (until_unfold ..).mpr
        rcases (rule s).mp on with done | ⟨left,keep⟩
        · exact .inl done
        · exact .inr ⟨left,ih (s+1) keep (by simpa [Nat.add_right_comm,Nat.add_assoc] using endAt)⟩
    exact bounded (k-t) t active (by rwa [Nat.add_sub_of_le later])
  · rintro ⟨d,hit,before⟩
    induction d generalizing t with
    | zero => exact (rule t).mpr (.inl hit)
    | succ d ih =>
      refine (rule t).mpr (.inr ⟨before 0 (by omega),ih (t+1) ?_ ?_⟩)
      · simpa [Nat.add_right_comm,Nat.add_assoc] using hit
      · intro i hi
        simpa [Nat.add_right_comm,Nat.add_assoc] using before (i+1) (by omega)

namespace Formula
variable [DecidableEq P]

def subformulas : Formula P → Finset (Formula P)
  | .top => {.top}
  | .atom a => {.atom a}
  | .neg p => insert (.neg p) p.subformulas
  | .next p => insert (.next p) p.subformulas
  | .conj p q => insert (.conj p q) (p.subformulas ∪ q.subformulas)
  | .untilF p q => insert (.untilF p q) (p.subformulas ∪ q.subformulas)

theorem member_self (p : Formula P) : p ∈ p.subformulas := by cases p <;> simp [subformulas]

theorem hereditary {f p : Formula P} (member : p ∈ f.subformulas) : p.subformulas ⊆ f.subformulas := by
  induction f with
  | top | atom _ =>
    obtain rfl := Finset.mem_singleton.mp member
    exact Finset.Subset.refl _
  | neg q ih | next q ih =>
    rcases Finset.mem_insert.mp member with rfl | h
    · exact Finset.Subset.refl _
    · exact (ih h).trans (Finset.subset_insert _ _)
  | conj q r iq ir | untilF q r iq ir =>
    rcases Finset.mem_insert.mp member with rfl | h
    · exact Finset.Subset.refl _
    · rcases Finset.mem_union.mp h with h | h
      · exact (iq h).trans (Finset.subset_union_left.trans (Finset.subset_insert _ _))
      · exact (ir h).trans (Finset.subset_union_right.trans (Finset.subset_insert _ _))
end Formula

variable [DecidableEq P]
abbrev State (f : Formula P) := ↥(f.subformulas.powerset)
def isUntil : Formula P → Bool | .untilF _ _ => true | _ => false
abbrev Obligation (f : Formula P) := ↥(f.subformulas.filter fun v => isUntil v = true)

def initial (f : Formula P) (s : State f) : Bool := decide (f ∈ s.val)

def Local (read : A → P → Bool) (letter : A) (s t : Finset (Formula P)) (f : Formula P) : Prop :=
  f ∈ s ↔ match f with
    | .top => True
    | .atom a => read letter a = true
    | .neg p => p ∉ s
    | .conj p q => p ∈ s ∧ q ∈ s
    | .next p => p ∈ t
    | .untilF p q => q ∈ s ∨ p ∈ s ∧ f ∈ t

instance (letter : A) (s t : Finset (Formula P)) (f : Formula P) :
    Decidable (Local read letter s t f) := by cases f <;> unfold Local <;> infer_instance

def edge (read : A → P → Bool) (f : Formula P) (s : State f) (letter : A) (t : State f) : Bool :=
  decide (∀ p ∈ f.subformulas, Local read letter s.val t.val p)

def accepting (f : Formula P) (j : Obligation f) (s : State f) : Bool := match j.val with
  | .untilF p q => decide (Formula.untilF p q ∉ s.val ∨ q ∈ s.val)
  | _ => true

/-- The word at time t is consumed on the edge from run t to run (t+1).
Every until obligation has its own recurrent set. -/
def Accepts (read : A → P → Bool) (f : Formula P) (word : Nat → A) : Prop :=
  ∃ run : Nat → State f, initial f (run 0) = true ∧
    (∀ t, edge read f (run t) (word t) (run (t+1)) = true) ∧
    ∀ j : Obligation f, Arithmetic.BuchiAutomaton.RunAccepts (accepting f j) run

theorem state_count (f : Formula P) : Fintype.card (State f) = 2 ^ f.subformulas.card := by
  simp [State]

theorem truth_lemma (f : Formula P) (run : Nat → State f)
    (legal : ∀ t, edge read f (run t) (w t) (run (t+1)) = true)
    (fair : ∀ j : Obligation f, ∀ k, ∃ t ≥ k, accepting f j (run t) = true)
    (p : Formula P) (member : p ∈ f.subformulas) (t : Nat) :
    p ∈ (run t).val ↔ Holds read w p t := by
  have atTime (n : Nat) (g : Formula P) (inside : g ∈ f.subformulas) :
      Local read (w n) (run n).val (run (n+1)).val g := (of_decide_eq_true (legal n)) g inside
  induction p generalizing t with
  | top => exact atTime t _ member
  | atom a => exact atTime t _ member
  | neg a ih =>
    have inner : a ∈ f.subformulas := Formula.hereditary member (by simp [Formula.subformulas,Formula.member_self])
    exact (atTime t _ member).trans (not_congr (ih inner t))
  | conj a b ia ib =>
    have inner := Formula.hereditary member
    have ha : a ∈ f.subformulas := inner (by simp [Formula.subformulas,Formula.member_self])
    have hb : b ∈ f.subformulas := inner (by simp [Formula.subformulas,Formula.member_self])
    exact (atTime t _ member).trans (and_congr (ia ha t) (ib hb t))
  | next a ih =>
    have inner : a ∈ f.subformulas := Formula.hereditary member (by simp [Formula.subformulas,Formula.member_self])
    exact (atTime t _ member).trans (ih inner (t+1))
  | untilF a b ia ib =>
    have inner := Formula.hereditary member
    have ha : a ∈ f.subformulas := inner (by simp [Formula.subformulas,Formula.member_self])
    have hb : b ∈ f.subformulas := inner (by simp [Formula.subformulas,Formula.member_self])
    have unroll (n : Nat) : Formula.untilF a b ∈ (run n).val ↔ Holds read w b n ∨
        Holds read w a n ∧ Formula.untilF a b ∈ (run (n+1)).val :=
      (atTime n _ member).trans (or_congr (ib hb n) (and_congr (ia ha n) Iff.rfl))
    apply until_of_recurrence unroll
    intro k
    let j : Obligation f := ⟨.untilF a b,Finset.mem_filter.mpr ⟨member,rfl⟩⟩
    obtain ⟨n,later,ok⟩ := fair j k
    change decide (Formula.untilF a b ∉ (run n).val ∨ b ∈ (run n).val) = true at ok
    exact ⟨n,later,(of_decide_eq_true ok).imp_right (ib hb n).mp⟩

/-- The truth set of each subformula on the suffix beginning at this position. -/
noncomputable def truth (f : Formula P) (t : Nat) : State f := by
  classical
  exact ⟨f.subformulas.filter (fun p => Holds read w p t),Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩

theorem in_truth {f p : Formula P} (member : p ∈ f.subformulas) (t : Nat) :
    p ∈ (truth read w f t).val ↔ Holds read w p t := by
  classical
  simp [truth,member]

theorem truth_legal (f : Formula P) (t : Nat) :
    edge read f (truth read w f t) (w t) (truth read w f (t+1)) = true := by
  apply decide_eq_true
  intro p member
  unfold Local
  apply (in_truth read w member t).trans
  have child := Formula.hereditary member
  cases p with
  | top | atom _ => rfl
  | neg a =>
    have h : a ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    exact not_congr (in_truth read w h t).symm
  | next a =>
    have h : a ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    exact (in_truth read w h (t+1)).symm
  | conj a b =>
    have ha : a ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    have hb : b ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    exact and_congr (in_truth read w ha t).symm (in_truth read w hb t).symm
  | untilF a b =>
    have ha : a ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    have hb : b ∈ f.subformulas := child (by simp [Formula.subformulas,Formula.member_self])
    exact (until_unfold (Holds read w a) (Holds read w b) t).trans (or_congr (in_truth read w hb t).symm
      (and_congr (in_truth read w ha t).symm (in_truth read w member (t+1)).symm))

theorem truth_fair (f : Formula P) (j : Obligation f) (k : Nat) :
    ∃ t ≥ k, accepting f j (truth read w f t) = true := by
  obtain ⟨g,member⟩ := j
  obtain ⟨present,isU⟩ := Finset.mem_filter.mp member
  cases g with
  | untilF a b =>
    have hb : b ∈ f.subformulas := Formula.hereditary present (by simp [Formula.subformulas,Formula.member_self])
    by_cases active : Holds read w (.untilF a b) k
    · obtain ⟨d,hit,_⟩ := active
      exact ⟨k+d,by omega,decide_eq_true (Or.inr ((in_truth read w hb (k+d)).mpr hit))⟩
    · exact ⟨k,le_rfl,decide_eq_true (Or.inl fun held => active ((in_truth read w present k).mp held))⟩
  | _ => cases isU

/-- Finite generalized Büchi acceptance is equivalent to the independent
infinite-word semantics of every future-LTL formula. -/
theorem tableau_correct (f : Formula P) : Accepts read f w ↔ Holds read w f 0 := by
  constructor
  · rintro ⟨run,start,edges,recur⟩
    exact (truth_lemma read w f run edges recur f f.member_self 0).mp (of_decide_eq_true start)
  · intro holds
    exact ⟨truth read w f,decide_eq_true ((in_truth read w f.member_self 0).mpr holds),
      truth_legal read w f,truth_fair read w f⟩

namespace Controls
def bit (v : Bool) (_ : Unit) := v
def waiting : Formula Unit := .untilF .top (.atom ())
def promise : State waiting := ⟨{.top,waiting},by decide⟩

/-- The constant promise satisfies every local condition on the all-false
word. The required until discharge is never visited. No other accepting
run exists on that word either. -/
theorem forever_postponed :
    initial waiting promise = true ∧
    (∀ n : Nat, edge bit waiting promise ((fun _ : Nat => false) n) promise = true) ∧
    (∃ j : Obligation waiting, ∀ t : Nat, accepting waiting j ((fun _ : Nat => promise) t) = false) ∧
    ¬ Accepts bit waiting (fun _ => false) := by
  refine ⟨by decide,fun _ => ?_,⟨⟨waiting,by decide⟩,fun _ => ?_⟩,?_⟩
  · change edge bit waiting promise false promise = true
    decide
  · change accepting waiting ⟨waiting,by decide⟩ promise = false
    decide
  · rw [tableau_correct]
    simp [waiting,Holds,Until,bit]

theorem initial_letter_and_next :
    Accepts bit (.atom ()) (fun t => decide (t = 0)) ∧
      ¬ Accepts bit (.next (.atom ())) (fun t => decide (t = 0)) := by
  rw [tableau_correct,tableau_correct]
  exact ⟨rfl,Bool.noConfusion⟩

theorem weak_permits_infinite_wait :
    Accepts bit (.weakUntil .top (.atom ())) (fun _ => false) ∧
    ¬ Accepts bit (.untilF .top (.atom ())) (fun _ => false) := by
  refine ⟨(tableau_correct ..).mpr ((weakUntil_iff ..).mpr (.inr (fun _ => trivial))),forever_postponed.2.2.2⟩

/-- On a recurring signal, each suffix has a future hit, but no suffix
consists entirely of hits. -/
theorem recurrent_is_not_eventually_permanent :
    let flasher := fun n : Nat => decide (n % 2 = 0)
    Accepts bit (.always (.eventually (.atom ()))) flasher ∧
      ¬ Accepts bit (.eventually (.always (.atom ()))) flasher := by
  dsimp only
  rw [tableau_correct,tableau_correct,always_iff,eventually_iff]
  constructor
  · intro offset
    rw [eventually_iff]
    by_cases even : offset % 2 = 0
    · exact ⟨0,by simpa [Holds,bit] using even⟩
    · refine ⟨1,?_⟩
      change decide ((0+offset+1) % 2 = 0) = true
      exact decide_eq_true (by omega)
  · rintro ⟨offset,permanent⟩
    have at0 := (always_iff ..).mp permanent 0
    have at1 := (always_iff ..).mp permanent 1
    change decide ((0+offset+0) % 2 = 0) = true at at0
    change decide ((0+offset+1) % 2 = 0) = true at at1
    have zero := of_decide_eq_true at0
    have one := of_decide_eq_true at1
    omega

end Controls

end Mettapedia.Logic.FutureLTL
