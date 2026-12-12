module

meta import MeTTailCore.Tools.ReprMatchers
public import Mathlib.Data.Multiset.UnionInter
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic

/-! # The minimum physical single-occurrence writes between two counted states
The observer is the multiset of atom values at each visited state, and
the interface inserts or removes one occurrence per successful call.
This is not a lower bound for swapping a persistent root, changing a
count in place, or preserving individual copy IDs. The old/new list
difference supplies the independent executable specification of a move. -/

@[expose] public section
namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMoveCost
variable {A : Type} [DecidableEq A]

inductive Op (A : Type) where | add (a : A) | remove (a : A)
  deriving DecidableEq
derive_exposed_repr _root_.Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMoveCost.Op

def step (s : Multiset A) : Op A → Option (Multiset A)
  | .add a => some (a ::ₘ s)
  | .remove a => if a ∈ s then some (s.erase a) else none

def run (s : Multiset A) : List (Op A) → Option (Multiset A)
  | [] => some s
  | e::es => (step s e).bind (run · es)

def adds (es : List (Op A)) : Multiset A := es.filterMap fun | .add a => some a | _ => none
def removes (es : List (Op A)) : Multiset A := es.filterMap fun | .remove a => some a | _ => none

theorem conservation {s t : Multiset A} {es : List (Op A)} (ok : run s es = some t) :
    t + removes es = s + adds es := by
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    obtain ⟨mid,one,rest⟩ := Option.bind_eq_some_iff.mp ok
    have later := ih rest
    cases e with
    | add a =>
      cases one
      change t + removes es = s + (a ::ₘ adds es)
      simpa only [Multiset.cons_add,Multiset.add_cons] using later
    | remove a =>
      change (if a ∈ s then some (s.erase a) else none) = some mid at one; split at one
      · cases one
        change t + (a ::ₘ removes es) = s + adds es
        rw [Multiset.add_cons,later,← Multiset.cons_add,Multiset.cons_erase ‹_›]
      · contradiction

/-- Every excess removal is paired with an excess insertion of that very
value. A program cannot pay for an unnecessary edit of one atom by
omitting a necessary edit of another. -/
theorem exact_excess {s t : Multiset A} {es : List (Op A)} (ok : run s es = some t) :
    ∃ extra : Multiset A, removes es = (s-t)+extra ∧ adds es = (t-s)+extra := by
  have bal := conservation ok
  have le : s-t ≤ removes es := by
    apply Multiset.le_iff_count.mpr
    intro a; have h := congrArg (Multiset.count a) bal
    simp only [Multiset.count_add] at h; rw [Multiset.count_sub]; omega
  obtain ⟨extra,h⟩ := Multiset.le_iff_exists_add.mp le
  refine ⟨extra,h,?_⟩
  ext a; have eq := congrArg (Multiset.count a) bal; rw [h] at eq
  simp only [Multiset.count_add,Multiset.count_sub] at eq ⊢; omega

def plan (old new_ : List A) : List (Op A) :=
  (old.diff new_).map Op.remove ++ (new_.diff old).map Op.add

theorem append (s : Multiset A) (first second : List (Op A)) :
    run s (first++second) = (run s first).bind (run · second) := by
  induction first generalizing s with
  | nil => rfl
  | cons e es ih => simp only [List.cons_append,run]; cases step s e <;> simp [ih]

theorem take_all (xs : List A) (rest : Multiset A) :
    run ((xs : Multiset A)+rest) (xs.map Op.remove) = some rest := by
  induction xs with
  | nil => simp [run]
  | cons x xs ih =>
    simp [run,step,← Multiset.cons_coe,Multiset.cons_add,ih]

theorem add_all (xs : List A) (rest : Multiset A) :
    run rest (xs.map Op.add) = some ((xs : Multiset A)+rest) := by
  induction xs generalizing rest with
  | nil => simp [run]
  | cons x xs ih => simp [run,step,ih,← Multiset.cons_coe,Multiset.add_cons,Multiset.cons_add]

theorem frame {s t : Multiset A} {es : List (Op A)} (ok : run s es = some t) (rest : Multiset A) :
    run (s+rest) es = some (t+rest) := by
  induction es generalizing s with
  | nil => cases ok; rfl
  | cons e es ih =>
    obtain ⟨mid,one,tail⟩ := Option.bind_eq_some_iff.mp ok
    apply Option.bind_eq_some_iff.mpr
    refine ⟨mid+rest,?_,ih tail⟩
    cases e with
    | add a => cases one; simp [step,Multiset.cons_add]
    | remove a =>
      change (if a ∈ s then some (s.erase a) else none) = some mid at one
      split at one
      · cases one
        simp [step,Multiset.mem_add,‹a ∈ s›,Multiset.erase_add_left_pos]
      · contradiction

theorem plan_reaches (old new_ : List A) :
    run (old : Multiset A) (plan old new_) = some (new_ : Multiset A) := by
  let common := (old : Multiset A) ∩ (new_ : Multiset A)
  have oldEq : (↑(old.diff new_) : Multiset A)+common = old := Multiset.sub_add_inter _ _
  have newEq : (↑(new_.diff old) : Multiset A)+common = new_ := by
    simpa [common,Multiset.inter_comm] using Multiset.sub_add_inter (new_ : Multiset A) (old : Multiset A)
  rw [plan,append,← oldEq, take_all]
  simp only [Option.bind_some,add_all,newEq]

theorem plan_counts (old new_ : List A) :
    removes (plan old new_) = (old : Multiset A)-new_ ∧ adds (plan old new_) = (new_ : Multiset A)-old := by
  simp [plan,removes,adds,List.filterMap_map]

def tariff (w : A → Nat) (s : Multiset A) := (s.map w).sum
omit [DecidableEq A] in
private theorem tariff_add (w : A → Nat) (s t : Multiset A) : tariff w (s+t) = tariff w s + tariff w t := by
  simp [tariff]

def cost (add remove : A → Nat) (es : List (Op A)) := tariff add (adds es) + tariff remove (removes es)

theorem weighted_gap (old new_ : List A) {es : List (Op A)} (ok : run (old : Multiset A) es = some (new_ : Multiset A))
    (add remove : A → Nat) :
    ∃ extra : Multiset A, cost add remove es = cost add remove (plan old new_) +
      tariff add extra + tariff remove extra := by
  obtain ⟨extra,rr,aa⟩ := exact_excess ok
  obtain ⟨pr,pa⟩ := plan_counts old new_
  refine ⟨extra,?_⟩; simp only [cost,aa,rr,pr,pa,tariff_add]; omega

theorem minimum_cost (old new_ : List A) {es : List (Op A)} (ok : run (old : Multiset A) es = some (new_ : Multiset A))
    (add remove : A → Nat) : cost add remove (plan old new_) ≤ cost add remove es := by
  obtain ⟨_,eq⟩ := weighted_gap old new_ ok add remove; omega

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.ProjectionMoveCost
