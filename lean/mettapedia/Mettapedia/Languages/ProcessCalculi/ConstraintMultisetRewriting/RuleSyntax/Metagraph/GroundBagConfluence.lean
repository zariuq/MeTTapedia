module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.BagMemberSearch
public import Mettapedia.Logic.Relation.Normalization
public import Mathlib.Data.Multiset.Lattice
/-! # A decidable critical-pair test for rank-decreasing ground bag rules
Two ground inputs can coexist precisely above their pointwise maximum.
Rejoining at that minimum lifts to every larger bag by keeping its surplus.
The finite fragment decreasing for an additive natural-number ranking admits an exact confluence check.
A rule may preserve or increase the number of atoms. A rejected ranking is not a nonconfluence witness. This is
not an order-independence test for unrestricted graph rules, effects or
the sequence of answers published by an evaluator. -/

@[expose] public section

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence
open Relation
open Mettapedia.Logic.Relation (Confluent IsNormal)
open CollectionMembers
variable {A : Type} [DecidableEq A]
abbrev Rule (A : Type) := List A × List A
abbrev Bag (A : Type) := Multiset A

def Step (rs : List (Rule A)) (s t : Bag A) : Prop :=
  ∃ r ∈ rs, ∃ rest : Bag A, s = (r.1 : Bag A)+rest ∧ t = (r.2 : Bag A)+rest

def issue (r : Rule A) (s : Bag A) : Bag A := (r.2 : Bag A) + (s - (r.1 : Bag A))

def next (rs : List (Rule A)) (s : Bag A) : List (Bag A) :=
  rs.filterMap fun r => if (r.1 : Bag A) ≤ s then some (issue r s) else none

theorem next_exact (rs : List (Rule A)) (s t : Bag A) : t ∈ next rs s ↔ Step rs s t := by
  constructor
  · intro h; obtain ⟨r,rule,found⟩ := List.mem_filterMap.mp h
    split at found
    · obtain rfl := Option.some.inj found
      exact ⟨r,rule,_,(add_tsub_cancel_of_le ‹_›).symm,rfl⟩
    · contradiction
  · rintro ⟨r,rule,rest,rfl,rfl⟩
    exact List.mem_filterMap.mpr ⟨r,rule,by simp [issue,Multiset.zero_le]⟩

/-- This source step uses exactly the occurrences selected by the concrete
list walk; the critical-pair test compares endpoints, not their counts. -/
theorem step_choices (rs : List (Rule A)) (xs : List A) (t : Bag A) :
    Step rs (xs : Bag A) t ↔ ∃ r ∈ rs, ∃ rest,
      (r.1,rest) ∈ (search r.1.length xs).map observe ∧ t = (r.2 : Bag A)+rest := by
  simp only [Step,answers_iff]

def score (w : A → Nat) (s : Bag A) := (s.map w).sum

def decreasesBy (w : A → Nat) (rs : List (Rule A)) :=
  rs.all fun r => decide (score w r.2 < score w r.1)

def decreasing (rs : List (Rule A)) := decreasesBy (fun _ => 1) rs

omit [DecidableEq A] in
@[simp] theorem score_unit (s : Bag A) : score (fun _ => 1) s = s.card := by simp [score]

omit [DecidableEq A] in
theorem reduces_score {w : A → Nat} {rs : List (Rule A)} (dec : decreasesBy w rs = true) {s t : Bag A}
    (h : Step rs s t) : score w t < score w s := by
  obtain ⟨r,inside,rest,rfl,rfl⟩ := h
  have d := of_decide_eq_true ((List.all_eq_true.mp dec) _ inside)
  simpa only [score,Multiset.map_add,Multiset.sum_add,add_lt_add_iff_right] using
    (show score w (r.2 : Bag A) + score w rest < score w (r.1 : Bag A) + score w rest from Nat.add_lt_add_right d _)

omit [DecidableEq A] in
theorem reduces_card {rs : List (Rule A)} (dec : decreasing rs = true) {s t : Bag A} (h : Step rs s t) :
    t.card < s.card := by simpa using reduces_score (w := fun _ => 1) dec h

/-- Includes early stops. Empty is not evidence that a budgeted exploration
completed; decreasing inputs provide the separate completeness bound. -/
def reach (rs : List (Rule A)) : Nat → Bag A → List (Bag A)
  | 0,s => [s]
  | k+1,s => s :: (next rs s).flatMap (reach rs k)

theorem reach_sound {rs : List (Rule A)} {k : Nat} {s t : Bag A} (h : t ∈ reach rs k s) :
    ReflTransGen (Step rs) s t := by
  induction k generalizing s with
  | zero => obtain rfl := List.mem_singleton.mp h; exact .refl
  | succ k ih =>
    rcases List.mem_cons.mp h with rfl|inside
    · exact .refl
    · obtain ⟨u,first,tail⟩ := List.mem_flatMap.mp inside
      exact .head ((next_exact ..).mp first) (ih tail)

theorem reach_complete_by {w : A → Nat} {rs : List (Rule A)} (d : decreasesBy w rs = true) (k : Nat) (s t : Bag A)
    (bound : score w s ≤ k) (run : ReflTransGen (Step rs) s t) : t ∈ reach rs k s := by
  induction k generalizing s with
  | zero =>
    rcases run.cases_head with rfl|⟨u,step,_⟩
    · exact .head _
    · have h := reduces_score d step; omega
  | succ k ih =>
    rcases run.cases_head with rfl|⟨u,step,tail⟩
    · exact .head _
    · have h := reduces_score d step
      exact .tail _ (List.mem_flatMap.mpr ⟨u,(next_exact ..).mpr step,ih u (by omega) tail⟩)

def joinableBy (w : A → Nat) (rs : List (Rule A)) (l r : Bag A) :=
  (reach rs (score w l) l).any fun t => decide (t ∈ reach rs (score w r) r)

theorem joinable_exact {w : A → Nat} (rs : List (Rule A)) (d : decreasesBy w rs = true) (l r : Bag A) :
    joinableBy w rs l r = true ↔ Join (ReflTransGen (Step rs)) l r := by
  simp only [joinableBy,List.any_eq_true,decide_eq_true_eq]
  exact ⟨fun ⟨t,a,b⟩ => ⟨t,reach_sound a,reach_sound b⟩,fun ⟨t,a,b⟩ =>
    ⟨t,reach_complete_by d _ _ _ (by rfl) a,reach_complete_by d _ _ _ (by rfl) b⟩⟩

def minimum (u v : Rule A) : Bag A := (u.1 : Bag A) ⊔ (v.1 : Bag A)
def checkBy (w : A → Nat) (rs : List (Rule A)) :=
  decreasesBy w rs && rs.all fun u => rs.all fun v =>
    let m := minimum u v
    joinableBy w rs (issue u m) (issue v m)

def check (rs : List (Rule A)) := checkBy (fun _ => 1) rs

omit [DecidableEq A] in
theorem frame_step {rs : List (Rule A)} {s t : Bag A} (step : Step rs s t) (w : Bag A) :
    Step rs (s+w) (t+w) := by
  obtain ⟨r,h,rest,rfl,rfl⟩ := step
  exact ⟨r,h,rest+w,add_assoc ..,add_assoc ..⟩

omit [DecidableEq A] in
theorem frame_run {rs : List (Rule A)} {s t : Bag A} (run : ReflTransGen (Step rs) s t) (w : Bag A) :
    ReflTransGen (Step rs) (s+w) (t+w) := by
  induction run with
  | refl => exact .refl
  | tail _ step ih => exact ih.tail (frame_step step w)

private theorem active {rs : List (Rule A)} {r : Rule A} (inside : r ∈ rs) (s : Bag A)
    (ok : (r.1 : Bag A) ≤ s) : Step rs s (issue r s) := by
  exact (next_exact ..).mp (List.mem_filterMap.mpr ⟨r,inside,by simp [ok]⟩)

theorem local_of_check {w : A → Nat} {rs : List (Rule A)} (accepted : checkBy w rs = true)
    (s x y : Bag A) (first : Step rs s x) (second : Step rs s y) :
    Join (ReflTransGen (Step rs)) x y := by
  simp only [checkBy,Bool.and_eq_true,List.all_eq_true] at accepted
  obtain ⟨u,memU,l,hsl,rfl⟩ := first
  obtain ⟨v,memV,r,hsr,rfl⟩ := second
  let m := minimum u v
  have a : (u.1 : Bag A) ≤ m := le_sup_left
  have b : (v.1 : Bag A) ≤ m := le_sup_right
  have bound : m ≤ s := sup_le (Multiset.le_iff_exists_add.mpr ⟨l,hsl⟩) (Multiset.le_iff_exists_add.mpr ⟨r,hsr⟩)
  obtain ⟨extra,h⟩ := Multiset.le_iff_exists_add.mp bound
  have extend_ (q : Rule A) (z : Bag A) (enabled : (q.1 : Bag A) ≤ m) (old : s = (q.1 : Bag A)+z) :
      issue q m + extra = (q.2 : Bag A)+z := by
    obtain ⟨left,part⟩ := Multiset.le_iff_exists_add.mp enabled
    have same : z = left+extra := add_left_cancel (a := (q.1 : Bag A)) (by rw [← add_assoc,← part,← h,← old])
    simp [issue,part,same,add_assoc]
  obtain ⟨end_,ex,ey⟩ := (joinable_exact _ accepted.1 _ _).mp (accepted.2 u memU v memV)
  exact ⟨end_+extra,extend_ u l a hsl ▸ frame_run ex extra,extend_ v r b hsr ▸ frame_run ey extra⟩

theorem check_by_exact (w : A → Nat) (rs : List (Rule A)) :
    checkBy w rs = true ↔ decreasesBy w rs = true ∧ Confluent (Step rs) := by
  constructor
  · intro ok
    have dec := ((Bool.and_eq_true ..).mp ok).1
    refine ⟨dec,Mettapedia.Logic.Relation.confluent_of_accessible_forks ?_ (local_of_check ok)⟩
    intro s
    exact (Subrelation.wf (fun h => reduces_score dec h) (measure (score w)).wf).apply s
  · rintro ⟨d,conf⟩
    simp only [checkBy,d,Bool.true_and,List.all_eq_true]
    intro u hu v hv
    apply (joinable_exact rs d _ _).mpr
    exact conf (minimum u v) _ _ (.single (active hu _ le_sup_left)) (.single (active hv _ le_sup_right))

theorem check_exact (rs : List (Rule A)) :
    check rs = true ↔ decreasing rs = true ∧ Confluent (Step rs) :=
  check_by_exact (fun _ => 1) rs

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Metagraph.GroundBagConfluence
