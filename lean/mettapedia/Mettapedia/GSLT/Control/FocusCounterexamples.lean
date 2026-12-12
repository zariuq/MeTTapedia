module

public import Mettapedia.GSLT.Control.FocusContextDecision

/-! # Constructive failures of sequential evaluation-context specifications -/

@[expose] public section

set_option autoImplicit false
namespace Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
open Declaration (FieldContext)

def Regular (rows : List FieldContext) : Prop :=
  ∀ r ∈ rows, r.hole ∉ r.prerequisites ∧ r.prerequisites.Nodup

def Separated (a b : FieldContext) : Prop :=
  a.hole ∈ b.prerequisites ∨ b.hole ∈ a.prerequisites

instance (a b : FieldContext) : Decidable (Separated a b) := by unfold Separated; infer_instance

def overlap? : List FieldContext → Option (FieldContext × FieldContext)
  | [] => none
  | r :: rs => match rs.find? (fun s => decide (¬ Separated r s)) with
    | some s => some (r,s)
    | none => overlap? rs

theorem no_overlap (rows : List FieldContext) : overlap? rows = none ↔ rows.Pairwise Separated := by
  induction rows with
  | nil => simp [overlap?]
  | cons r rs ih =>
    cases h : rs.find? (fun s => decide (¬ Separated r s)) with
    | none =>
      have each : ∀ s ∈ rs, Separated r s := by simpa using List.find?_eq_none.mp h
      rw [overlap?,h,List.pairwise_cons]
      exact ⟨fun ok => ⟨each,ih.mp ok⟩,fun ok => ih.mpr ok.2⟩
    | some s =>
      have bad := List.find?_some h
      have conflict : ¬Separated r s := by simpa only [decide_eq_true_eq] using bad
      have failed : ¬ ∀ s ∈ rs, Separated r s := fun each => conflict (each s (List.mem_of_find?_eq_some h))
      rw [overlap?,h]
      simp [List.pairwise_cons,failed]

private theorem clash_split {a b : FieldContext} {rows : List FieldContext} (ok : overlap? rows = some (a,b)) :
    ¬ Separated a b ∧ ∃ xs ys zs, rows = xs ++ a :: (ys ++ b :: zs) := by
  induction rows with
  | nil => cases ok
  | cons r rs ih =>
    cases h : rs.find? (fun s => decide (¬ Separated r s)) with
    | none =>
      rw [overlap?,h] at ok
      obtain ⟨clash,xs,ys,zs,eq⟩ := ih ok
      exact ⟨clash,r :: xs,ys,zs,congrArg (r :: ·) eq⟩
    | some s =>
      rw [overlap?,h] at ok; cases ok
      have clash := List.find?_some h
      obtain ⟨ys,zs,eq⟩ := List.append_of_mem (List.mem_of_find?_eq_some h)
      exact ⟨by simpa only [decide_eq_true_eq] using clash,[],ys,zs,congrArg (a :: ·) eq⟩

def twoPending (i j k : Nat) := k == i || k == j
def outside (settled : List Nat) (k : Nat) := !settled.contains k

local instance (r : FieldContext) (p : Nat → Bool) : Decidable (r.active p) := by
  unfold FieldContext.active; infer_instance

private theorem offers_cons (r : FieldContext) (rs : List FieldContext) (pending : Nat → Bool) :
    offers (r :: rs) pending = if r.active pending then r.hole :: offers rs pending else offers rs pending := by
  have eq : (pending r.hole && r.prerequisites.all (fun k => !pending k)) = true ↔ r.active pending := by
    simp [FieldContext.active]
  by_cases work : r.active pending
  · rw [ite_eq_left work]
    simp only [offers,List.filterMap_cons,eq.mpr work,ite_true]
  · rw [ite_eq_right work]
    simp only [offers,List.filterMap_cons,mt eq.mp work,Bool.false_eq_true,ite_false]


private theorem offers_append (xs ys : List FieldContext) (pending : Nat → Bool) :
    offers (xs ++ ys) pending = offers xs pending ++ offers ys pending := List.filterMap_append

private theorem offers_perm {xs ys : List FieldContext} (p : xs.Perm ys) (pending : Nat → Bool) :
    (offers xs pending).Perm (offers ys pending) := p.filterMap _

theorem overlap_witness {rows : List FieldContext} (valid : Regular rows) {a b : FieldContext}
    (found : overlap? rows = some (a,b)) : 2 ≤ (offers rows (twoPending a.hole b.hole)).length := by
  obtain ⟨clash,xs,ys,zs,rfl⟩ := clash_split found
  have one := (valid a (by simp)).1
  have two := (valid b (by simp)).1
  simp only [Separated,not_or] at clash
  have l : a.active (twoPending a.hole b.hole) := by
    refine ⟨by simp [twoPending],fun k mem => ?_⟩
    simp [twoPending,show k ≠ a.hole from fun e => one (e ▸ mem),show k ≠ b.hole from fun e => clash.2 (e ▸ mem)]
  have r : b.active (twoPending a.hole b.hole) := by
    refine ⟨by simp [twoPending],fun k mem => ?_⟩
    simp [twoPending,show k ≠ a.hole from fun e => clash.1 (e ▸ mem),show k ≠ b.hole from fun e => two (e ▸ mem)]
  rw [offers_append,offers_cons,ite_eq_left l,offers_append,offers_cons,ite_eq_left r]
  simp only [List.length_append,List.length_cons]; omega

private theorem empty_iff (rs : List FieldContext) (pending : Nat → Bool) :
    offers rs pending = [] ↔ ∀ r ∈ rs, ¬r.active pending := by
  induction rs with
  | nil => simp [offers]
  | cons r rs ih =>
    rw [offers_cons]
    by_cases active : r.active pending <;> simp [active,ih]

/-- At the reported cut the earlier fields are settled, a demanded field
is still pending, and no context can focus it or any other pending field. -/
def Gap (rows : List FieldContext) (settled : List Nat) : Prop :=
  (∃ r ∈ rows, r.hole ∉ settled) ∧ offers rows (outside settled) = []

private theorem stuck {rows : List FieldContext} {before cut : List Nat} (n : Nat)
    (len : rows.length = n) (prior : before.Nodup) (valid : Regular rows) (sep : rows.Pairwise Separated)
    (earlier : ∀ r ∈ rows, before ⊆ r.prerequisites)
    (err : scanResult before rows n = .error cut) : before ⊆ cut ∧ Gap rows cut := by
  induction n generalizing rows before with
  | zero => cases err
  | succ n ih =>
    cases found : rows.find? (nextAt before) with
    | none =>
      rw [scanResult,found] at err
      injection err with equal
      subst cut
      obtain ⟨r,mem⟩ := List.exists_mem_of_ne_nil rows (fun e => by simp [e] at len)
      refine ⟨fun _ h => h,⟨r,mem,fun h => (valid r mem).1 (earlier r mem h)⟩,(empty_iff ..).mpr ?_⟩
      intro s hs active
      have guard : s.prerequisites ⊆ before := fun i m => by simpa [outside] using active.2 i m
      have perm := (List.perm_ext_iff_of_nodup (valid s hs).2 prior).mpr
        (fun i => ⟨fun h => guard h, fun h => earlier s hs h⟩)
      have yes : nextAt before s = true := by simp [nextAt,perm,show s.hole ∉ before from fun h => (valid s hs).1 (earlier s hs h)]
      exact (List.find?_eq_none.mp found s hs) yes
    | some r =>
      have mem := List.mem_of_find?_eq_some found
      have active : r.prerequisites.Perm before ∧ r.hole ∉ before := of_decide_eq_true
        (show nextAt before r = true from List.find?_some found)
      have reordered := List.perm_cons_erase mem
      have sep' := List.pairwise_cons.mp (sep.perm reordered (by intro a b pair; exact pair.symm))
      have member (s) (hs : s ∈ rows.erase r) : s ∈ rows := reordered.mem_iff.mpr (List.mem_cons_of_mem _ hs)
      have future (s) (hs : s ∈ rows.erase r) : before ++ [r.hole] ⊆ s.prerequisites := by
        intro i hi
        rcases List.mem_append.mp hi with old | new_
        · exact earlier s (member _ hs) old
        · obtain rfl : i = r.hole := by simpa using new_
          rcases sep'.1 s hs with guard | guard
          · exact guard
          · exact ((valid s (member _ hs)).1 (earlier s (member _ hs) (active.1.mem_iff.mp guard))).elim
      have nextPrior : (before ++ [r.hole]).Nodup := List.nodup_append_comm.mpr (List.nodup_cons.mpr ⟨active.2,prior⟩)
      have nextLen : (rows.erase r).length = n := by simp [List.length_erase_of_mem mem,len]
      cases tail : scanResult (before ++ [r.hole]) (rows.erase r) n with
      | ok order => simp [scanResult,found,tail,Except.map] at err
      | error stop =>
        obtain rfl : stop = cut := by simpa [scanResult,found,tail,Except.map] using err
        obtain ⟨seen,⟨s,hs,miss⟩,empty⟩ := ih nextLen nextPrior (fun a ha => valid a (member _ ha)) sep'.2 future tail
        have retired : r.hole ∈ stop := seen (by simp)
        have unmoved : ¬ r.active (outside stop) := fun work => by simpa [outside,retired] using work.1
        refine ⟨fun _ hi => seen (List.mem_append_left _ hi),⟨s,member _ hs,miss⟩,?_⟩
        have perm := offers_perm reordered (outside stop)
        simpa [offers_cons,unmoved,empty] using perm

inductive Decision where
  | sequential (order : List Nat)
  | overlap (first second : Nat)
  | uncovered (settled : List Nat)
  deriving DecidableEq, Repr

def classify (rows : List FieldContext) : Decision :=
  match overlap? rows with
  | some (a,b) => .overlap a.hole b.hole
  | none => match scanResult [] rows rows.length with
    | .ok order => .sequential order
    | .error cut => .uncovered cut

def Meaning (rows : List FieldContext) (order : List Nat) : Prop :=
  ∀ pending, offers rows pending = (order.find? pending).toList

theorem gap_refutes {rows : List FieldContext} (valid : Regular rows) {settled : List Nat} (gap : Gap rows settled)
    (order : List Nat) : ¬ Meaning rows order := by
  intro agrees
  obtain ⟨⟨r,mem,miss⟩,empty⟩ := gap
  let single := fun k : Nat => k == r.hole
  have active : r.active single := ⟨by simp [single],fun i hi => by
    simp [single,show i ≠ r.hole from fun e => (valid r mem).1 (e ▸ hi)]⟩
  have present : r.hole ∈ offers rows single := by
    obtain ⟨xs,ys,eq⟩ := List.append_of_mem mem
    rw [eq,offers_append,offers_cons,ite_eq_left active]; simp
  rw [agrees] at present
  have inOrder : r.hole ∈ order := List.mem_of_find?_eq_some (by simpa using present)
  rw [agrees] at empty
  cases h : order.find? (outside settled) with
  | none => exact (List.find?_eq_none.mp h _ inOrder) (by simp [outside,miss])
  | some k => simp [h] at empty

theorem decision_sound (rows : List FieldContext) (valid : Regular rows) :
    match classify rows with
    | .sequential order => Represents rows order ∧ Meaning rows order
    | .overlap a b => 2 ≤ (offers rows (twoPending a b)).length ∧ ∀ order, ¬ Meaning rows order
    | .uncovered cut => Gap rows cut ∧ ∀ order, ¬ Meaning rows order := by
  unfold classify
  cases h : overlap? rows with
  | some pair =>
    obtain ⟨a,b⟩ := pair
    have two := overlap_witness valid h
    refine ⟨two,fun order agrees => ?_⟩
    rw [agrees] at two
    cases choice : order.find? (twoPending a.hole b.hole) <;> simp [choice] at two
  | none =>
    cases result : scanResult [] rows rows.length with
    | ok order =>
      have picked : extract rows = some order := congrArg Except.toOption result
      have canonical := (extract_iff ..).mp picked
      exact ⟨canonical,offers_exact ((recover_iff ..).mpr canonical)⟩
    | error cut =>
      have gap := (stuck _ rfl (by simp) valid ((no_overlap ..).mp h) (by simp) result).2
      exact ⟨gap,gap_refutes valid gap⟩

/-- Semantic completeness for the entire flat one-hole signature. An
equivalent sequential strategy exists exactly when the algorithm returns
one, even if a proposed sequence is allowed to repeat positions. -/
theorem serializable_iff (rows : List FieldContext) (valid : Regular rows) :
    (∃ order, classify rows = .sequential order) ↔ ∃ order, Meaning rows order := by
  have sound := decision_sound rows valid
  cases h : classify rows with
  | sequential order => rw [h] at sound; exact ⟨fun _ => ⟨_,sound.2⟩,fun _ => ⟨_,rfl⟩⟩
  | overlap a b | uncovered a =>
    rw [h] at sound
    constructor
    · rintro ⟨_,bad⟩; cases bad
    · rintro ⟨o,good⟩; exact (sound.2 o good).elim

theorem classify_iff {rows : List FieldContext} (valid : Regular rows) (order : List Nat) :
    classify rows = .sequential order ↔ Represents rows order := by
  have law := decision_sound rows valid
  cases h : classify rows with
  | sequential os =>
    rw [h] at law
    constructor
    · rintro ⟨⟩; exact law.1
    · intro target
      exact congrArg Decision.sequential (Option.some.inj (((recover_iff ..).mpr law.1).symm.trans ((recover_iff ..).mpr target)))
  | overlap a b | uncovered a =>
    rw [h] at law
    constructor
    · intro impossible; cases impossible
    · intro target; exact (law.2 order (offers_exact ((recover_iff ..).mpr target))).elim

end Mettapedia.GSLT.Control.AuthoredEvaluation.Focus
