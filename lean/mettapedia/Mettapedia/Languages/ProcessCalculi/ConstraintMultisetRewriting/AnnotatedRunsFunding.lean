module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRunsMetering

/-!
# Lifting a run into a funded store

Choose distinct occurrences for the initial purse outside the initial
store and the run's outputs. If the observations cannot see the fuel, a
run that fits the purse can use those occurrences in any prescribed order.
The final store contains precisely the unspent suffix beside the original
result. The matching equations of the extra takes preserve all solutions.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns

open MeTTaCalculus.OccurrenceCommits (mem_fire)
open GuardFreeProcessOrders (SameUpTo)

universe uT uS uO
variable {T : Type uT} {S : Type uS} {O : Type uO} [DecidableEq O]
  (A : SubstitutionAction T S) (label : O → T) (token : T)
  (price : Firing T S O → ℕ)

/-- Splitting a purse in firing order gives the actual selection for each extra take. -/
def payments : List O → List (Firing T S O) → List (Firing T S O × List O)
  | _, [] => []
  | purse, f :: rest =>
    (f, purse.take (price f)) :: payments (purse.drop (price f)) rest

omit [DecidableEq O] in
theorem payments_exact (w : List (Firing T S O)) (purse : List O)
    (fits : (w.map price).sum ≤ purse.length) :
    (payments price purse w).map Prod.fst = w ∧
      ∀ p ∈ payments price purse w, p.2.length = price p.1 := by
  induction w generalizing purse with
  | nil => simp [payments]
  | cons f rest ih =>
    simp only [List.map_cons, List.sum_cons] at fits
    obtain ⟨same, sizes⟩ := ih (purse.drop (price f)) (by rw [List.length_drop]; omega)
    simp only [payments, List.map_cons, same, List.forall_mem_cons, List.length_take]
    exact ⟨trivial, min_eq_left (by omega), sizes⟩

/-- At a single store, selected fuel that conflicts with no other input
suffices to pay for a valid firing. -/
theorem valid_metered_of_available {C : Configuration T O} {f : Firing T S O} {fuel : List O}
    (valid : f.Valid A label C) (distinct : fuel.Nodup) (labelled : ∀ o ∈ fuel, label o = token)
    (present : fuel.toFinset ⊆ C.present)
    (free : Disjoint f.selection.taken.toFinset fuel.toFinset)
    (kept : Disjoint fuel.toFinset f.selection.read.toFinset) :
    (f.metered token fuel).Valid A label C := by
  have models := metered_problem_models A label token (C := C) (f := f) labelled valid.firing.take_length
  have enabled := valid.firing.occurrences
  refine ⟨⟨List.nodup_append.mpr ⟨valid.firing.take_distinct, distinct, ?_⟩,
    valid.firing.output_distinct, ?_, valid.firing.read_length, valid.firing.outputs,
    ⟨?_, enabled.kept_subset, ?_, enabled.fresh, by simp [Firing.metered, Selection.commit]⟩,
    ?_, ?_⟩, ?_⟩
  · simpa only [List.mem_toFinset] using Finset.disjoint_iff_ne.mp free
  · simp [Firing.metered, valid.firing.take_length]
  · simp only [Firing.metered, Selection.commit, List.toFinset_append]
    exact Finset.union_subset_iff.mpr ⟨enabled.taken_subset, present⟩
  · simp only [Firing.metered, Selection.commit, List.toFinset_append]
    exact Finset.disjoint_union_left.mpr ⟨enabled.apart, kept⟩
  · obtain ⟨σ, solved⟩ := valid.firing.consistent
    exact ⟨σ, (models σ).mpr solved⟩
  · exact fun check member σ solved => valid.firing.checks check member σ ((models σ).mp solved)
  · exact fun query member σ solved => valid.observations query member σ ((models σ).mp solved)

/-- Adding unspent rows never collides with a result if the old and new
occurrences of the ordinary firing avoid all the reserved identities. -/
theorem result_disjoint {C : Configuration T O} {f : Firing T S O} {frame : Finset O}
    (apart : Disjoint C.present frame) (fresh : Disjoint f.selection.made.toFinset frame) :
    Disjoint (f.result label C).present frame := by
  refine Finset.disjoint_left.mpr fun o member reserved => ?_
  rcases (mem_fire (store := C.present) (c := f.selection.commit (T := T))).mp member with ⟨inC, _⟩ | made
  · exact Finset.disjoint_left.mp apart inC reserved
  · exact Finset.disjoint_left.mp fresh made reserved

def supplied (C : Configuration T O) (purse : List O) : Configuration T O :=
  ⟨C.equations, C.present ∪ purse.toFinset⟩

/-- **Funding a run.** The payments, in any chosen purse order, lift
the whole run. In particular a paid prefix never blocks a subsequent
guard by removing fuel that the guard needs. -/
theorem metered_run_of_funded_blind (w : List (Firing T S O)) (C : Configuration T O) (purse : List O)
    (run : Executable A label C w) (blind : ∀ f ∈ w, FuelBlind A token f)
    (distinct : purse.Nodup) (labelled : ∀ o ∈ purse, label o = token)
    (apart : Disjoint C.present purse.toFinset)
    (unmade : ∀ f ∈ w, Disjoint f.selection.made.toFinset purse.toFinset)
    (fits : (w.map price).sum ≤ purse.length) :
    let paid := (payments price purse w).map fun x => x.1.metered token x.2
    Executable A label (supplied C purse) paid ∧
      SameUpTo A (follow label (supplied C purse) paid)
        (supplied (follow label C w) (purse.drop (w.map price).sum)) := by
  induction w generalizing C purse with
  | nil => exact ⟨run, SameUpTo.refl A _⟩
  | cons f rest ih =>
    obtain ⟨valid, later⟩ := run
    simp only [List.map_cons, List.sum_cons] at fits
    let spent := purse.take (price f)
    let left := purse.drop (price f)
    have split : spent ++ left = purse := List.take_append_drop _ _
    have decomposition : purse.toFinset = spent.toFinset ∪ left.toFinset := by
      exact (congrArg List.toFinset split).symm.trans List.toFinset_append
    have parts := List.nodup_append.mp (show (spent ++ left).Nodup from split.symm ▸ distinct)
    have before : spent.toFinset ⊆ purse.toFinset := decomposition.symm ▸ Finset.subset_union_left
    have after : left.toFinset ⊆ purse.toFinset := decomposition.symm ▸ Finset.subset_union_right
    have reserve : Disjoint spent.toFinset left.toFinset := Finset.disjoint_iff_ne.mpr
      (by simpa only [List.mem_toFinset] using parts.2.2)
    have frameLabels : ∀ o ∈ purse.toFinset, label o = token :=
      fun o mem => labelled o (List.mem_toFinset.mp mem)
    have coinLabels : ∀ o ∈ spent, label o = token :=
      fun o mem => frameLabels o (before (List.mem_toFinset.mpr mem))
    have used := Finset.disjoint_of_subset_left valid.firing.occurrences.taken_subset apart
    have kept := Finset.disjoint_of_subset_left valid.firing.occurrences.kept_subset apart
    have new := unmade f List.mem_cons_self
    have framed : f.Valid A label (supplied C purse) :=
      Firing.valid_frame_blind A label token frameLabels (blind f List.mem_cons_self) new valid
    have good := valid_metered_of_available A label token framed parts.1 coinLabels
      (before.trans Finset.subset_union_right) (Finset.disjoint_of_subset_right before used)
      (Finset.disjoint_of_subset_left before kept.symm)
    have clean := result_disjoint label apart new
    have same : SameUpTo A ((f.metered token spent).result label (supplied C purse))
        (supplied (f.result label C) left) := by
      have erased := (metered_erases A label token coinLabels good).2
      unfold supplied at erased
      rw [Firing.result_frame label f C used] at erased
      refine ⟨erased.1, erased.2.trans ?_⟩
      change ((f.result label C).present ∪ purse.toFinset) \ spent.toFinset =
        (f.result label C).present ∪ left.toFinset
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint
        (Finset.disjoint_of_subset_right before clean), decomposition]
      ext o
      have separate : o ∈ spent.toFinset → o ∈ left.toFinset → False := fun h => Finset.disjoint_left.mp reserve h
      simp only [Finset.mem_union, Finset.mem_sdiff]
      tauto
    obtain ⟨remaining, final⟩ := ih (f.result label C) left later
      (fun g mem => blind g (List.mem_cons_of_mem _ mem)) parts.2.1
      (fun o mem => frameLabels o (after (List.mem_toFinset.mpr mem)))
      (Finset.disjoint_of_subset_right after clean)
      (fun g mem => Finset.disjoint_of_subset_right after (unmade g (List.mem_cons_of_mem _ mem)))
      (by unfold left; rw [List.length_drop]; omega)
    dsimp only [payments, List.map_cons, Executable, follow, List.sum_cons]
    refine ⟨⟨good, (executable_congr A label _ same).mpr remaining⟩, ?_⟩
    unfold left at final
    rw [List.drop_drop] at final
    have via := follow_congr A label
      ((payments price left rest).map fun x => x.1.metered token x.2) same
    exact SameUpTo.trans A via final

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.AnnotatedRuns

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SkewPurse

/-!
## A compact presentation of a finite purse

A block represents one node and two equal subtrees, or one leaf.
Only the ranks of pending subtrees are needed. Spending removes a
node and exposes its children. The order of blocks affects their
representation, never solvency or the value of the remainder.
-/

def weight : ℕ → ℕ
  | 0 => 1
  | n + 1 => 1 + (weight n + weight n)

def value : List ℕ → ℕ
  | [] => 0
  | n :: rest => weight n + value rest

def spend : List ℕ → Option (List ℕ)
  | [] => none
  | 0 :: rest => some rest
  | (n + 1) :: rest => some (n :: n :: rest)

def debit : ℕ → List ℕ → Option (List ℕ)
  | 0, purse => some purse
  | n + 1, purse => (spend purse).bind (debit n)

theorem weight_eq (n : ℕ) : weight n + 1 = 2 ^ (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [weight, pow_succ _ (n + 1), ← ih]; omega

/-- A balance strictly below 2^(k+1) has a representation using at
most k+1 blocks. The rank of every one is at most k. -/
theorem compact (k n : ℕ) (fits : n < 2 ^ (k + 1)) :
    ∃ p, value p = n ∧ p.length ≤ k + 1 ∧ ∀ rank ∈ p, rank ≤ k := by
  rw [← weight_eq] at fits
  induction k generalizing n with
  | zero =>
    rw [weight] at fits
    by_cases zero : n = 0
    · exact ⟨[], zero.symm, by decide, by simp⟩
    · exact ⟨[0], by simp [value, weight]; omega, by decide, by simp⟩
  | succ k ih =>
    by_cases equal : n = weight (k + 1)
    · exact ⟨[k + 1], by simp [value, equal], by simp, by simp⟩
    rw [weight] at fits equal
    by_cases small : n ≤ weight k
    · obtain ⟨p, hp, short, low⟩ := ih n (by omega)
      exact ⟨p, hp, by omega, fun i m => Nat.le_succ_of_le (low i m)⟩
    · obtain ⟨p, hp, short, low⟩ := ih (n - weight k) (by omega)
      refine ⟨k :: p, ?_, by simp [short], ?_⟩
      · rw [value, hp]; omega
      · intro i m
        rcases List.mem_cons.mp m with rfl | m
        · exact Nat.le_succ _
        · exact Nat.le_succ_of_le (low i m)

theorem topup (more purse : List ℕ) : value (more ++ purse) = value more + value purse := by
  induction more with
  | nil => simp [value]
  | cons n rest ih => simp only [List.cons_append, value, ih, Nat.add_assoc]

/-- Binary composition of a payment gives the same residual as
sequential payment, including failure of either part. -/
theorem debit_add (m n : ℕ) (p : List ℕ) :
    debit (m + n) p = (debit m p).bind (debit n) := by
  induction m generalizing p with
  | zero => simp [debit]
  | succ m ih =>
    rw [Nat.succ_add, debit, debit]
    cases spend p with
    | none => rfl
    | some q => exact ih q

theorem spend_value {p q : List ℕ} (ok : spend p = some q) : value p = 1 + value q := by
  match p with
  | [] => cases ok
  | 0 :: rest =>
    obtain rfl := Option.some.inj ok
    rfl
  | (k + 1) :: rest =>
    obtain rfl := Option.some.inj ok
    simp only [value, weight, Nat.add_assoc]

theorem debit_value {p q : List ℕ} {n : ℕ} (ok : debit n p = some q) :
    value p = n + value q := by
  induction n generalizing p with
  | zero =>
    obtain rfl := Option.some.inj ok
    exact (Nat.zero_add _).symm
  | succ n ih =>
    rw [debit] at ok
    cases h : spend p with
    | none => simp [h] at ok
    | some next =>
      rw [h] at ok
      have here := spend_value h
      have rest := ih (p := next) ok
      omega

theorem affordable (n : ℕ) (p : List ℕ) : (∃ q, debit n p = some q) ↔ n ≤ value p := by
  constructor
  · rintro ⟨q, ok⟩
    exact (debit_value ok).symm ▸ Nat.le_add_right _ _
  · intro fits
    induction n generalizing p with
    | zero => exact ⟨p, rfl⟩
    | succ n ih =>
      have next : ∃ q, spend p = some q := by
        match p with
        | [] => simp [value] at fits
        | 0 :: rest => exact ⟨rest, rfl⟩
        | (k + 1) :: rest => exact ⟨k :: k :: rest, rfl⟩
      obtain ⟨q, ok⟩ := next
      have remaining := spend_value ok
      rw [debit, ok]
      exact ih q (by omega)

open AnnotatedRuns

/-- Pay in occurrence order, so an exhausted balance cannot be spent
again by a later occurrence in the same word. -/
def settle : List ℕ → List ℕ → Option (List ℕ)
  | [], p => some p
  | n :: rest, p => (debit n p).bind (settle rest)

theorem settle_eq (w p : List ℕ) : settle w p = debit w.sum p := by
  induction w generalizing p with
  | nil => rfl
  | cons n rest ih => rw [settle, List.sum_cons, debit_add, funext ih]

/-- For every guarded run, accounting by blocks admits precisely the
same firing words as a numerical purse and gives the exact remaining
balance. -/
theorem metered_iff {T S O : Type*} [DecidableEq O] (A : SubstitutionAction T S)
    (label : O → T) (price : Firing T S O → ℕ) (C : Configuration T O)
    (w : List (Firing T S O)) (p : List ℕ) :
    MeteredRun A label price C (value p) w ↔
      Executable A label C w ∧ ∃ q, settle (w.map price) p = some q ∧
        value p = (w.map price).sum + value q := by
  rw [meteredRun_iff, ← affordable, settle_eq]
  exact and_congr_right fun _ =>
    ⟨fun ⟨q, ok⟩ => ⟨q, ok, debit_value ok⟩, fun ⟨q, ok, _⟩ => ⟨q, ok⟩⟩

end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.SkewPurse
