module

public import Mettapedia.GSLT.Dynamics.StableOccurrenceContraction

/-! # Transport one occurrence through committed positional removals

The ordered bag operation deletes exactly the listed pre-edit positions.
Ranks count occurrences, not values. For one retained rank there is no
need to build the complete coordinate table: count the removed positions
before it, unless it is itself removed. Neither a value splice nor a
prepared but unpublished removal is evidence of this edit. -/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Dynamics.PositionalRemovalTransport

open StableOccurrenceContraction

def keepMask (removed : List Nat) (size : Nat) : List Bool :=
  (List.range size).map fun i => !removed.contains i

def rebase (removed : List Nat) (rank : Nat) : Option Nat :=
  if removed.contains rank then none else some (rank - removed.countP (· < rank))

theorem rebase_none_iff (removed : List Nat) (rank : Nat) :
    rebase removed rank = none ↔ rank ∈ removed := by
  by_cases gone : rank ∈ removed <;> simp [rebase, gone]

/-- The complete transport table counts the preceding retained slots. -/
private theorem compile_rank {α : Type*} (mask : List Bool) (xs : List α) (rank : Nat)
    (valid : rank < xs.length) :
    ((compile mask xs).sourceToTarget[rank]?).join =
      if mask[rank]? = some true then some ((mask.take rank).count true) else none := by
  induction mask generalizing xs rank with
  | nil => simp [compile]
  | cons keep rest ih =>
    cases xs with
    | nil => simp at valid
    | cons x xs =>
      cases rank with
      | zero => cases keep <;> simp [compile]
      | succ i =>
        have tail := ih xs i (by simpa using valid)
        cases keep with
        | false => simpa [compile] using tail
        | true =>
          change (((compile rest xs).sourceToTarget.map (Option.map Nat.succ))[i]?).join = _
          rw [List.getElem?_map]
          cases lookup : (compile rest xs).sourceToTarget[i]? with
          | none =>
            simp only [lookup, Option.join_none] at tail
            split at tail <;> simp_all
          | some result =>
            cases result with
            | none =>
              simp only [lookup, Option.join_some] at tail
              split at tail <;> simp_all
            | some j =>
              simp only [lookup, Option.join_some] at tail
              split at tail <;> simp_all

private theorem kept_before (removed : List Nat) (rank : Nat) (distinct : removed.Nodup) :
    (keepMask removed rank).count true = rank - removed.countP (· < rank) := by
  have equivalent : ((List.range rank).filter (removed.contains ·)).Perm
      (removed.filter (· < rank)) := by
    refine (List.perm_ext_iff_of_nodup (List.Nodup.filter _ List.nodup_range)
      (List.Nodup.filter _ distinct)).mpr ?_
    intro i
    simp [and_comm]
  have nDeleted : (List.range rank).countP (removed.contains ·) = removed.countP (· < rank) := by
    simpa only [List.countP_eq_length_filter] using equivalent.length_eq
  have partition := List.length_eq_countP_add_countP (removed.contains ·) (l := List.range rank)
  rw [List.length_range, nDeleted] at partition
  have test : (fun x : Nat => (!removed.contains x) == true) = (fun x => !removed.contains x) := by
    funext x
    cases removed.contains x <;> rfl
  simp only [keepMask, List.count_eq_countP, List.countP_map, Function.comp_def, test]
  change rank = removed.countP (· < rank) + (List.range rank).countP (fun x => !removed.contains x) at partition
  omega

/-- Sparse receipt transport agrees with the existing complete coordinate
compiler, including refusal for the selected slot being removed. -/
theorem rebase_exact {α : Type*} (removed : List Nat) (distinct : removed.Nodup)
    (xs : List α) (rank : Nat) (valid : rank < xs.length) :
    ((compile (keepMask removed xs.length) xs).sourceToTarget[rank]?).join = rebase removed rank := by
  rw [compile_rank _ _ _ valid]
  have pref : (keepMask removed xs.length).take rank = keepMask removed rank := by
    unfold keepMask
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt valid)]
  rw [pref, kept_before removed rank distinct]
  simp [keepMask, valid, rebase]

/-- No two surviving origins are coalesced or reordered, even for
equal atoms. The earlier origin adds one retained slot before the later. -/
theorem rebase_ordered {removed : List Nat} (distinct : removed.Nodup)
    {i j r s : Nat} (ordered : i < j)
    (first : rebase removed i = some r) (second : rebase removed j = some s) : r < s := by
  have kept (k out : Nat) (atOut : rebase removed k = some out) :
      (keepMask removed k).count true = out := by
    rw [kept_before removed k distinct]
    unfold rebase at atOut
    split at atOut
    · contradiction
    · exact Option.some.inj atOut
  have live : i ∉ removed := fun gone => by simp [rebase, gone] at first
  have small : i < (keepMask removed j).length := by simpa [keepMask] using ordered
  have written : (keepMask removed j)[i]'small = true := by simp [keepMask, live]
  have pre : (keepMask removed j).take i = keepMask removed i := by
    unfold keepMask
    rw [← List.map_take, List.take_range, Nat.min_eq_left (Nat.le_of_lt ordered)]
  have found : ((keepMask removed j).take (i+1)).count true = r + 1 := by
    rw [List.take_succ_eq_append_getElem small, pre, written, List.count_append, kept i r first]
    rfl
  have smaller := List.take_prefix (i+1) (keepMask removed j)
  have bound := smaller.count_le true
  rw [found, kept j s second] at bound
  omega

/-- A boundary counts retained slots strictly before it, whether or not
the original slot at the boundary itself survives. -/
theorem rebase_lt_cut {removed : List Nat} (distinct : removed.Nodup)
    {i j : Nat} (moved : rebase removed i = some j) (cut : Nat) :
    j < cut - removed.countP (· < cut) ↔ i < cut := by
  have live : i ∉ removed := fun gone => by simp [rebase, gone] at moved
  have rank : (keepMask removed i).count true = j := by
    rw [kept_before removed i distinct]
    simpa [rebase, live] using moved
  rw [← kept_before removed cut distinct, ← rank]
  have maskPrefix (a b : Nat) (ordered : a ≤ b) :
      (keepMask removed b).take a = keepMask removed a := by
    unfold keepMask
    rw [← List.map_take, List.take_range, Nat.min_eq_left ordered]
  constructor
  · intro rises
    by_contra! before
    have counts := (List.take_prefix cut (keepMask removed i)).count_le true
    rw [maskPrefix cut i before] at counts
    omega
  · intro before
    have valid : i < (keepMask removed cut).length := by simpa [keepMask] using before
    have present : (keepMask removed cut)[i]'valid = true := by simp [keepMask, live]
    have counts := (List.take_prefix (i+1) (keepMask removed cut)).count_le true
    rw [List.take_succ_eq_append_getElem valid, maskPrefix i cut (Nat.le_of_lt before),
      present, List.count_append] at counts
    change (keepMask removed i).count true + 1 ≤ (keepMask removed cut).count true at counts
    omega

def erase {α : Type*} (removed : List Nat) (xs : List α) : List α :=
  contract (keepMask removed xs.length) xs

theorem surviving_read {α : Type*} (removed : List Nat) (distinct : removed.Nodup)
    (xs : List α) {old next : Nat} (valid : old < xs.length) (transported : rebase removed old = some next) :
    (erase removed xs)[next]? = xs[old]? := by
  have atNext := (rebase_exact removed distinct xs old valid).trans transported
  have loc : (compile (keepMask removed xs.length) xs).sourceToTarget[old]? = some (some next) := by
    cases entry : (compile (keepMask removed xs.length) xs).sourceToTarget[old]? with
    | none => simp [entry] at atNext
    | some m => simpa [entry] using atNext
  rw [erase, ← compile_rows_exact]
  exact (sourceToTarget_sound _ _ _ _ loc).symm

inductive Edit (α : Type*) where
  | remove (positions : List Nat)
  | append (suffix : List α)
  deriving Repr

/-- Positional removals must describe one actual source family, rather
than an unordered set of equal values. This reference rejects malformed
descriptions, including sentinel positions of non-positional receipts. -/
def Edit.apply {α : Type*} (xs : List α) : Edit α → Option (List α)
  | .remove positions =>
      if positions.Nodup ∧ positions.all (· < xs.length) then some (erase positions xs) else none
  | .append suffix => some (xs ++ suffix)

def Edit.follow {α : Type*} : Edit α → Nat → Option Nat
  | .remove positions => rebase positions
  | .append _ => some

def follow {α : Type*} (edits : List (Edit α)) (rank : Nat) : Option Nat :=
  edits.foldlM (fun coord edit => edit.follow coord) rank

def publish {α : Type*} (edits : List (Edit α)) (xs : List α) : Option (List α) :=
  edits.foldlM Edit.apply xs

theorem follow_append {α : Type*} (left right : List (Edit α)) (rank : Nat) :
    follow (left ++ right) rank = (follow left rank).bind (follow right) := by
  unfold follow
  rw [List.foldlM_append]
  rfl

theorem no_resurrection {α : Type*} (past future : List (Edit α)) {rank : Nat}
    (retired : follow past rank = none) : follow (past ++ future) rank = none := by
  rw [follow_append, retired]
  rfl

theorem Edit.kept {α : Type*} (edit : Edit α) {xs ys : List α} {i j : Nat}
    (realized : edit.apply xs = some ys) (valid : i < xs.length) (chosen : edit.follow i = some j) :
    ys[j]? = xs[i]? := by
  cases edit with
  | remove cuts =>
      simp only [Edit.apply] at realized
      split at realized
      · rename_i good
        cases realized
        exact surviving_read cuts good.1 xs valid chosen
      · contradiction
  | append payload =>
      simp only [Edit.apply, Option.some.injEq] at realized
      simp only [Edit.follow, Option.some.injEq] at chosen
      subst ys j
      exact List.getElem?_append_left valid

/-- A successful composed transport proves readback at the reached rank.
It does not transfer evaluation permission or the ownership of a body. -/
theorem follows_read {α : Type*} (edits : List (Edit α)) {xs ys : List α} {i j : Nat}
    (realized : publish edits xs = some ys) (valid : i < xs.length) (chosen : follow edits i = some j) :
    ys[j]? = xs[i]? := by
  induction edits generalizing xs i with
  | nil =>
      simp [publish, follow] at realized chosen
      subst ys j
      rfl
  | cons edit edits ih =>
      simp only [publish, follow, List.foldlM_cons] at realized chosen
      cases pub : edit.apply xs with
      | none => simp [pub] at realized
      | some mid =>
          cases reached : edit.follow i with
          | none => simp [reached] at chosen
          | some next =>
              simp only [pub] at realized
              simp only [reached] at chosen
              have same := edit.kept pub valid reached
              have live : next < mid.length := List.getElem?_eq_some_iff.mp
                (same.trans (List.getElem?_eq_getElem valid)) |>.1
              exact (ih (xs := mid) (i := next) realized live chosen).trans same

/-- A subpart read or declaration projection of the retained atom
commutes with root transport. No lookup is made at the old coordinate. -/
theorem follows_observation {α β : Type*} (probe : α → Option β)
    (edits : List (Edit α)) {xs ys : List α} {i j : Nat}
    (realized : publish edits xs = some ys) (valid : i < xs.length) (chosen : follow edits i = some j) :
    (ys[j]?).bind probe = (xs[i]?).bind probe :=
  congrArg (·.bind probe) (follows_read edits realized valid chosen)

/-- Both histories have the same endpoints. Only one retains the
original first copy of the declaration. Appends never revive it. -/
theorem equal_endpoints_different_origin :
    let xs := [0,1,7,7]
    let keep : List (Edit Nat) := [.remove [0,3],.append [7]]
    let kill : List (Edit Nat) := [.remove [0,2],.append [7]]
    publish keep xs = some [1,7,7] ∧ publish kill xs = some [1,7,7] ∧
      follow keep 2 = some 1 ∧ follow kill 2 = none := by
  decide +kernel

end Mettapedia.GSLT.Dynamics.PositionalRemovalTransport
