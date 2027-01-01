module

public import Mettapedia.Languages.MeTTa.Relay.Reproof

/-!
# Selective rebuilding from adaptive proof checks

An edit can affect a dependency even after the helper has disappeared
from the elaborated term. Use the actual questions, including failed
lookups, to choose old declarations. Remove the whole group from the
new theory before installing retained declarations. Nothing here gives
authority to publish a change.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.Relay.Reproof

open Mettapedia.Machines.ReadOnlyQuery

variable {N D : Type} [DecidableEq N]
variable {q : Check N D} {xs ys : List N} {base s t u : Table N D} {m : Nat}

/-- Delete any number of steps from the construction. If every omitted
dependency is supplied by the revised base, the remaining checks still
form a construction, in their original relative order. -/
theorem Built.restrict {next : Check N D} (p : Built q xs base m s) (ok : Positive q xs)
    (final : Grows xs s u) (sub : ys ⊆ xs)
    (same : ∀ n ∈ ys, next n = q n)
    (holds : Supports q ys u (erase t xs)) :
    Reached next xs t (overlay ys s (erase t xs)) := by
  induction p with
  | start =>
    have init : overlay ys (erase base xs) (erase t xs) = erase t xs := by
      funext a
      by_cases h : a ∈ ys
      · simp [overlay, erase, h, sub h]
      · simp [overlay, h]
    rw [init]
    exact ⟨0, ⟨.start⟩⟩
  | @add k prev p n d here fresh checked ih =>
    have growth := (grows_put here fresh d).trans final
    have prior := ih growth
    by_cases keep : n ∈ ys
    · have eq : overlay ys (put prev n d) (erase t xs) =
          put (overlay ys prev (erase t xs)) n d := by
        funext a
        by_cases e : a = n
        · subst a; simp [overlay, put, keep]
        · simp [overlay, put, e]
      rw [eq]
      have valid : Agrees (overlay ys prev (erase t xs)) (run prev (q n)).reads := by
        intro r mem
        unfold overlay
        split
        · exact run_agrees prev (q n) r mem
        · apply holds n keep r _ (by assumption)
          rwa [ok.stable_reads growth here checked]
      obtain ⟨j, ⟨built⟩⟩ := prior
      refine ⟨j+1, ⟨built.add n d here (by simp [overlay, keep, fresh]) ?_⟩⟩
      unfold result
      rw [same n keep, run_eq_of_agrees prev _ _ valid]
      exact checked
    · have eq : overlay ys (put prev n d) (erase t xs) = overlay ys prev (erase t xs) := by
        funext a
        by_cases e : a = n
        · subst a; simp [overlay, keep]
        · simp [overlay, put, e]
      rwa [eq]

/-- Every step of the old adaptive observation counts, even when the
corresponding operation has no trace in the returned proof. -/
def asks (q : Check N D) (s : Table N D) (n k : N) : Prop :=
  k ∈ (run s (q n)).reads.map Prod.fst

instance (q : Check N D) (s : Table N D) : DecidableRel (asks q s) :=
  fun _ _ => inferInstanceAs (Decidable (_ ∈ (_ : List N)))

section Order

variable {mentions : N → N → Prop}

omit [DecidableEq N] in
theorem Earlier.snoc {past path : List N} {n : N}
    (ordered : Earlier mentions xs past path)
    (last : ∀ k, mentions n k → k ∈ xs → k ∈ past ∨ k ∈ path) :
    Earlier mentions xs past (path ++ [n]) := by
  induction ordered with
  | nil prior =>
    exact .cons (fun k a h => (last k a h).resolve_right (by simp)) (.nil _)
  | cons prior _ ih =>
    refine .cons prior (ih ?_)
    intro k a h
    have old := last k a h
    simp only [List.mem_cons] at old ⊢
    tauto

/-- A construction supplies an order for the observed dependencies.
The checker can read absences outside the group. Inside it, every
successful lookup has to point backwards in this very construction. -/
theorem Built.read_order (p : Built q xs base m s) (ok : Positive q xs)
    (final : Grows xs s u) :
    ∃ path, Earlier (asks q u) xs [] path ∧
        ∀ n, n ∈ path ↔ n ∈ xs ∧ ∃ d, s n = some d := by
  induction p with
  | start =>
    refine ⟨[], .nil [], ?_⟩
    intro n
    by_cases h : n ∈ xs <;> simp [erase, h]
  | @add k prev p name d here fresh checked ih =>
    have growth := (grows_put here fresh d).trans final
    obtain ⟨path, ord, members⟩ := ih growth
    refine ⟨path ++ [name], ord.snoc ?_, ?_⟩
    · intro a asked inside
      right
      apply (members a).mpr
      obtain ⟨r, mem, key⟩ := List.mem_map.mp asked
      subst a
      rw [ok.stable_reads growth here checked] at mem
      obtain ⟨v, eq⟩ := ok prev name d here checked r mem inside
      exact ⟨inside, v, (run_agrees _ _ r mem).trans eq⟩
    · intro a
      by_cases h : a = name
      · subst a; simp [here, put]
      · simp [members, h, put]

end Order

section Selection

variable [DecidableEq D]

def changed (q : Check N D) (xs : List N) (s t : Table N D) :=
  xs.filter fun n => (run s (q n)).reads.any fun r => decide (r.1 ∉ xs ∧ t r.1 ≠ r.2)

theorem changed_iff (n : N) :
    n ∈ changed q xs s t ↔ n ∈ xs ∧
      ∃ r ∈ (run s (q n)).reads, r.1 ∉ xs ∧ t r.1 ≠ r.2 := by
  simp [changed]

/-- The declarations in xs occur in checking order. An implementation
may mark additional roots when it cannot compare an old observation. -/
def keep (q : Check N D) (xs : List N) (s : Table N D) (roots : List N) :=
  xs.filter fun n => decide (n ∉ follow (asks q s) xs roots)

variable {roots : List N}

omit [DecidableEq D] in
theorem kept_iff (ord : Earlier (asks q s) xs [] xs) (n : N) :
    n ∈ keep q xs s roots ↔ n ∈ xs ∧ ¬Affected (asks q s) xs roots n := by
  simp [keep, users_iff _ _ _ ord]

theorem supported_keep (ord : Earlier (asks q s) xs [] xs)
    (cover : changed q xs s t ⊆ roots) :
    Supports q (keep q xs s roots) s (erase t xs) := by
  intro n kept r mem out
  obtain ⟨here, safe⟩ := (kept_iff ord n).mp kept
  by_cases inside : r.1 ∈ xs
  · have edge : asks q s n r.1 := List.mem_map.mpr ⟨r, mem, rfl⟩
    exact (out ((kept_iff ord _).mpr ⟨inside, fun aff => safe (.user here edge aff)⟩)).elim
  · have same : t r.1 = r.2 := by
      by_contra diff
      exact safe (.root (cover ((changed_iff n).mpr ⟨here, r, mem, inside, diff⟩)))
    simpa [erase, inside] using same

/-- Maximality is for the original observations before any doubtful
entry has been rebuilt. After rebuilding, some old answers may return. -/
theorem greatest (ord : Earlier (asks q s) xs [] xs) (all : Complete xs s)
    (sub : ys ⊆ xs) (unchanged : ∀ n ∈ ys,
      run (overlay ys s (erase t xs)) (q n) = run s (q n)) :
    ys ⊆ keep q xs s (changed q xs s t) := by
  have holds := (support_iff q ys s (erase t xs)).mpr unchanged
  intro n mem
  refine (kept_iff ord _).mpr ⟨sub mem, ?_⟩
  intro affected
  induction affected with
  | @root a root =>
    obtain ⟨_, r, read, outside, diff⟩ := (changed_iff a).mp root
    have same := holds a mem r read (fun bad => outside (sub bad))
    exact diff (by simpa [erase, outside] using same)
  | @user a k _ edge affected ih =>
    apply ih
    by_contra absent
    obtain ⟨r, read, key⟩ := List.mem_map.mp edge
    subst k
    have inside : r.1 ∈ xs := by
      cases affected with
      | root h => exact ((changed_iff _).mp h).1
      | user h _ _ => exact h
    obtain ⟨value, found⟩ := all _ inside
    have same := holds a mem r read absent
    have prior := run_agrees s (q a) r read
    simp [erase, inside, ← prior, found] at same

end Selection

/-- Continue with the ordinary attempts. Filled cells skip the checker. -/
def resume (q : Check N D) (xs : List N) (s : Table N D) : Nat → Table N D
  | 0 => s
  | k+1 => xs.foldl (attempt q) (resume q xs s k)

theorem Reached.resume (p : Reached q xs base s) (k : Nat) :
    Reached q xs base (Reproof.resume q xs s k) := by
  induction k with
  | zero => exact p
  | succ k ih => exact (ih.sweep (List.Subset.refl xs)).1

theorem Reached.advances (p : Reached q xs base s) {j k : Nat} (le : j ≤ k) :
    Grows xs (Reproof.resume q xs s j) (Reproof.resume q xs s k) := by
  induction le with
  | refl => exact .refl _ _
  | @step k _ ih => exact ih.trans ((p.resume k).sweep (List.Subset.refl xs)).2

/-- At each round the resumed run is at least as far as every
construction of that many declarations from scratch. -/
theorem Built.covered_from (p : Built q xs base m s) (ok : Positive q xs)
    (start : Reached q xs base t) :
    Grows xs s (resume q xs t m) := by
  induction p with
  | start =>
    obtain ⟨_,⟨built⟩⟩ := start
    exact built.grows
  | @add k prev p n d here fresh checked ih =>
    have now := start.resume k
    have progress := (now.sweep (List.Subset.refl xs)).2
    have other := ih.trans progress
    constructor
    · intro a v e
      by_cases h : a = n
      · subst a
        have eq : d = v := by simpa [put] using e
        subst v
        exact now.hit ok (List.Subset.refl xs) here (ok.stable ih here checked)
      · exact other.keeps a v (by simpa [put,h] using e)
    · intro a out
      exact (other.fixed a out).trans ((grows_put here fresh d).fixed a out).symm

/-- A partial reconstruction reaches exactly the same table as a full
restart. This includes the case where some proofs cannot be found. -/
theorem Reached.restart (p : Reached q xs base s) (ok : Positive q xs) :
    Reproof.resume q xs s xs.length = rounds q xs base xs.length := by
  obtain ⟨_,⟨old⟩⟩ := reached q xs base xs.length
  obtain ⟨_,⟨new⟩⟩ := p.resume xs.length
  have forwards := (new.covered ok).trans (later q xs base new.bound)
  have backwards := (old.covered_from ok p).trans (p.advances old.bound)
  funext n
  cases fresh : Reproof.resume q xs s xs.length n with
  | some d => exact (forwards.keeps n d fresh).symm
  | none =>
    cases rebuilt : rounds q xs base xs.length n with
    | none => rfl
    | some d => rw [backwards.keeps n d rebuilt] at fresh; contradiction

/-- Keeping a conservative subset permits an exact restart even when
the edit changes which proofs exist. The final observations of all the
retained names survive the completion of the other declarations. -/
theorem selective [DecidableEq D] {next : Check N D}
    (ok : Positive q xs) (after : Positive next xs)
    (p : Built q xs base m s) (done : Complete xs s)
    (ord : Earlier (asks q s) xs [] xs)
    {roots : List N} (cover : changed q xs s t ⊆ roots)
    (edited : ∀ n ∈ xs, n ∉ roots → next n = q n) :
    let saved := keep q xs s roots
    let seed := overlay saved s (erase t xs)
    let final := resume next xs seed xs.length
    Reached next xs t seed ∧ final = rounds next xs t xs.length ∧
      ∀ n ∈ saved, run final (next n) = run s (q n) := by
  let saved := keep q xs s roots
  let seed := overlay saved s (erase t xs)
  have sub : saved ⊆ xs := fun _ h => (List.mem_filter.mp h).1
  have holds := supported_keep ord cover
  have untouched : ∀ n ∈ saved, next n = q n := by
    intro n here
    exact edited n (sub here) (fun h => ((kept_iff ord _).mp here).2 (.root h))
  have ready : Reached next xs t seed :=
    p.restrict ok (Grows.refl xs s) sub untouched holds
  refine ⟨ready, ready.restart after, ?_⟩
  intro n kept
  have same : run seed (next n) = run s (q n) := by
    rw [untouched n kept]
    exact (support_iff q saved s (erase t xs)).mp holds n kept
  obtain ⟨d, value⟩ := done n (sub kept)
  have success := p.coherent ok n (sub kept) d value
  have atSeed : result next seed n = some d := by
    unfold result
    rw [same]
    exact success
  have growth : Grows xs seed (resume next xs seed xs.length) := ready.advances (Nat.zero_le _)
  exact (after.stable_reads growth (sub kept) atSeed).trans same

namespace Changes

/-- A changed rate affects the price, then the refund computed from
the price. One independent theorem remains. A previously absent rate
is an observable input even if it defaults to the same value. -/
def claims : Check Nat Nat
  | 0 => .read 8 fun r => .pure (some (r.getD 2))
  | 1 => .read 0 fun r => .pure (r.map (fun v => v + v))
  | _ => .read 9 Program.pure

def was : Table Nat Nat
  | 0 => some 2
  | 1 => some 4
  | 2 | 9 => some 1
  | _ => none

def now (n : Nat) : Table Nat Nat := put was 8 n

theorem reach :
    changed claims [0,1,2] was (now 3) = [0] ∧
    keep claims [0,1,2] was [0] = [2] ∧
    rounds claims [0,1,2] (now 3) 3 1 = some 6 := by
  decide

theorem same_value :
    result claims was 0 = result claims (now 2) 0 ∧
      run was (claims 0) ≠ run (now 2) (claims 0) := by
  refine ⟨by decide, fun h => ?_⟩
  have mismatch : (run was (claims 0)).reads ≠ (run (now 2) (claims 0)).reads := by decide
  exact mismatch (congrArg (fun o => o.reads) h)

end Changes

end Mettapedia.Languages.MeTTa.Relay.Reproof
