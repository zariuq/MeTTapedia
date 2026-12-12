module

public import Mettapedia.Logic.TierZero.OrdinaryCommitGuard
public import Mettapedia.Logic.TierZero.OverlayEpoch

/-! The linked live-space guard scans the prefix and module epoch of each
ancestor. Its word result is compared to the logical observation at the
publication cut. The stock machine theorem uses a stable memory snapshot. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.OverlayCommitGuard
open OverlayEpoch
open TransactionalControl.Resumable.OrdinaryCommitGuard (Saved Live)

def umax (a b : UInt64) := if a < b then b else a

def scan (acc : UInt64) : List (UInt64 × UInt64) → UInt64
  | [] => acc
  | (prefixStamp,moduleStamp) :: tail => scan (umax acc (umax prefixStamp moduleStamp)) tail

def footprint (chain : List (I × I)) : List I := chain.flatMap fun p => [p.1,p.2]

def words (s : Snapshot I V) (chain : List (I × I)) :=
  chain.map fun p => (UInt64.ofNat (s.entry p.1).1, UInt64.ofNat (s.entry p.2).1)

private theorem umax_nat (x y : UInt64) : (umax x y).toNat = max x.toNat y.toNat := by
  by_cases lt : x < y
  · rw [umax, ite_eq_left lt, max_eq_right (Nat.le_of_lt (UInt64.lt_iff_toNat_lt.mp lt))]
  · rw [umax, ite_eq_right lt, max_eq_left (Nat.le_of_not_gt (fun h => lt (UInt64.lt_iff_toNat_lt.mpr h)))]

theorem scan_matches (s : Snapshot I V) (valid : s.latest < 2^64-1) (chain : List (I × I)) (acc : UInt64) :
    (scan acc (words s chain)).toNat = max acc.toNat (high s (footprint chain)) := by
  have fit (i : I) : (s.entry i).1 < UInt64.size := by
    have := s.issued i
    change (s.entry i).1 < 2^64
    omega
  induction chain generalizing acc with
  | nil => simp [words, scan, high, footprint]
  | cons p tail ih =>
    change (scan (umax acc (umax (UInt64.ofNat (s.entry p.1).1)
      (UInt64.ofNat (s.entry p.2).1))) (words s tail)).toNat = _
    rw [ih]
    simp [umax_nat, UInt64.toNat_ofNat_of_lt' (fit _), footprint, high, max_assoc]

theorem scan_observation (s : Snapshot I V) (valid : s.latest < 2^64-1) (chain : List (I × I)) :
    observe s (footprint chain) = some (scan 0 (words s chain)) := by
  rw [observe, ite_eq_left ((high_bounded s _).trans_lt valid)]
  congr 1
  apply UInt64.toNat_inj.mp
  have bound : high s (footprint chain) < UInt64.size := by
    have := high_bounded s (footprint chain)
    change high s (footprint chain) < 2^64
    omega
  simp [UInt64.toNat_ofNat_of_lt' bound, scan_matches s valid]

/-- Equality of the two physical scans detects every write in the traversed
prefix/module footprint, even if a later edit restored the old value. -/
theorem scans_iff_footprint (s t : Snapshot I V) (chain : List (I × I))
    (history : Relation.ReflTransGen Writes s t) (sv : s.latest < 2^64-1) (tv : t.latest < 2^64-1) :
    scan 0 (words s chain) = scan 0 (words t chain) ↔
      ∀ p ∈ footprint chain, s.entry p = t.entry p := by
  simpa only [scan_observation s sv, scan_observation t tv, Option.some.injEq] using
    word_iff_footprint s t (footprint chain) history sv

def accepts (saved : Saved) (now : Live) (chain : Option (List (UInt64 × UInt64))) : Bool :=
  decide (now.address ≠ 0 ∧ saved.address = now.address ∧ saved.instanceId ≠ 0 ∧
    saved.instanceId = now.instanceId ∧ saved.revision = now.revision ∧
    saved.baseEpoch ≠ UInt64.ofNat (2^64-1) ∧ chain.map (scan 0) = some saved.baseEpoch)

theorem cyclic_refuses (saved : Saved) (now : Live) : accepts saved now none = false := by simp [accepts]

theorem ordinary (saved : Saved) (now : Live) : accepts saved now (some []) =
    TransactionalControl.Resumable.OrdinaryCommitGuard.accepts saved now := by
  apply Bool.eq_iff_iff.mpr
  simp only [accepts, TransactionalControl.Resumable.OrdinaryCommitGuard.accepts,
    decide_eq_true_eq, Option.map_some, scan, Option.some.injEq]
  by_cases h : saved.baseEpoch = 0 <;> simp [h,eq_comm]

open TransactionalControl TransactionalControl.Resumable TransactionalControl.Resumable.DependencyPublication

/-- The allocator supplies the live address and lifetime. The physical words
are read on the same captured and publication cuts as the two logical cells. -/
structure Represents (s : Saved) (l : Live) (ancestors : List (UInt64 × UInt64))
    (base live : Cell J) : Prop where
  active : l.address ≠ 0
  issued : s.instanceId ≠ 0
  sameAddress : s.instanceId = l.instanceId → s.address = l.address
  bounded : s.baseEpoch ≠ UInt64.ofNat (2^64-1)
  savedToken : base.token = ⟨s.instanceId.toNat, s.revision.toNat, s.baseEpoch.toNat⟩
  liveToken : live.token = ⟨l.instanceId.toNat, l.revision.toNat, (scan 0 ancestors).toNat⟩

theorem word_iff {s : Saved} {l : Live} {ancestors : List (UInt64 × UInt64)} {base live : Cell J}
    (h : Represents s l ancestors base live) :
    accepts s l (some ancestors) = true ↔ base.token = live.token := by
  rw [h.savedToken, h.liveToken]
  simp only [accepts, decide_eq_true_eq, Option.map_some, Option.some.injEq, Token.mk.injEq, UInt64.toNat_inj]
  constructor
  · rintro ⟨_,_,_,id,rev,_,epoch⟩
    exact ⟨id,rev,epoch.symm⟩
  · rintro ⟨id,rev,epoch⟩
    exact ⟨h.active,h.sameAddress id,h.issued,id,rev,h.bounded,epoch.symm⟩

/-- An accepted scan on each pinned port licenses the winning resumed branch
and publication preserves every unrelated space. A cyclic ancestry is
represented by none and fails the physical guard. -/
theorem validated_resume {I J A : Type*} [DecidableEq I] [DecidableEq J]
    (ports : Finset I) (captured : I → Saved) (now : I → Live) (ancestors : I → List (UInt64 × UInt64))
    (base live : World I J) (h : ∀ i ∈ ports, Represents (captured i) (now i) (ancestors i) (base i) (live i))
    (history : Relation.ReflTransGen Batch base live)
    (matched : ∀ i ∈ ports, accepts (captured i) (now i) (some (ancestors i)) = true)
    (order : Order (Row ports J)) (covers : Covers order) (p : Plan (Row ports J) A)
    (m n : Nat) (answer : A) (rows : Store (Row ports J))
    (finished : advance order n (advance order m (start p (project ports base))) = .done (some (answer,rows))) :
    Succeeds p (project ports live) answer (project ports (install ports rows live)) ∧
      ∀ i ∉ ports, install ports rows live i = live i := by
  have auth : current ports base live = true := by
    simpa only [current, decide_eq_true_eq] using
      (show ∀ i ∈ ports, (base i).token = (live i).token from fun i hi => (word_iff (h i hi)).mp (matched i hi))
  apply resumed_commit ports order covers base live _ p m n answer history
  simp [DependencyPublication.publish, auth, finished]

example : accepts ⟨7,2,3,9⟩ ⟨7,2,3⟩ (some [(4,9),(3,7)]) = true := by decide
example : accepts ⟨7,2,3,9⟩ ⟨7,2,3⟩ (some [(4,9),(3,10)]) = false := by decide

#print axioms scans_iff_footprint
#print axioms validated_resume
end Mettapedia.Logic.TierZero.OverlayCommitGuard
