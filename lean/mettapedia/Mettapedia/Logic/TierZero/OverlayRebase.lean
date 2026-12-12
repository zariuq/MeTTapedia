module

public import Mettapedia.Logic.TierZero.OverlayCommitGuard

/-! A selected overlay may acquire a different ancestor chain. Every read
edge is determined by the two versioned fields of its source vertex. A
retained guard pins the starting vertex through its outer lifetime/revision.
The two separately traversed snapshots may have different footprints. -/

@[expose] public section
namespace Mettapedia.Logic.TierZero.OverlayRebase
open OverlayEpoch OverlayCommitGuard

structure Projection (K P V : Type*) where
  prefixPort : K → P
  modulePort : K → P
  next : V → V → Option K

variable {K P V : Type*} (q : Projection K P V)

def ports (xs : List K) := xs.map fun k => (q.prefixPort k, q.modulePort k)

def nextAt (s : Snapshot P V) (k : K) :=
  q.next (s.entry (q.prefixPort k)).2 (s.entry (q.modulePort k)).2

inductive Walk (s : Snapshot P V) : Option K → List K → Prop where
  | endPath : Walk s none []
  | via {k rest} : Walk s (nextAt q s k) rest → Walk s (some k) (k :: rest)

theorem deterministic {s : Snapshot P V} {root : Option K} {left right : List K}
    (l : Walk q s root left) (r : Walk q s root right) : left = right := by
  induction l generalizing right with
  | endPath => cases r; rfl
  | via _ ih => cases r with | via tail => rw [ih tail]

theorem history_fresh (s t : Snapshot P V) (h : Relation.ReflTransGen Writes s t) :
    s.latest ≤ t.latest ∧ ∀ i, s.entry i = t.entry i ∨ s.latest < (t.entry i).1 := by
  induction h with
  | refl => exact ⟨le_rfl,fun _ => .inl rfl⟩
  | tail h edit ih =>
    obtain ⟨_,changes,rfl⟩ := edit
    constructor
    · exact ih.1.trans (Nat.le_succ _)
    · intro i
      cases op : changes i with
      | none => simpa [update,op] using ih.2 i
      | some v => exact .inr (by simpa [update,op] using Nat.lt_succ_of_le ih.1)

theorem carry_walk {s t : Snapshot P V} {root : Option K} {xs : List K}
    (path : Walk q t root xs)
    (same : ∀ i ∈ footprint (ports q xs), s.entry i = t.entry i) : Walk q s root xs := by
  induction path with
  | endPath => exact .endPath
  | @via k rest _ ih =>
    apply Walk.via
    have pref := same (q.prefixPort k) (by simp [footprint,ports])
    have modl := same (q.modulePort k) (by simp [footprint,ports])
    rw [show nextAt q s k = nextAt q t k by simp only [nextAt,pref,modl]]
    exact ih fun i m => same i (by simp [footprint,ports] at m ⊢; exact Or.inr (Or.inr m))

theorem scan_iff_path {s t : Snapshot P V} {root : Option K} {old now : List K}
    (before : Walk q s root old) (after : Walk q t root now)
    (h : Relation.ReflTransGen Writes s t) (sv : s.latest < 2^64-1) (tv : t.latest < 2^64-1) :
    scan 0 (words s (ports q old)) = scan 0 (words t (ports q now)) ↔
      old = now ∧ ∀ i ∈ footprint (ports q now), s.entry i = t.entry i := by
  constructor
  · intro eq
    have heights := congrArg UInt64.toNat eq
    simp only [scan_matches s sv, scan_matches t tv, UInt64.toNat_zero, Nat.zero_max] at heights
    have bound := (heights ▸ high_bounded s (footprint (ports q old)) :
      high t (footprint (ports q now)) ≤ s.latest)
    have same : ∀ i ∈ footprint (ports q now), s.entry i = t.entry i := by
      intro i mem
      rcases (history_fresh s t h).2 i with yes | changed
      · exact yes
      · exact (Nat.not_lt_of_ge ((member_le_high t _ mem).trans bound) changed).elim
    exact ⟨deterministic q before (carry_walk q after same),same⟩
  · rintro ⟨rfl,same⟩
    exact (scans_iff_footprint s t (ports q old) h sv tv).mpr same

private def exampleProjection : Projection Nat (Nat × Bool) (Option Nat) :=
  ⟨fun i => (i,false), fun i => (i,true), fun edge _ => edge⟩

private def original : Snapshot (Nat × Bool) (Option Nat) where
  latest := 9
  entry p := if p = (0,false) then (3,some 1) else (9,none)
  issued _ := by split <;> decide

private def rebase := update original (fun p => if p = (0,false) then some (some 2) else none)
private def unrelated := update original (fun p => if p = (5,false) then some (some 2) else none)

example : Walk exampleProjection original (some 0) [0,1] := .via (.via .endPath)
example : Walk exampleProjection rebase (some 0) [0,2] := .via (.via .endPath)
example : scan 0 (words original (ports exampleProjection [0,1])) = 9 ∧
    scan 0 (words rebase (ports exampleProjection [0,2])) = 10 ∧
    scan 0 (words unrelated (ports exampleProjection [0,1])) = 9 := by decide

#print axioms scan_iff_path
end Mettapedia.Logic.TierZero.OverlayRebase
