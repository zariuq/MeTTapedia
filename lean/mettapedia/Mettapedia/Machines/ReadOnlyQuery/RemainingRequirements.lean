module

public import Mettapedia.Machines.ReadOnlyQuery.Requirements

/-!
# Resuming a question about a growing table

Once known, a value cannot change. Retain the distinct empty cells of
the original question unless a conflict already settles it. Every future
answer is recovered from those cells alone, including the distinction
between a still missing input and a newly visible obstruction.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery.Requirements

variable {K V : Type} {a b : Store K V} {allow : K → V → Bool} {ks : List K}

theorem scan_bound (gap : Bool) :
    (run a (scan allow gap ks)).reads.length ≤ ks.length := by
  induction ks generalizing gap with
  | nil => simp [run, scan]
  | cons k ks ih =>
    cases seen : a k with
    | none => simpa [scan, run, seen] using ih true
    | some x =>
      cases ok : allow k x
      · simp [scan, run, seen, ok]
      · simpa [scan, run, seen, ok] using ih gap

theorem same {xs ys : List K} (seen : ∀ i, i ∈ xs ↔ i ∈ ys) :
    ask allow a xs = ask allow a ys := by
  have yes : ask allow a xs = .ready ↔ ask allow a ys = .ready := by
    simp only [ready,Holds,seen]
  have no : ask allow a xs = .blocked ↔ ask allow a ys = .blocked := by
    simp only [blocked,Conflict,seen]
  cases hx : ask allow a xs <;> cases hy : ask allow a ys <;> simp_all

variable [DecidableEq K]

def holes (a : Store K V) (ks : List K) := (ks.filter fun k => (a k).isNone).dedup

theorem hole {k : K} : k ∈ holes a ks ↔ k ∈ ks ∧ a k = none := by
  simp [holes]

theorem remaining_ready (more : Grows a b) (clear : ¬ Conflict allow a ks) :
    Holds allow b (holes a ks) ↔ Holds allow b ks := by
  refine ⟨?_,fun all k h => all k (hole.mp h).1⟩
  intro rest k hk
  cases seen : a k with
  | none => exact rest k (hole.mpr ⟨hk,seen⟩)
  | some x =>
    exact ⟨x,more seen,Bool.eq_true_of_not_eq_false fun bad =>
      clear ⟨k,hk,x,seen,bad⟩⟩

theorem remaining_blocked (more : Grows a b) (clear : ¬ Conflict allow a ks) :
    Conflict allow b (holes a ks) ↔ Conflict allow b ks := by
  constructor
  · rintro ⟨k,hk,bad⟩
    exact ⟨k,(hole.mp hk).1,bad⟩
  · rintro ⟨k,hk,x,seen,bad⟩
    cases old : a k with
    | none => exact ⟨k,hole.mpr ⟨hk,old⟩,x,seen,bad⟩
    | some y =>
      have equal := Option.some.inj ((more old).symm.trans seen)
      cases equal
      exact False.elim (clear ⟨k,hk,x,old,bad⟩)

theorem remaining (more : Grows a b) (clear : ¬ Conflict allow a ks) :
    ask allow b (holes a ks) = ask allow b ks := by
  have yes : ask allow b (holes a ks) = .ready ↔ ask allow b ks = .ready :=
    ready.trans ((remaining_ready more clear).trans ready.symm)
  have no : ask allow b (holes a ks) = .blocked ↔ ask allow b ks = .blocked :=
    blocked.trans ((remaining_blocked more clear).trans blocked.symm)
  cases hx : ask allow b (holes a ks) <;> cases hy : ask allow b ks <;> simp_all

/-- Build the residual from the first observation. All preparation uses
the old table. Only its remaining reads address a later table. -/
def residual (allow : K → V → Bool) (a : Store K V) (ks : List K) :
    Program K (Option V) Answer :=
  if ask allow a ks = .blocked then .pure .blocked else scan allow false (holes a ks)

theorem recovers (more : Grows a b) :
    (run b (residual allow a ks)).answer = ask allow b ks := by
  unfold residual
  split
  · next bad => exact (blocked.mpr ((blocked.mp bad).more more)).symm
  · next clear => exact remaining more (mt blocked.mpr clear)

theorem costs (b : Store K V) :
    (run b (residual allow a ks)).reads.length ≤ (holes a ks).length := by
  unfold residual
  split
  · exact Nat.zero_le _
  · exact scan_bound _

theorem settled_cost (b : Store K V) (done : ask allow a ks ≠ .pending) :
    (run b (residual allow a ks)).reads = [] := by
  cases original : ask allow a ks with
  | blocked => simp [residual,original,run]
  | pending => contradiction
  | ready =>
    have empty : holes a ks = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro k hit
      obtain ⟨hk,gap⟩ := hole.mp hit
      obtain ⟨x,filled,_⟩ := ready.mp original k hk
      rw [gap] at filled
      contradiction
    simp [residual,original,empty,scan,run]

end Mettapedia.Machines.ReadOnlyQuery.Requirements
