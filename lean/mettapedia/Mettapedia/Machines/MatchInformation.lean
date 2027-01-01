module

public import Mettapedia.Machines.MatchCompletions

/-!
# Maximal decisions from a partial list of matching occurrences

These three tests decide just the observations that are invariant
under every filling of the unknown rows. A single known hit settles
existence. Two hits force a multiple-result handoff. An earlier open
row can change the first binding, even if a later one is known.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.PreparedQuery

variable {A : Type} {ps : List (Fit A)} {xs : List A} {a : Bucket A} {b : Bool}

def someHit (xs : List A) : Bool := !xs.isEmpty

theorem hit_iff : someHit xs = true ↔ 0 < xs.length := by
  cases xs <;> simp [someHit]

theorem several_iff : summarize false xs = .several ↔ 2 ≤ xs.length := by
  match xs with
  | [] | [_] | _ :: _ :: _ => simp [summarize]

def presence (ps : List (Fit A)) : Option Bool :=
  if someHit (known ps) || settled ps then some (someHit (known ps)) else none

def multiplicity (ps : List (Fit A)) : Option (Bucket A) :=
  if 2 ≤ (known ps).length ∨ settled ps = true then some (summarize false (known ps)) else none

def earliest : List (Fit A) → Option (Bucket A)
  | [] => some .empty
  | .miss :: rest => earliest rest
  | .hit a :: _ => some (.one a)
  | .defer :: _ => none

theorem presence_iff [Nonempty A] :
    presence ps = some b ↔ Forced ps someHit b := by
  rw [presence]
  constructor
  · intro test ys complete
    split at test
    · next done =>
      rw [← Option.some.inj test]
      rcases Bool.or_eq_true_iff.mp done with hit | all
      · exact (hit_iff.mpr (lt_of_lt_of_le (hit_iff.mp hit) complete.length)).trans hit.symm
      · rw [complete.fixed all]
    · contradiction
  · intro forced
    split
    · exact congrArg some forced.value
    · next missing =>
      obtain ⟨x⟩ := ‹Nonempty A›
      have openRow : settled ps = false := Bool.eq_false_iff.mpr (fun e => missing (by simp [e]))
      obtain ⟨ys, fillable, size⟩ := fill x 1 openRow
      have hit : someHit ys = true := hit_iff.mpr (by omega)
      have yes := forced.value.trans ((forced _ fillable).symm.trans hit)
      exact (missing (by simp [yes])).elim

theorem multiplicity_iff [Nonempty A] :
    multiplicity ps = some a ↔ Forced ps (summarize false) a := by
  rw [multiplicity]
  constructor
  · intro test ys complete
    split at test
    · next done =>
      rw [← Option.some.inj test]
      rcases done with many | all
      · exact (several_iff.mpr (many.trans complete.length)).trans (several_iff.mpr many).symm
      · rw [complete.fixed all]
    · contradiction
  · intro forced
    split
    · exact congrArg some forced.value
    · next missing =>
      obtain ⟨x⟩ := ‹Nonempty A›
      obtain ⟨ys, fillable, size⟩ := fill x 2 (Bool.eq_false_iff.mpr (not_or.mp missing).2)
      have many : summarize false ys = .several := several_iff.mpr (by omega)
      have yes := forced.value.trans ((forced _ fillable).symm.trans many)
      exact (missing (.inl (several_iff.mp yes))).elim

theorem earliest_iff [Nontrivial A] :
    earliest ps = some a ↔ Forced ps (summarize true) a := by
  induction ps with
  | nil =>
    constructor
    · intro yes ys complete
      exact (complete.fixed rfl) ▸ Option.some.inj yes
    · intro h
      exact congrArg some h.value
  | cons p ps rest =>
    cases p with
    | miss =>
      refine ⟨?_, fun h => rest.mpr (h.after .miss)⟩
      intro yes ys complete
      cases complete with
      | next row tail => rw [row.missed, List.nil_append]; exact rest.mp yes _ tail
    | hit x =>
      constructor
      · intro yes ys complete
        cases complete with
        | next row tail =>
          rw [row.found, List.singleton_append]
          exact Option.some.inj yes
      · intro h
        exact congrArg some h.value
    | defer =>
      refine ⟨(fun never => nomatch never), fun h => ?_⟩
      obtain ⟨x, y, ne⟩ := exists_pair_ne A
      have one : Bucket.one x = a := h _ (.next (.defer [x]) (minimum ps))
      have two : Bucket.one y = a := h _ (.next (.defer [y]) (minimum ps))
      exact (ne (Bucket.one.inj (one.trans two.symm))).elim

theorem scan_earliest (ps : List (Fit A)) : scan id true ps = earliest ps := by
  induction ps with
  | nil => rfl
  | cons p ps rest => cases p <;> simp [scan, earliest, rest]

end Mettapedia.Machines.PreparedQuery
