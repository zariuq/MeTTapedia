module

public import Mettapedia.Machines.ReadOnlyQueryAppend

/-!
# Resuming an adaptive query after new rows arrive

A page can be cut before the query has selected its next key. Only
the reads already made constrain resumption. Exactness here concerns
the entire prefix certificate and its residual, not equality of final
answers alone. A later page may ask new questions of the new store.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Machines.ReadOnlyQuery

universe u v w
variable {Key : Type u} {Value : Type v} {Answer : Type w}

/-- Retaining the performed reads is necessary and sufficient for
reconstructing this very cut, including its continuation. -/
theorem pause_eq_iff (old new : Key → Value) (n : ℕ) (p : Program Key Value Answer) :
    pausePrefix new n p = pausePrefix old n p ↔ Agrees new (pausePrefix old n p).1 := by
  constructor
  · intro same
    rw [← same]
    exact pausePrefix_agrees new n p
  · induction n generalizing p with
    | zero => intro; rfl
    | succ n ih =>
      cases p with
      | pure => intro; rfl
      | read k next =>
        intro ok
        have head : new k = old k := ok (k,old k) (by simp [pausePrefix])
        have tail : Agrees new (pausePrefix old n (next (old k))).1 :=
          fun r hr => ok r (List.mem_cons_of_mem _ hr)
        simp only [pausePrefix, head, ih _ tail]

namespace Append

variable {Row : Type v} (selects : Key → Row → Bool)

theorem bucket_eq_iff (rows delta : List Row) (k : Key) :
    bucket selects (rows ++ delta) k = bucket selects rows k ↔
      ∀ r ∈ delta, selects k r = false := by
  simp [bucket, List.filter_append, List.filter_eq_nil_iff]

variable (rows delta : List Row) (p : Program Key (List Row) Answer)

/-- The check uses only the requested keys and added rows. In particular
it needs no equality procedure on stores or residual programs. -/
def accepts (state : Retained.State Key (List Row) Answer) : Bool :=
  misses selects (state.1.map Prod.fst) delta

theorem accepts_iff {s : Retained.State Key (List Row) Answer}
    (valid : Agrees (bucket selects rows) s.1) :
    accepts selects delta s = true ↔ Agrees (bucket selects (rows ++ delta)) s.1 := by
  rw [accepts, misses_iff]
  constructor
  · intro ok read mem
    exact ((bucket_eq_iff selects rows delta read.1).mpr
      (ok _ (List.mem_map_of_mem mem))).trans (valid read mem)
  · intro agrees k hk
    obtain ⟨entry, present, rfl⟩ := List.mem_map.mp hk
    exact (bucket_eq_iff selects rows delta _).mp
      ((agrees entry present).trans (valid entry present).symm)

theorem cut_iff (fuel : ℕ) :
    accepts selects delta (pausePrefix (bucket selects rows) fuel p) = true ↔
      pausePrefix (bucket selects (rows ++ delta)) fuel p =
        pausePrefix (bucket selects rows) fuel p := by
  rw [pause_eq_iff]
  exact accepts_iff selects rows delta (pausePrefix_agrees _ _ _)

/-- The fresh comparison includes the later reads and the exact
continuation. Future rows need not have been present when we paused. -/
theorem resume (first extra : ℕ)
    (ok : accepts selects delta (pausePrefix (bucket selects rows) first p) = true) :
    Retained.resume (bucket selects (rows ++ delta)) extra
      (pausePrefix (bucket selects rows) first p) =
      pausePrefix (bucket selects (rows ++ delta)) (first + extra) p := by
  rw [← (cut_iff selects rows delta p first).mp ok, pausePrefix_add]
  rfl

/-- A changed read cannot be repaired by waiting for a later page,
nor by adding still more rows. Even retaining just the old read *prefix*
is then impossible. The answer alone could nevertheless be unchanged. -/
theorem incompatible (first : ℕ)
    (changed : accepts selects delta (pausePrefix (bucket selects rows) first p) = false)
    (later : List Row) (budget : ℕ) :
    ¬ ((pausePrefix (bucket selects rows) first p).1 <+:
        (pausePrefix (bucket selects (rows ++ delta ++ later)) budget p).1) := by
  intro included
  have keep : Agrees (bucket selects (rows ++ (delta ++ later)))
      (pausePrefix (bucket selects rows) first p).1 := by
    rw [← List.append_assoc]
    exact fun r hr => pausePrefix_agrees _ budget p r (included.mem hr)
  have impossible := (accepts_iff selects rows (delta ++ later)
    (pausePrefix_agrees _ first p)).mpr keep
  unfold accepts at impossible changed
  rw [misses_append, changed] at impossible
  contradiction

/-- Arbitrarily many interleaved edits and pages. Refusal has no
successor. A zero budget still revalidates the entire prior history. -/
inductive Journey (select : Key → Row → Bool) (q : Program Key (List Row) Answer) :
    List Row → ℕ → Retained.State Key (List Row) Answer → Prop where
  | start (initial : List Row) : Journey select q initial 0 (Retained.begin q)
  | advance {before n state} : Journey select q before n state →
      (suffix : List Row) → (more : ℕ) → accepts select suffix state = true →
      Journey select q (before ++ suffix) (n + more)
        (Retained.resume (bucket select (before ++ suffix)) more state)

theorem Journey.fresh {n s} (path : Journey selects p rows n s) :
    s = pausePrefix (bucket selects rows) n p := by
  induction path with
  | start => rfl
  | advance _ delta more ok ih =>
    subst ih
    exact resume _ _ _ _ _ _ ok

end Append

end Mettapedia.Machines.ReadOnlyQuery
