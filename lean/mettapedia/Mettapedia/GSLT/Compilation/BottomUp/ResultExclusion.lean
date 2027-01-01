module

public import Mettapedia.GSLT.Compilation.BottomUp.ResultShapes

/-!
# An impossible continuation and an impossible completion

When every emitted value fails an operand pattern, the remainder
can never contribute. Completing with zero answers still depends on
completion of the producer. This distinction matters under negation,
collection and the empty arm of a case.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.GSLT.Compilation.BottomUp.Shapes

open AnswerSearch

universe u v w z

variable {Q : Type u} {V : Type v} {K : Type w} {W : Type z}

/-- A repeat along a path is enough to close a finite graph when
all terminal results and successor edges are covered at every
such key. -/
theorem May.least {s : Summary Q V K} {may : K → Prop}
    (initial : ∀ k, s.hit k → may k)
    (propagate : ∀ k next, next ∈ s.calls k → may next → may k)
    {k : K} (path : May s k) : may k := by
  induction path with
  | now h => exact initial _ h
  | via edge _ ih => exact propagate _ _ edge ih

theorem May.iff_reached (s : Summary Q V K) (k : K) :
    May s k ↔ ∃ last, Discovery.Reachable s.calls [k] last ∧ s.hit last := by
  constructor
  · intro h
    exact h.path (.root List.mem_cons_self)
  · rintro ⟨last,reached,leaf⟩
    suffices May s last → May s k from this (.now leaf)
    clear leaf
    induction reached with
    | root h => cases List.mem_singleton.mp h; exact id
    | next _ edge ih => exact fun m => ih (.via edge m)

theorem series_rejects {next : V → Search W} (xs : List V)
    (fails : ∀ v ∈ xs, ∀ ys, next v (.done ys) ↔ ys = []) (ys : List W) :
    Search.series next (Search.exactList []) xs (.done ys) ↔ ys = [] := by
  induction xs generalizing ys with
  | nil => simp [Search.series,Search.exactList]
  | cons v xs ih =>
    have h := fails v List.mem_cons_self
    have tail := ih (fun x mem => fails x (List.mem_cons_of_mem _ mem))
    simp [Search.series,Search.append,h,tail]

/-- Exactly the permission needed to publish a completed empty bag.
Even an infinite path of rejected answers gives no such permission. -/
theorem guarded {producer : Search V} {next : V → Search W} {accepts : V → Prop}
    (excluded : ∀ xs, producer (.done xs) → ∀ v ∈ xs, ¬ accepts v)
    (miss : ∀ v, ¬ accepts v → ∀ ys, next v (.done ys) ↔ ys = []) (ys : List W) :
    Search.bind producer next (.done ys) ↔ (∃ xs, producer (.done xs)) ∧ ys = [] := by
  rw [Search.bind_done]
  constructor
  · rintro ⟨xs,finished,parts⟩
    exact ⟨⟨xs,finished⟩,(series_rejects xs (fun x mem => miss x (excluded xs finished x mem)) ys).mp parts⟩
  · rintro ⟨⟨xs,finished⟩,rfl⟩
    exact ⟨xs,finished,(series_rejects xs (fun x mem => miss x (excluded xs finished x mem)) []).mpr rfl⟩

theorem completed {s : Summary Q V K} {program : Equations Q V}
    {stop : K → K → Prop} {roots table : List K} {visits : ℕ}
    (admitted : ∀ q, Accounts s (s.key q) (program q))
    (checked : Discovery.Run stop s.calls [] roots (.made table) visits)
    (clear : ∀ x ∈ table, ¬s.hit x)
    {q : Q} (root : s.key q ∈ roots) (order : Order)
    {next : V → Search W}
    (miss : ∀ v, ¬s.accepts v → ∀ ys, next v (.done ys) ↔ ys = []) (ys : List W) :
    Search.bind (program.runs order q) next (.done ys) ↔
      (∃ xs, program.runs order q (.done xs)) ∧ ys = [] :=
  guarded (fun _ seen => prune admitted checked clear root seen) miss ys

end Mettapedia.GSLT.Compilation.BottomUp.Shapes
