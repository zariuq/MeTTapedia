module

public import Mettapedia.Languages.MeTTa.TypedSpacePlanPolling
public import Mettapedia.Languages.MeTTa.GradedWhere

/-!
# Typed snapshots under graded WHERE

Retaining the exact list of candidates suffices for every graded reading.
For one fixed reading a weaker criterion is both necessary and sufficient.
Only rows whose individual contribution is nonzero must be retained. No
positivity assumption on the semiring is needed because a singleton space
tests each row in isolation.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.MeTTa.TypedSpacePlan

open SpaceKindEngine SpaceKindRefinement SpaceKindTheories SpacePlanBasis

universe u v w i j
variable {α : Type u} {T U : α → Prop} {xs ys : List α} {x : α}
  {P R : Plan α} {cmd : Command α} {E : Engine.{u,v} α}

open WeightedAnswerAlgebra (Ans)
open GradedWhere (gmatch plain)

variable {K : Type*} [Semiring K] {B Y : Type*}
  {accept candidate : α → Bool}

theorem Covers.graded (covers : Covers T accept candidate) (valid : Valid T xs)
    (q : α → Ans K B) (grade : B → K) (deliver : B → Ans K Y) :
    gmatch (plain (bag ((xs.filter candidate).filter accept))) q grade deliver =
      gmatch (plain (bag (xs.filter accept))) q grade deliver := by
  rw [covers.keep valid]

/-- Every surviving row may yield multiple bindings, with arbitrary
multiplicity and possibly zero total contribution. -/
theorem graded_iff (T : α → Prop) (candidate : α → Bool)
    (q : α → Ans K B) (grade : B → K) (deliver : B → Ans K Y) :
    (∀ rows, Valid T rows →
      gmatch (plain (bag (rows.filter candidate))) q grade deliver =
        gmatch (plain (bag rows)) q grade deliver) ↔
    ∀ x, T x → candidate x = false → gmatch (Ans.pure x) q grade deliver = 0 := by
  have contribution (x : α) (rows : List α) :
      gmatch (plain (bag (x :: rows))) q grade deliver =
      gmatch (Ans.pure x) q grade deliver + gmatch (plain (bag rows)) q grade deliver := by
    change gmatch (plain (x ::ₘ bag rows)) q grade deliver = _
    rw [GradedWhere.plain_cons, GradedWhere.gmatch_add_store]
  constructor
  · intro equality x typed dropped
    have same := equality [x] ((valid_single ..).mpr typed)
    rw [List.filter_cons_of_neg (by simp [dropped]), contribution] at same
    simpa [bag, gmatch] using same.symm
  · intro zero rows valid
    induction rows with
    | nil => rfl
    | cons x rows ih =>
      have tail := ih (fun y mem => valid y (List.mem_cons_of_mem _ mem))
      cases kept : candidate x with
      | true =>
        rw [List.filter_cons_of_pos kept, contribution, contribution, tail]
      | false =>
        rw [List.filter_cons_of_neg (by simp [kept]), contribution,
          zero x (valid _ List.mem_cons_self) kept, zero_add, tail]

/-- For a row-wise weight, every nonzero grade must be retained. Even a
non-injective result template cannot weaken the universal criterion. -/
theorem weight_iff (T : α → Prop) (candidate : α → Bool)
    (grade : α → K) (deliver : α → Y) :
    (∀ rows, Valid T rows →
      gmatch (plain (bag (rows.filter candidate))) Ans.pure grade (fun x => Ans.pure (deliver x)) =
        gmatch (plain (bag rows)) Ans.pure grade (fun x => Ans.pure (deliver x))) ↔
    ∀ x, T x → grade x ≠ 0 → candidate x = true := by
  rw [graded_iff]
  have individual (x : α) : gmatch (Ans.pure x) Ans.pure grade
      (fun a => Ans.pure (deliver a)) = 0 ↔ grade x = 0 := by
    rw [GradedWhere.gmatch_pure]
    simp [Ans.pure, Ans.single_bind, Finsupp.smul_single]
  simp only [individual]
  constructor
  · intro drop x typed contributes
    cases kept : candidate x with
    | true => rfl
    | false => exact (contributes (drop x typed kept)).elim
  · intro covers x typed dropped
    by_contra active
    rw [covers x typed active] at dropped
    cases dropped

/-- After a typed edit sequence, the summed weights of the actual
ordered cursor output agree with the graded result on the whole store. -/
theorem after_edits_where {A : Type} [DecidableEq A] {T : A → Prop} {candidate accept : A → Bool}
    {E : Engine.{0,v} A} {P : Plan A} {s : E.State} {cs : List (Command A)}
    (laws : E.BagLaws) (closed : Closed T P) (initial : Valid T (E.rows s))
    (allowed : ∀ c ∈ cs, Allowed T c) (covers : Covers T accept candidate)
    (grade : A → K) (deliver : A → Y) :
    let rows := (P.over E).behaviourFrom s cs
    let selected := rows.filter candidate
    let hits := selected.filter accept
    Mettapedia.Machines.Cursor.Polling.Reads
      (Mettapedia.Machines.Cursor.Polling.Snapshot.scan accept) .all selected
      (selected.length+1) hits .exhausted [] ∧
    GradedWhere.annotate ((bag hits).map fun x => (deliver x, grade x)) =
      gmatch (plain (bag (rows.filter accept))) Ans.pure grade (fun x => Ans.pure (deliver x)) := by
  intro rows selected hits
  refine ⟨Mettapedia.Machines.Cursor.Polling.Snapshot.all .., ?_⟩
  rw [GradedWhere.annotate_map]
  exact covers.graded (closed.observation laws initial allowed) _ _ _

end Mettapedia.Languages.MeTTa.TypedSpacePlan
