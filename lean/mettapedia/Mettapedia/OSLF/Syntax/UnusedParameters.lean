module

public import Mettapedia.OSLF.Syntax.RuleInhabitation

/-!
# Unused parameters of a rewrite

Weakening both sides by a list of parameters leaves the original
occurrence data together with a valuation of the added context. This
factorization respects every ambient substitution.

Existence of a valuation preserves the endpoints of possible steps.
Uniqueness is a separate issue for an observer of firing evidence.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.ContextualRootEvents.Unused

open ContextualAssignment

variable {S : Signature} {M : List (MetaArity S)} {Γ Δ : Ctx S}

private theorem reassemble {Ξ : Ctx S} :
    ∀ (K : Ctx S) (σ : Sub S (K ++ Ξ) Γ),
    joinSub (S := S) (fun s i => σ s (injPrefix K i)) (fun s j => σ s (weakenVar K j)) = σ
  | [], _ => rfl
  | _ :: K, σ => by
    funext s i
    cases i with
    | zero => rfl
    | succ j => exact congrFun (congrFun
        (reassemble (Ξ := Ξ) K (fun a v => σ a (.succ v))) s) j

variable (R : UnpositionedRewrite (withMetas S M)) (K : Ctx S)

/-- Include both schema terms in a larger rule context without changing
their own metavariable slots or the dependencies of those slots. -/
def extend : UnpositionedRewrite (withMetas S M) where
  ctx := K ++ R.ctx
  sort := R.sort
  lhs := rename (fun _ x => weakenVar K x) R.lhs
  rhs := rename (fun _ x => weakenVar K x) R.rhs

def forget (f : Instance (extend R K) Γ) : Instance R Γ where
  body := f.body
  close := fun s i => f.close s (weakenVar K i)

def added (f : Instance (extend R K) Γ) : Sub S K Γ :=
  fun s i => f.close s (injPrefix K i)

def introduce (f : Instance R Γ) (values : Sub S K Γ) : Instance (extend R K) Γ where
  body := f.body
  close := joinSub values f.close

theorem forget_introduce (f : Instance R Γ) (values : Sub S K Γ) :
    forget R K (introduce R K f values) = f := by
  cases f with
  | mk body close =>
    exact congrArg (Instance.mk body) (funext fun s => funext fun i =>
      joinSub_ambient K values close s i)

theorem added_introduce (f : Instance R Γ) (values : Sub S K Γ) :
    added R K (introduce R K f values) = values :=
  funext fun s => funext fun i => joinSub_prefix K values f.close s i

theorem introduce_forget (f : Instance (extend R K) Γ) :
    introduce R K (forget R K f) (added R K f) = f := by
  cases f with
  | mk body close => exact congrArg (Instance.mk body) (reassemble (S := S) (Ξ := R.ctx) K close)

theorem source (f : Instance (extend R K) Γ) : f.source = (forget R K f).source :=
  ContextualAssignment.instantiate_rename f.body (fun _ v => .var v) f.close
    (fun _ v => weakenVar K v) R.lhs

theorem target (f : Instance (extend R K) Γ) : f.target = (forget R K f).target :=
  ContextualAssignment.instantiate_rename f.body (fun _ v => .var v) f.close
    (fun _ v => weakenVar K v) R.rhs

variable {x y : Term S Γ R.sort}

def erase (e : Event (extend R K) x y) : Event R x y where
  firing := forget R K e.firing
  source_eq := (source R K _).symm.trans e.source_eq
  target_eq := (target R K _).symm.trans e.target_eq

def recover (e : Event R x y) (values : Sub S K Γ) : Event (extend R K) x y where
  firing := introduce R K e.firing values
  source_eq := by rw [source, forget_introduce, e.source_eq]
  target_eq := by rw [target, forget_introduce, e.target_eq]

theorem event_ext {e f : Event R x y} (eq : e.firing = f.firing) : e = f := by
  cases e
  cases f
  cases eq
  rfl

theorem erase_recover (e : Event R x y) (values : Sub S K Γ) :
    erase R K (recover R K e values) = e :=
  event_ext R (forget_introduce R K _ _)

/-- A lossless decomposition at each pair of endpoints. No quotient
identifies two ways of valuing the unused context. -/
def events (x y : Term S Γ R.sort) :
    Event (extend R K) x y ≃ Event R x y × Sub S K Γ where
  toFun e := (erase R K e, added R K e.firing)
  invFun v := recover R K v.1 v.2
  left_inv e := event_ext (extend R K) (introduce_forget R K e.firing)
  right_inv v := Prod.ext (erase_recover R K v.1 v.2) (added_introduce R K v.1.firing v.2)

/-- Decomposition commutes with substitution in the ambient world. -/
theorem natural (σ : Sub S Γ Δ) (e : Event (extend R K) x y) :
    events R K _ _ (Event.map σ e) =
      (Event.map σ (events R K x y e).1, fun s i => bind σ ((events R K x y e).2 s i)) := by
  apply Prod.ext
  · apply event_ext R
    rfl
  · rfl

theorem event_iff :
    Nonempty (Event (extend R K) x y) ↔ Nonempty (Event R x y) ∧ Nonempty (Sub S K Γ) := by
  constructor
  · rintro ⟨e⟩
    exact ⟨⟨erase R K e⟩, ⟨added R K e.firing⟩⟩
  · rintro ⟨⟨e⟩, ⟨v⟩⟩
    exact ⟨recover R K e v⟩

theorem rootStep_iff (a b : Term S [] R.sort) :
    (extend R K).RootStep a b ↔ R.RootStep a b ∧ Nonempty (Sub S K []) := by
  exact (Event.closed_iff_rootStep (rule := extend R K) a b).symm.trans
    ((event_iff R K (x := a) (y := b)).trans
      (and_congr_left' (Event.closed_iff_rootStep (rule := R) a b)))

/-- Every old event lifts exactly when one can supply the extra inputs,
provided there is at least one event under consideration. -/
theorem surjective_iff (e : Event R x y) :
    Function.Surjective (erase R K (x := x) (y := y)) ↔ Nonempty (Sub S K Γ) := by
  constructor
  · intro h
    obtain ⟨f, _⟩ := h e
    exact ⟨added R K f.firing⟩
  · rintro ⟨v⟩ f
    exact ⟨recover R K f v, erase_recover R K f v⟩

/-- Two additional valuations give distinguishable proofs, even when
the whole endpoint relation stays the same. -/
theorem injective_iff (e : Event R x y) :
    Function.Injective (erase R K (x := x) (y := y)) ↔ Subsingleton (Sub S K Γ) := by
  constructor
  · intro h
    refine ⟨fun a b => ?_⟩
    have same := h ((erase_recover R K e a).trans (erase_recover R K e b).symm)
    exact (added_introduce R K e.firing a).symm.trans
      ((congrArg (fun f => added R K f.firing) same).trans (added_introduce R K e.firing b))
  · intro unique a b equal
    apply (events R K x y).injective
    exact Prod.ext equal (unique.elim _ _)

theorem step_test [DecidableEq S.Srt] (C : FieldScopes.Inhabitation.Catalogue S) :
    Nonempty (Event (extend R K) x y) ↔
      Nonempty (Event R x y) ∧ (Inhabitation.valuation C K Γ).isSome := by
  rw [Inhabitation.valuation_exact, event_iff]

end Mettapedia.OSLF.Binding.ContextualRootEvents.Unused
