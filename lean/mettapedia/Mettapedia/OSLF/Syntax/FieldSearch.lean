module

public import Mettapedia.OSLF.Syntax.FieldInhabitation

/-!
# Finding a body for a field

The state of the inhabitation test remembers the available sorts. Search
keeps the original context as well, so it can return an intrinsically
scoped term. An operator can hide any subset of its fields from the
ambient context. Each field keeps its own ordered binders.

A repeated state on the current branch can be cut. In a derivation by
first appearance at a fixed point stage, each child appears strictly
earlier. Siblings may still use the same state independently.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Inhabitation

open Mettapedia.Order.FiniteSetFixedPoints

variable {K : Type} {S : Signature}

/-- All the field questions that have to be answered for one operator.
Two identical demands can reuse a body when deciding existence. Each
field still has its own occurrence in the term constructed by search. -/
def demands (P : Policy S) (U : Set S.Srt) {s : S.Srt} (op : S.Op s) : Set (State S) :=
  {q | ∃ a, ∃ i : Var (S.arity op) a, premise P U op a i = q}

/-- Every constructor can be covered by one that needs no more field
answers in the current environment. The covering constructor may depend
on the context and the policy. -/
def Sufficient (P : Policy S) (choices : (s : S.Srt) → List (S.Op s)) : Prop :=
  ∀ (U : Set S.Srt) (s : S.Srt) (op : S.Op s),
    ∃ r ∈ choices s, demands P U r ⊆ demands P U op

/-- A finite search basis. It can cover infinitely many operator arities. -/
structure Catalogue (S : Signature) where
  sorts : List S.Srt
  operators : Policy S → (s : S.Srt) → List (S.Op s)
  covers : ∀ s, s ∈ sorts
  sufficient : ∀ P, Sufficient P (operators P)

/-- A complete list works with every field policy. -/
def Catalogue.full (sorts : List S.Srt) (ops : (s : S.Srt) → List (S.Op s))
    (covers : ∀ s, s ∈ sorts) (declares : ∀ s o, o ∈ ops s) : Catalogue S where
  sorts := sorts
  operators _ := ops
  covers := covers
  sufficient _ _ s op := ⟨op, declares s op, Set.Subset.rfl⟩

/-- Assemble a dependent family at the actual positions of a list. -/
def gather : {xs : List K} → (F : ∀ a, Var xs a → Type) →
    (∀ a i, Option (F a i)) → Option (∀ a i, F a i)
  | [], _, _ => some (fun _ i => nomatch i)
  | a :: xs, F, f => do
    let x ← f a .zero
    let tail ← gather (xs := xs) (fun b i => F b (.succ i)) (fun b i => f b (.succ i))
    pure (by
      intro b i
      cases i with
      | zero => exact x
      | succ j => exact tail b j)

theorem gather_complete {xs : List K} (F : ∀ a, Var xs a → Type)
    (f : ∀ a i, Option (F a i)) (all : ∀ a i, (f a i).isSome) :
    (gather F f).isSome := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp (all a .zero)
    obtain ⟨tail, ht⟩ := Option.isSome_iff_exists.mp
      (ih (fun b i => F b (.succ i)) (fun b i => f b (.succ i))
        (fun b i => all b (.succ i)))
    simp only [gather, hx, ht]
    rfl

def lookupVar [DecidableEq K] : (Γ : List K) → (s : K) → Option (Var Γ s)
  | [], _ => none
  | t :: Γ, s =>
    if h : s = t then some (h.symm ▸ (Var.zero : Var (t :: Γ) t))
    else (lookupVar Γ s).map Var.succ

theorem lookupVar_complete [DecidableEq K] {Γ : List K} {s : K} (h : s ∈ available Γ) :
    (lookupVar Γ s).isSome := by
  induction Γ with
  | nil => rw [available_nil] at h; exact h.elim
  | cons t Γ ih =>
    rw [available_cons, Set.mem_insert_iff] at h
    rw [lookupVar]
    split
    · rfl
    · rw [Option.isSome_map]
      exact ih (h.resolve_left ‹s ≠ t›)

variable [DecidableEq S.Srt]

theorem available_eq (Γ : Ctx S) : available Γ = (Γ.toFinset : Set S.Srt) := by
  induction Γ with
  | nil => simp [available_nil]
  | cons s Γ ih => simp [available_cons, ih]

abbrev Blocked (S : Signature) := Ctx S → S.Srt → Bool

def avoid (b : Blocked S) (Γ : Ctx S) (s : S.Srt) : Blocked S :=
  fun Δ t => b Δ t || decide (s = t ∧ Γ.toFinset = Δ.toFinset)

variable (C : Catalogue S) (P : Policy S)

/-- This search uses ordered contexts to construct terms. The finite set
of available sorts is used only to detect recurrence on a branch. -/
def seek : ℕ → Blocked S → (Γ : Ctx S) → (s : S.Srt) → Option (Scoped P Γ s)
  | 0, _, _, _ => none
  | n + 1, b, Γ, s =>
    if b Γ s then none
    else match lookupVar Γ s with
    | some x => some (Scoped.var x)
    | none => (C.operators P s).findSome? fun op =>
      let fields := gather
        (fun a (i : Var (S.arity op) a) => Scoped P (a.1 ++ Base Γ (P op (ordinal i))) a.2)
        (fun a i => seek n (avoid b Γ s) (a.1 ++ Base Γ (P op (ordinal i))) a.2)
      fields.map (node op)

/-- At any stage, it suffices to keep the states already discovered by
that stage available. The branch can have visited any other states. -/
theorem seek_complete (k : ℕ) {limit : ℕ} (depth : k ≤ limit)
    {b : Blocked S} (clear : ∀ Δ t, (available Δ, t) ∈ lowerApproximation (step P) k →
      b Δ t = false)
    {Γ : Ctx S} {s : S.Srt} (h : (available Γ, s) ∈ lowerApproximation (step P) k) :
    (seek C P limit b Γ s).isSome := by
  induction k generalizing Γ s limit b with
  | zero => exact h.elim
  | succ k ih =>
    have prev : ∀ Δ t, (available Δ, t) ∈ lowerApproximation (step P) k → b Δ t = false :=
      fun Δ t hd => clear Δ t (lowerApproximation_mono (step P) (Nat.le_succ k) hd)
    by_cases earlier : (available Γ, s) ∈ lowerApproximation (step P) k
    · exact ih ((Nat.le_succ k).trans depth) prev earlier
    cases limit with
    | zero => omega
    | succ n =>
      simp only [seek, clear Γ s h, Bool.false_eq_true, ↓reduceIte]
      cases v : lookupVar Γ s with
      | some x => rfl
      | none =>
        rw [lowerApproximation_succ] at h
        rcases h with bound | ⟨op, fields⟩
        · have possible := lookupVar_complete (show s ∈ available Γ from bound)
          rw [v] at possible
          contradiction
        have next : ∀ Δ t, (available Δ, t) ∈ lowerApproximation (step P) k →
            avoid b Γ s Δ t = false := by
          intro Δ t hd
          have distinct : ¬ (s = t ∧ Γ.toFinset = Δ.toFinset) := by
            rintro ⟨rfl, e⟩
            rw [available_eq, e, ← available_eq] at earlier
            exact earlier hd
          simp [avoid, prev Δ t hd, distinct]
        simp only [List.isSome_findSome?, List.any_eq_true]
        obtain ⟨r, mem, weaker⟩ := C.sufficient P (available Γ) s op
        refine ⟨r, mem, ?_⟩
        rw [Option.isSome_map]
        apply gather_complete
        intro a i
        have child : premise P (available Γ) r a i ∈ lowerApproximation (step P) k := by
          obtain ⟨b, j, same⟩ := weaker (show premise P (available Γ) r a i ∈
            demands P (available Γ) r from ⟨a, i, rfl⟩)
          rw [← same]
          exact fields b j
        rw [premise, enter_available] at child
        exact ih (Nat.le_of_succ_le_succ depth) next child

def Catalogue.bound (D : Catalogue S) : ℕ := 2 ^ D.sorts.length * D.sorts.length

theorem Catalogue.covers_states (D : Catalogue S) : Nat.card (State S) ≤ D.bound := by
  let _ : Fintype S.Srt := Fintype.ofList D.sorts D.covers
  have enough : Fintype.card S.Srt ≤ D.sorts.length := by
    have surj : Function.Surjective D.sorts.get :=
      fun s => List.get_of_mem (D.covers s)
    simpa using Fintype.card_le_of_surjective _ surj
  rw [State, Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
    Fintype.card_set, Catalogue.bound]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) enough) enough

/-- Return a term or certify that there is no body at this sort. -/
def supply (Γ : Ctx S) (s : S.Srt) : Option (Scoped P Γ s) :=
  seek C P C.bound (fun _ _ => false) Γ s

theorem supply_exact (Γ : Ctx S) (s : S.Srt) :
    (supply C P Γ s).isSome ↔ Nonempty (Scoped P Γ s) := by
  constructor
  · intro yes
    obtain ⟨t, _⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨t⟩
  · intro existsTerm
    let _ : Fintype S.Srt := Fintype.ofList C.sorts C.covers
    exact seek_complete C P _ C.covers_states (fun _ _ _ => rfl) ((finite_test P).mpr existsTerm)

theorem supply_none_iff (Γ : Ctx S) (s : S.Srt) :
    supply C P Γ s = none ↔
      ∃ bad, obstruction P bad ∧ (available Γ, s) ∈ bad := by
  rw [← impossible_iff, ← supply_exact C P]
  simp

end Mettapedia.OSLF.Binding.FieldScopes.Inhabitation
