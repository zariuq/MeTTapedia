module

public import Mettapedia.OSLF.Syntax.FieldRevision
public import Mettapedia.Order.FiniteSetFixedPoints

/-!
# Deciding whether a field has a body

For existence, local variables need only be remembered by sort.
This forgetful step would not preserve a number of terms or decide
which variable a term reads. It is not applied to their syntax.
-/

@[expose] public section
set_option autoImplicit false

namespace Mettapedia.OSLF.Binding.FieldScopes.Inhabitation

open Mettapedia.Order.FiniteSetFixedPoints

variable {K : Type} {S : Signature} {Γ : Ctx S} {s : S.Srt}

def available (Δ : List K) : Set K := {a | Nonempty (Var Δ a)}

theorem available_cons (a : K) (Δ : List K) :
    available (a :: Δ) = insert a (available Δ) := by
  ext b
  constructor
  · rintro ⟨x⟩
    cases x with
    | zero => exact Or.inl rfl
    | succ y => exact Or.inr ⟨y⟩
  · change b = a ∨ Nonempty (Var Δ b) → Nonempty (Var (a :: Δ) b)
    rintro (rfl | h)
    · exact ⟨.zero⟩
    · exact h.elim fun x => ⟨.succ x⟩

theorem available_nil : available ([] : List K) = ∅ := by
  ext a
  exact iff_of_false (fun ⟨x⟩ => nomatch x) (by simp)

def enter (U : Set K) (bs : List K) (c : Bool) : Set K :=
  available bs ∪ if c then ∅ else U

theorem available_append (bs Δ : List K) :
    available (bs ++ Δ) = available bs ∪ available Δ := by
  induction bs with
  | nil => simp [available_nil]
  | cons b bs ih => rw [List.cons_append, available_cons, available_cons, ih, Set.insert_union]

theorem enter_available (bs Δ : List K) (c : Bool) :
    enter (available Δ) bs c = available (bs ++ Base Δ c) := by
  rw [available_append]
  cases c <;> simp [enter, Base, available_nil]

abbrev State (S : Signature) := Set S.Srt × S.Srt

variable (P : Policy S)

def premise (U : Set S.Srt) (op : S.Op s)
    (a : MetaArity S) (i : Var (S.arity op) a) : State S :=
  (enter U a.1 (P op (ordinal i)), a.2)

/-- A question is answered either by a variable or by an operation
all of whose field questions are answered in the previous round. -/
def step : Set (State S) →o Set (State S) where
  toFun known := {q | q.2 ∈ q.1 ∨ ∃ op : S.Op q.2,
    ∀ a (i : Var (S.arity op) a), premise P q.1 op a i ∈ known}
  monotone' := by
    intro x y le q h
    rcases h with bound | ⟨op, fields⟩
    · exact Or.inl bound
    · exact Or.inr ⟨op, fun a i => le (fields a i)⟩

/-- Finite choice for the actual arity list. No choice principle for
families indexed by an arbitrary collection of sorts is needed. -/
theorem together : ∀ {xs : List K} (F : ∀ a, Var xs a → Type),
    (∀ a i, Nonempty (F a i)) → Nonempty (∀ a i, F a i)
  | [], _, _ => ⟨fun _ i => nomatch i⟩
  | _ :: _, F, h => by
    obtain ⟨first⟩ := h _ .zero
    obtain ⟨tail⟩ := together (fun a i => F a (.succ i)) (fun a i => h a (.succ i))
    refine ⟨?_⟩
    intro a i
    cases i with
    | zero => exact first
    | succ j => exact tail a j

/-- Each discovered state has a real body in *every* context with
the specified set of available sorts. Repeated sorts need no contraction
axiom; an ordinary variable of that sort suffices. -/
theorem sound :
    (step P).lfp ⊆ {q | ∀ Δ, q.1 = available Δ → Nonempty (Scoped P Δ q.2)} := by
  apply OrderHom.lfp_le
  rintro ⟨U, r⟩ h Δ same
  change U = available Δ at same
  subst U
  rcases h with bound | ⟨op, fields⟩
  · obtain ⟨x⟩ := (show Nonempty (Var Δ r) from bound)
    exact ⟨Scoped.var x⟩
  · have all : Nonempty (Fields P Δ op) := by
      apply together
      intro a i
      exact fields a i _ (enter_available a.1 Δ _)
    exact all.elim fun xs => ⟨node op xs⟩

theorem complete (t : Scoped P Γ s) : (available Γ, s) ∈ (step P).lfp := by
  induction t using FieldScopes.eliminate with
  | atVar x =>
    rw [← (step P).map_lfp]
    exact Or.inl ⟨x⟩
  | atOp op xs ih =>
    rw [← (step P).map_lfp]
    refine Or.inr ⟨op, ?_⟩
    intro a i
    rw [premise, enter_available]
    exact ih a i

theorem exact_state :
    (available Γ, s) ∈ (step P).lfp ↔ Nonempty (Scoped P Γ s) :=
  ⟨fun h => sound P h Γ rfl, fun ⟨t⟩ => complete P t⟩

/-- The state bound counts rounds, not the work of enumerating operators. -/
theorem finite_test [Finite S.Srt] :
    (available Γ, s) ∈ lowerApproximation (step P) (Nat.card (State S)) ↔
      Nonempty (Scoped P Γ s) := by
  rw [← exact_state, lfp_eq_iterate_empty]
  rfl

/-- A global revision test queries only the old sealed obligations. -/
def builds (known : Set (State S)) (op : S.Op s) :=
  ∀ a (i : Var (S.arity op) a), P op (ordinal i) = true →
    (available a.1, a.2) ∈ known

theorem live_exact (op : S.Op s) :
    builds P (step P).lfp op ↔ Live P op := by
  constructor
  · intro h
    apply together
    intro a i
    cases e : P op (ordinal i) with
    | false => exact ⟨fun cut => by simp [e] at cut⟩
    | true =>
      rw [List.append_nil]
      exact ((exact_state P).mp (h a i e)).elim fun t => ⟨fun _ => t⟩
  · rintro ⟨make⟩ a i cut
    have t := make a i cut
    rw [List.append_nil] at t
    exact complete P t

/-- A finite obstruction can include cycles. Each blocked question lacks a
local answer, and every constructor has at least one blocked premise. -/
def obstruction (bad : Set (State S)) :=
  ∀ q ∈ bad, q.2 ∉ q.1 ∧ ∀ op : S.Op q.2,
    ∃ a, ∃ i : Var (S.arity op) a, premise P q.1 op a i ∈ bad

theorem excluded {bad : Set (State S)} (h : obstruction P bad) :
    (step P).lfp ⊆ badᶜ := by
  apply OrderHom.lfp_le
  intro q yes blocked
  obtain ⟨absent, misses⟩ := h q blocked
  rcases yes with var | ⟨op, inputs⟩
  · exact absent var
  · obtain ⟨a, i, badInput⟩ := misses op
    exact inputs a i badInput

theorem all_missing : obstruction P (step P).lfpᶜ := by
  intro q no
  have stop : q ∉ step P (step P).lfp := by rw [(step P).map_lfp]; exact no
  refine ⟨fun var => stop (Or.inl var), fun op => ?_⟩
  by_contra! h
  exact stop (Or.inr ⟨op, fun a i => by simpa using h a i⟩)

theorem impossible_iff :
    ¬ Nonempty (Scoped P Γ s) ↔
      ∃ bad, obstruction P bad ∧ (available Γ, s) ∈ bad := by
  rw [← exact_state]
  exact ⟨fun h => ⟨_, all_missing P, h⟩, fun ⟨_, h, here⟩ yes => excluded P h yes here⟩

theorem revision_iff [Finite S.Srt] (Q : Policy S) :
    Preserves P Q ↔
      ∀ {r} (op : S.Op r),
        builds P (lowerApproximation (step P) (Nat.card (State S))) op →
        ∀ a (i : Var (S.arity op) a),
          Q op (ordinal i) = true → P op (ordinal i) = true := by
  have stable : lowerApproximation (step P) (Nat.card (State S)) = (step P).lfp :=
    (lfp_eq_iterate_empty (step P)).symm
  simp only [stable, live_exact, preserves_iff, Compatible]

/-- In a recursive signature a negative answer needs no global search
transcript. One obstructed premise for each constructor suffices. -/
theorem one_cycle (r : S.Srt)
    (loops : ∀ op : S.Op r, ∃ a, ∃ _ : Var (S.arity op) a, a.1 = [] ∧ a.2 = r) :
    ¬ Nonempty (Scoped P [] r) := by
  apply (impossible_iff P).mpr
  refine ⟨{(∅, r)}, ?_, by simp [available_nil]⟩
  rintro q hq
  obtain rfl := Set.mem_singleton_iff.mp hq
  refine ⟨by simp, fun op => ?_⟩
  obtain ⟨a, i, bs, body⟩ := loops op
  exact ⟨a, i, by simp [premise, enter, bs, body, available_nil]⟩

end Mettapedia.OSLF.Binding.FieldScopes.Inhabitation
