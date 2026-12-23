module

public import Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.GradedChoice

/-!
# Ordered premises binding actual values

A signature specifies the argument and result types of its operations. Variables
are projections from the context. A successful premise extends the context,
without altering the snapshot on which later premises query the outside world.
Outputs may themselves be syntax, closures or private executions. A sum
elimination chooses the remainder of the rule and binds the payload of the
selected alternative. Only that alternative can perform further requests.

The relational semantics allows an operation to have several answers. For any
single-valued partial implementation we prove exact agreement with a recursive
evaluator and count calls and branch decisions on successful and unsuccessful runs.
-/

@[expose] public section

set_option autoImplicit false

namespace Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings

universe u v
variable {Γ A B C D : Type u}

/-- The empty tuple, variables, pairing and projections. All constants
and computations, including higher-order application, belong to the signature. -/
inductive Expr (Γ : Type u) : Type u → Type (u+1)
  | unit : Expr Γ PUnit
  | here : Expr Γ Γ
  | fst {A B : Type u} : Expr Γ (A × B) → Expr Γ A
  | snd {A B : Type u} : Expr Γ (A × B) → Expr Γ B
  | pair {A B : Type u} : Expr Γ A → Expr Γ B → Expr Γ (A × B)
  | left {A B : Type u} : Expr Γ A → Expr Γ (A ⊕ B)
  | right {A B : Type u} : Expr Γ B → Expr Γ (A ⊕ B)

def Expr.get (γ : Γ) : {A : Type u} → Expr Γ A → A
  | _, .unit => PUnit.unit
  | _, .here => γ
  | _, .fst p => (p.get γ).1
  | _, .snd p => (p.get γ).2
  | _, .pair x y => (x.get γ, y.get γ)
  | _, .left x => .inl (x.get γ)
  | _, .right y => .inr (y.get γ)

variable {Op : Type u → Type u → Type v}

inductive Body (Op : Type u → Type u → Type v) : Type u → Type u → Type (max (u+1) v)
  | ret {Γ C : Type u} : Expr Γ C → Body Op Γ C
  | bind {Γ A B C : Type u} : Op A B → Expr Γ A → Body Op (Γ × B) C → Body Op Γ C
  | branch {Γ A B C : Type u} : Expr Γ (A ⊕ B) →
      Body Op (Γ × A) C → Body Op (Γ × B) C → Body Op Γ C

/-- Answers may include witnesses. Two choices with the same projection can
remain distinguishable by retaining the witness in the result type. -/
abbrev Meaning (Op : Type u → Type u → Type v) := ∀ {A B}, Op A B → A → B → Prop
abbrev Machine (Op : Type u → Type u → Type v) := ∀ {A B}, Op A B → A → Option B

namespace Body

def Yields (I : Meaning Op) : {Γ : Type u} → Body Op Γ C → Γ → C → Prop
  | _, .ret x, γ, z => x.get γ = z
  | _, .bind op x rest, γ, z => ∃ a, I op (x.get γ) a ∧ rest.Yields I (γ,a) z
  | _, .branch e l r, γ, z =>
    match e.get γ with
    | .inl a => l.Yields I (γ,a) z
    | .inr b => r.Yields I (γ,b) z

def length : {Γ : Type u} → Body Op Γ C → ℕ
  | _, .ret _ => 0
  | _, .bind _ _ rest => rest.length + 1
  | _, .branch _ l r => max l.length r.length + 1

/-- Check membership by traversing the operations in the text. -/
def accepts (allow : ∀ {A B}, Op A B → Bool) : {Γ : Type u} → Body Op Γ C → Bool
  | _, .ret _ => true
  | _, .bind op _ rest => allow op && rest.accepts allow
  | _, .branch _ l r => l.accepts allow && r.accepts allow

def run (M : Machine Op) : {Γ : Type u} → Body Op Γ C → Γ → Option C × ℕ
  | _, .ret x, γ => (some (x.get γ), 0)
  | _, .bind op x rest, γ =>
    match M op (x.get γ) with
    | none => (none,1)
    | some a => let (v,k) := rest.run M (γ,a); (v,k+1)
  | _, .branch e l r, γ =>
    match e.get γ with
    | .inl a => let (v,k) := l.run M (γ,a); (v,k+1)
    | .inr b => let (v,k) := r.run M (γ,b); (v,k+1)

theorem cost (M : Machine Op) (p : Body Op Γ C) (γ : Γ) :
    (p.run M γ).2 ≤ p.length := by
  induction p with
  | ret => exact le_rfl
  | bind op x rest ih =>
    rw [run, length]
    split
    · exact Nat.succ_le_succ (Nat.zero_le _)
    · exact Nat.succ_le_succ (ih _)
  | branch e l r il ir =>
    rw [run,length]
    split
    · exact Nat.succ_le_succ (le_trans (il _) (le_max_left _ _))
    · exact Nat.succ_le_succ (le_trans (ir _) (le_max_right _ _))

/-- Bound for sublanguages with a specified cost for each operation. -/
def charge (c : ∀ {A B}, Op A B → ℕ) : {Γ : Type u} → Body Op Γ C → ℕ
  | _, .ret _ => 0
  | _, .bind op _ rest => c op + rest.charge c
  | _, .branch _ l r => max (l.charge c) (r.charge c) + 1

theorem correct (I : Meaning Op) (M : Machine Op) (allow : ∀ {A B}, Op A B → Bool)
    (implements : ∀ {A B} (op : Op A B), allow op = true →
      ∀ a b, M op a = some b ↔ I op a b)
    (p : Body Op Γ C) (ok : p.accepts allow = true) (γ : Γ) (z : C) :
    (p.run M γ).1 = some z ↔ p.Yields I γ z := by
  induction p with
  | ret x => simp [run, Yields]
  | bind op x rest ih =>
    obtain ⟨hok, hr⟩ := Bool.and_eq_true _ _ |>.mp ok
    rw [run, Yields]
    simp only [← implements op hok]
    split
    · rename_i h
      simp [h]
    · rename_i h
      simp [h, ih hr]
  | branch e l r il ir =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true _ _ |>.mp ok
    rw [run,Yields]
    cases e.get γ with
    | inl a => exact il hl (γ,a) z
    | inr b => exact ir hr (γ,b) z

/-- Every intermediate value remains in the indexed result type of its binder.
This stronger statement also transports semantic invariants on those values. -/
theorem invariant (I : Meaning Op) (Good : ∀ T : Type u, T → Prop)
    (pair : ∀ {R S} (r : R) (s : S), Good R r → Good S s → Good (R × S) (r,s))
    (left : ∀ {R S} (x : R), Good (R ⊕ S) (.inl x) → Good R x)
    (right : ∀ {R S} (y : S), Good (R ⊕ S) (.inr y) → Good S y)
    (projection : ∀ {R S} (x : Expr R S) r, Good R r → Good S (x.get r))
    (preserve : ∀ {R S} (op : Op R S) r s, I op r s → Good R r → Good S s)
    (p : Body Op Γ C) (γ : Γ) (z : C) (h : p.Yields I γ z) (init : Good Γ γ) :
    Good C z := by
  induction p with
  | ret x => exact (show x.get γ = z from h) ▸ projection x γ init
  | bind op x rest ih =>
    obtain ⟨a,step,tail⟩ := h
    exact ih _ _ tail (pair γ a init (preserve op _ _ step (projection x γ init)))
  | branch e l r il ir =>
    have good := projection e γ init
    rw [Yields] at h
    cases eq : e.get γ with
    | inl a =>
      rw [eq] at h good
      exact il _ _ h (pair γ a init (left _ good))
    | inr b =>
      rw [eq] at h good
      exact ir _ _ h (pair γ b init (right _ good))

end Body
end Mettapedia.Languages.ProcessCalculi.ConstraintMultisetRewriting.RuleSyntax.Bindings
